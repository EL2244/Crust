package main

import (
	"maps"
	"slices"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// P-384 in six full words, for the routines in times384x.go and base384x.go. With δ = 2^384 − p, a value is upToP (at
// most p), unbound (any six words), or aboveH: it stands for itself less H = (δ − 1)/2 and lies from H to p + H, so that
// the complement of its words is its opposite. Products take any words and are upToP. A line has ~ if its value is
// unbound. The sum of two values aboveH is upToP under either sign, so that one formula serves both kinds of points.
const upToP, unbound, aboveH = 0, 1, 2

// The frame begins with three low words of a product and the twelve of one that waits. Look-ups use the same room.
const lowAt, wideAt, roomOf384 = 0, 24, 128

// acc holds results. The words of a product from 3 on lie in spread384; 0 to 2 are stored before 9 to 11 begin.
var acc = []GPPhysical{R8, R9, R10, R11, R12, R13}
var spread384 = []GPPhysical{R8, R9, R10, R11, R12, R13, R14, R15, RBX, R8, R9, R10}

// A fusion is a·b or a², with something added at the start (twice to a square), so that one reduction serves both. The
// result waits, or is reduced, and negated if minus.
type fusion struct {
	square      bool
	start       opening
	wait, minus bool
}

// The start is nothing, s, −s, or the product that waits.
type opening string

const bare, plusS, lessS, waited opening = "", "plus", "less", "wide"

func (k fusion) name() string {
	name := "mul"
	if k.square {
		name = "sqr"
	}
	if k.wait {
		return name + "waits"
	}
	return name + string(k.start)
}

// placed gives the address of word i.
type placed func(i int) Mem

func from(m Mem) placed { return func(i int) Mem { return m.Offset(8 * i) } }
func (w placed) six() (list []Op) {
	for i := range 6 {
		list = append(list, w(i))
	}
	return list
}

// rowOf adds DX times the words of a from first on to w from r + first on, and w[r+6] begins here. As in row384 of
// mulx384.go, the row is summed on one flag, OF, and added on the other. A fresh row begins all its words: CF sums it,
// and OF is free to add the words of s. BP is zero. Once OF has served, adc stands for adcx, which is twice as long.
func rowOf(f *file, w []GPPhysical, r, first int, a, s placed, fresh bool, free []GPPhysical) {
	require(len(free) > 2 || first == 5, "no registers for a row") // a low half and two high ones
	turn, carry, top := 0, f.ADCXQ, w[r+6]
	next := func() GPPhysical {
		turn++
		return free[turn%len(free)]
	}
	clear32(f, RBP)
	if fresh && s == nil {
		carry = f.ADCQ
	}
	var below GPPhysical // the high half of product j − 1
	for j := first; j < 6; j++ {
		lo, hi := next(), w[r+j+1]
		switch {
		case fresh && j == first:
			f.MULXQ(a(j), w[r+j], hi)
		case fresh:
			f.MULXQ(a(j), lo, hi)
			carry(lo, w[r+j])
		default:
			if j < 5 {
				hi = next()
			}
			f.MULXQ(a(j), lo, hi)
			if j > first {
				f.ADOXQ(below, lo)
			}
			if j == 5 && j > first {
				f.ADOXQ(RBP, top)
			}
			if j == 5 {
				carry = f.ADCQ
			}
			carry(lo, w[r+j])
			below = hi
		}
		if s != nil {
			f.ADOXQ(s(j), w[j])
		}
	}
	if s != nil {
		f.ADOXQ(RBP, top)
	}
	f.ADCQ(RBP, top)
}

// multiply writes the rows of a product, or those of a square above the diagonal, which are then doubled. The start adds
// at most 2^384 to the first row (2^384 − s for −s, see reduce384), so after row r the sum is at most
// (2^(64r+64) − 1)(2^384 − 1) + 2^384 < 2^(64r+448), and word r + 6 holds the carries. At the end BP is word 12, which
// only a product that waited makes: at most 2. Loads to DX take a register that is zero for the index that gnu.go wants,
// which is shorter than none for a base.
func multiply(f *file, k fusion, a, b, s placed, frame Mem, taken ...GPPhysical) {
	low, wide, w := from(frame.Offset(lowAt)), from(frame.Offset(wideAt)), slices.Clone(spread384)
	require(!k.wait || k.start == bare && !k.minus, "only plain products wait")
	if k.wait {
		low = wide
	}
	if k.start == waited {
		s = wide
	}
	rows, live, added, fresh := 6, 0, s, true // words from live on are in registers
	if k.square {
		require(k.start != plusS || s(0).Base != R15, "word 0 of s is read after R15 has changed")
		b, rows, live, w[0], w[1], w[2] = a, 5, 1, RAX, RCX, RDI
	}
	if k.start == lessS {
		added = nil
	}
	if k.start == lessS && k.square {
		f.note("p − s, since 2p and a square fit twelve words")
		f.MOVL(U32(1<<32-1), EAX)
		copyWords(f, w[1:6], []Op{word(1<<64 - 1<<32), I32(-2), I32(-1), I32(-1), I32(-1)})
		carries(f.SUBQ, f.SBBQ, w[:6], s.six())
		f.MOVQ(RAX, low(0))
		s, fresh = low, false
	}
	for r := range rows { // taken points to b, whose last word is in DX before row 5
		free := slices.DeleteFunc([]GPPhysical{RAX, RDI, RCX, RBX, R10, R9, R8}, func(x GPPhysical) bool {
			return slices.Contains(taken, x) && r < 5 || slices.Contains(w[live:r+7], x)
		})
		if r == 0 {
			f.MOVQ(b(r), RDX)
		} else {
			f.MOVQ(b(r).Idx(RBP, 1), RDX)
		}
		rowOf(f, w, r, (r+1)*oneIf(k.square), a, added, fresh, free)
		if fresh && k.start == lessS {
			carries(f.SUBQ, f.SBBQ, w[:7], append(s.six(), I32(-1)))
		}
		fresh, added = false, nil
		if r < 3 && !k.square {
			f.MOVQ(w[r], low(r))
			live++
		}
	}
	if k.square {
		clear32(f, w[11])
	}
	if k.start == waited {
		carries(f.ADDQ, f.ADCQ, append(w[6:12:12], RBP), append(from(wide(6)).six(), RBP))
	}
	if k.square {
		withSquares(f, w, a, s, low, k.start == waited)
	}
	if k.wait {
		for i := 3; i < 12; i++ {
			f.MOVQ(w[i], wide(i))
		}
	}
}

// withSquares doubles w by CF and adds the squares of the words of a by OF. Word 0 of s is not in w, and comes twice. Unless
// there are thirteen words, w[11] is zero until its turn, and BP is free.
func withSquares(f *file, w []GPPhysical, a, s, low placed, thirteen bool) {
	clear32(f, RAX)
	high := RBP
	if thirteen {
		high = RDX
	}
	for i := range 12 {
		half := high
		if i%2 == 0 {
			if thirteen {
				f.MOVQ(a(i/2), RDX)
			} else {
				f.MOVQ(a(i/2).Idx(w[11], 1), RDX)
			}
			f.MULXQ(RDX, RAX, high)
			half = RAX
		}
		if i > 0 {
			f.ADCXQ(w[i], w[i])
			f.ADOXQ(half, w[i])
		} else if s != nil {
			f.ADCXQ(s(0), RAX)
			f.ADOXQ(s(0), RAX)
		}
		if i < 3 {
			f.MOVQ(w[i], low(i))
		}
	}
	if thirteen {
		f.MOVL(I32(0), EAX)
		f.ADCXQ(RBP, RBP)
		f.ADOXQ(RAX, RBP)
	} else {
		clear32(f, RBP)
	}
}

// bias is the 2^384 that reduce384 has to add, since multiply has not.
func (k fusion) bias() int { return oneIf(k.square || k.start != lessS) }

// reduce384 is folds384x of mulx384.go for thirteen words, and uses shld as that does. The first fold takes words 9 to 12
// to 3 to 8, and adds the bias 2^384 at word 6 with word 12: above is their sum. With the bias the number is at least δ,
// and folds keep it so: the upper words are zero, or add δ or more. A fold adds less than 2^324 to six words.
// So the words hold r + δ for an r below p, or r if they carried. It returns the registers of the result.
func reduce384(f *file, frame Mem, above Op, minus bool) []GPPhysical {
	low := from(frame.Offset(lowAt))
	fold := func(t, h []GPPhysical, onto []Op, above Op) {
		e := []GPPhysical{RAX, h[1], h[2], RBP}
		f.MOVQ(RBP, RCX)
		carries(f.ADDQ, f.ADCQ, slices.Concat(t[:5], []GPPhysical{RCX}), append(onto, h[1], h[2], imm8(0)))
		f.MOVQ(h[0], RAX)
		f.SHLQ(imm8(32), h[2], e[3])
		f.SHLQ(imm8(32), h[1], e[2])
		f.SHLQ(imm8(32), h[0], e[1])
		f.SHLQ(imm8(32), e[0])
		carries(f.SUBQ, f.SBBQ, []Op{t[0], e[0], e[1], e[2], e[3]}, []Op{e[0], e[1], e[2], e[3], imm8(0)})
		carries(f.ADDQ, f.ADCQ, e[1:], []Op{h[0], above, imm8(0)})
		carries(f.ADDQ, f.ADCQ, t[1:], []Op{e[0], e[1], e[2], e[3], RCX})
	}
	w := spread384
	fold(w[3:9], w[9:], []Op{w[9], w[10], w[11]}, above)
	f.MOVL(I32(0), EBP)
	f.ADCQ(imm8(0), RBP)
	f.MOVQ(RBP, RDI)
	copyWords(f, acc[:3], w[6:9])
	f.MOVQ(I32(-1), RDX)
	fold(acc, w[6:9], []Op{low(0), low(1), low(2)}, RDI)
	if !minus {
		f.ADCQ(imm8(0), RDX)
		addP(f, acc)
		return acc
	}
	f.note("p − r is p less the words if they carried, and else their opposite")
	f.SBBQ(RDX, RDX)
	underP(f)
	out := []GPPhysical{RAX, RCX, RDI, R14, R15, RDX}
	copyWords(f, out[3:5], []Op{RDX, RDX})
	carries(f.SUBQ, f.SBBQ, out, acc)
	return out
}

// underP makes the words of p under the mask in DX.
var pUnderMask = []Op{RAX, RCX, RDI, RDX, RDX, RDX}

func underP(f *file) {
	f.MOVL(EDX, EAX)
	f.ANDNQ(RDX, RAX, RCX)
	f.LEAQ(ptr(RDX).Idx(RDX, 1), RDI)
}

// addP adds p under the mask in DX. The andn in underP clears the carry, so that the chain can begin with adc, which
// makes Cascade Lake 2% faster.
func addP[T Op](f *file, to []T) {
	underP(f)
	carries(f.ADCQ, f.ADCQ, to, pUnderMask)
}

// sumsOnAcc change acc by x, which is at CX or is acc itself.
var sumsOnAcc = map[string]func(f *file, x []Op){
	// A borrow is made up by p, since x is at most p above acc.
	"less": func(f *file, x []Op) {
		carries(f.SUBQ, f.SBBQ, acc, x)
		f.SBBQ(RDX, RDX)
		addP(f, acc)
	},
	// The sum is below 2^384 + p, so a carry comes back as δ without another.
	"plus": func(f *file, x []Op) {
		carries(f.ADDQ, f.ADCQ, acc, x)
		f.SBBQ(RDX, RDX)
		f.MOVL(EDX, EAX)
		f.MOVQ(RDX, RCX)
		f.NEGQ(RCX)
		f.ANDQ(word(1<<64-1<<32+1), RDX)
		carries(f.ADDQ, f.ADCQ, acc, []Op{RDX, RAX, RCX, imm8(0), imm8(0), imm8(0)})
	},
	// As plus384x in mulx384.go.
	"tightly": func(f *file, x []Op) {
		clear32(f, RDX)
		carries(f.ADDQ, f.ADCQ, append(acc[:6:6], RDX), append(x, imm8(0)))
		carries(f.SUBQ, f.SBBQ, append(acc[:6:6], RDX), []Op{word(1<<32 - 1), word(1<<64 - 1<<32), I32(-2), I32(-1), I32(-1), I32(-1), imm8(0)})
		addP(f, acc)
	},
	// Two aboveH values and 1 are their sum plus δ, as at the end of reduce384.
	"aboveH": func(f *file, x []Op) {
		f.MOVQ(I32(-1), RDX)
		f.STC()
		carries(f.ADCQ, f.ADCQ, append(acc[:6:6], RDX), append(x, imm8(0)))
		addP(f, acc)
	},
	// Half of acc, or of acc + p if it is odd.
	"half": func(f *file, _ []Op) {
		f.MOVL(acc[0].As32(), EDX)
		f.ANDL(imm8(1), EDX)
		f.NEGQ(RDX)
		addP(f, acc)
		f.SBBQ(RDX, RDX)
		for i, r := range acc {
			f.SHRQ(imm8(1), append(acc[1:6:6], RDX)[i], r)
		}
	},
	// p − acc is the complement plus p + 1.
	"opposite": func(f *file, _ []Op) {
		for _, r := range acc {
			f.NOTQ(r)
		}
		carries(f.ADDQ, f.ADCQ, acc, []Op{word(1 << 32), word(1<<64 - 1<<32), I32(-2), I32(-1), I32(-1), I32(-1)})
	},
	"load":  func(f *file, _ []Op) { copyWords(f, acc, six(RSI)) },
	"store": func(f *file, _ []Op) { copyWords(f, six(RDI), acc) },
}

// How lines become code: everything by calls, only products by calls, or all in place. In place, SI is intoFrame bytes
// into the frame, since moves from memory need a register other than SP (gnu.go).
const byCalls, mixed, inPlace384 = 0, 1, 2
const intoFrame = 256

// A writer384 collects the leaves that routines call. X13 has the address of the row.
type writer384 struct {
	*file
	leaves map[string]func()
	done   map[string]bool
}

func (g *writer384) call(name string, leaf func()) {
	g.leaves[name] = leaf
	g.CALL(unitAt("full384" + name))
}

// finish writes the leaves that are new. Products end in a common reduction.
func (g *writer384) finish() {
	for len(g.done) < len(g.leaves) {
		for _, name := range slices.Sorted(maps.Keys(g.leaves)) {
			if !g.done[name] {
				g.done[name] = true
				g.begin("full384"+name, "A leaf of gen/words384x.go.")
				g.leaves[name]()
			}
		}
	}
}

// point puts the address of x in a register.
func (g *writer384) point(x *residue, to GPPhysical) placed {
	if x.inRow {
		g.VMOVQ(X13, to)
		if x.at != 0 {
			g.LEAQ(byteAt(x.at, to), to)
		}
	} else {
		g.LEAQ(byteAt(x.at, RSP), to)
	}
	return from(byteAt(0, to))
}

// fused splits a line into a product with its fusion, and the values that are added or taken off behind it.
func fused(l *equation) (k fusion, a, b, s *residue, rest []addend) {
	head := l.sum[0]
	rest = l.sum[1:]
	if head.b == nil {
		return k, head.a, nil, nil, rest
	}
	require(head.c == 1 || head.c == -1 && len(rest) == 0, "a factor before a product: "+l.text)
	k = fusion{square: head.a == head.b, wait: l.to.wide, minus: head.c < 0}
	if c := 1 + oneIf(k.square); len(rest) > 0 && (rest[0].c == c || rest[0].c == -c) {
		s, k.start = rest[0].a, plusS
		if rest[0].c < 0 {
			k.start = lessS
		}
		if s.wide {
			require(k.start == plusS, "a product that waited is added: "+l.text)
			k.start = waited
		}
		rest = rest[1:]
	}
	return k, head.a, head.b, s, rest
}

// ranges384 finds the values that have to be upToP, and stops the generator if one is not. Among them are the last values
// of pinned names, which other pieces take as given, but for those that are named as unbound.
func ranges384(p *lines, free ...string) map[*residue]bool {
	wanted := map[*residue]bool{}
	for name := range p.fixed {
		wanted[p.now[name]] = !slices.Contains(free, name)
	}
	for _, l := range slices.Backward(p.list) {
		k, a, b, s, rest := fused(l)
		for _, t := range rest {
			require(t.b == nil && !t.a.wide && (t.c == 1 || t.c == -1), "no code for "+l.text)
			wanted[t.a] = true
		}
		if k.start == lessS {
			wanted[s] = true
		}
		if b == nil && (wanted[l.to] || l.sum[0].c == 2) {
			wanted[a] = true
		}
	}
	for _, l := range p.list {
		_, a, b, s, rest := fused(l)
		pair := b == nil && a.class == aboveH
		require(!pair || len(rest) == 1 && rest[0].a.class == aboveH && l.sum[0].c == 1, "a value above H needs another: "+l.text)
		require(b != nil || l.sum[0].c == 1 || l.sum[0].c == 2 && !l.half, "no code for "+l.text)
		for _, x := range []*residue{a, b, s} {
			require(x == nil || pair || x.class != aboveH && (x.class == upToP || !wanted[x]) && (!x.wide || x == s), "the range of an operand of "+l.text)
		}
		for _, t := range rest {
			require(pair || t.a.class == upToP, "the range of "+t.a.name+" in "+l.text)
		}
		adds := slices.ContainsFunc(rest, func(t addend) bool { return t.c > 0 }) || b == nil && l.sum[0].c == 2
		if !pair && !wanted[l.to] && (adds || b == nil && a.class == unbound) {
			l.to.class = unbound
		}
		require(pair || l.to.loose == (l.to.class == unbound), "~ is for sums that stay unbound, and = for the others: "+l.text)
	}
	return wanted
}

// write turns lines into code. A value that only the next line reads, as the first of a sum, stays in acc.
func (g *writer384) write(p *lines, wanted map[*residue]bool, how int) {
	var held, atSI *residue // no leaf of a line changes SI
	place := func(x *residue, to GPPhysical) placed {
		if x == nil || x.wide {
			return nil
		} else if how == inPlace384 {
			require(!x.inRow, "the row needs a register")
			return from(byteAt(x.at-intoFrame, RSI))
		}
		if to == RSI && x == atSI {
			return from(byteAt(0, RSI))
		} else if to == RSI {
			atSI = x
		}
		return g.point(x, to)
	}
	sum := func(name string, x *residue) {
		self := x == nil || x == held
		operand := func(w placed) []Op {
			if self {
				return []Op{acc[0], acc[1], acc[2], acc[3], acc[4], acc[5]}
			}
			return w.six()
		}
		var w placed
		if !self {
			w = place(x, RCX)
		}
		if how != byCalls {
			sumsOnAcc[name](g.file, operand(w))
			return
		}
		leaf := name
		if self && x != nil {
			leaf += "self"
		}
		g.call(leaf, func() {
			sumsOnAcc[name](g.file, operand(from(byteAt(0, RCX))))
			g.RET()
		})
	}
	for i, l := range p.list {
		g.note("%s", l.text)
		k, a, b, s, rest := fused(l)
		result, plus := acc, "plus"
		if wanted[l.to] {
			plus = "tightly"
		}
		if a.class == aboveH {
			plus = "aboveH"
		}
		switch {
		case b == nil:
			if held != a && how == inPlace384 {
				copyWords(g.file, acc, place(a, nil).six())
			} else if held != a {
				place(a, RSI)
				sum("load", nil)
			}
			held = a
			if l.half {
				sum("half", nil)
			} else if l.sum[0].c == 2 {
				sum(plus, a)
			}
		case how == inPlace384:
			multiply(g.file, k, place(a, nil), place(b, nil), place(s, nil), byteAt(0, RSP))
			if k.start == waited {
				g.LEAQ(byteAt(1, RBP), RDI)
				result = reduce384(g.file, byteAt(0, RSP), RDI, k.minus)
			} else if !k.wait {
				result = reduce384(g.file, byteAt(0, RSP), imm8(k.bias()), k.minus)
			}
		default:
			place(a, RSI)
			if !k.square {
				place(b, RCX)
			}
			place(s, R15)
			g.call(k.name(), func() { g.leaf(k) })
			if k.minus {
				sum("opposite", nil)
			}
		}
		if b != nil || l.sum[0].c == 2 {
			held = nil
		}
		for _, t := range rest {
			if t.c > 0 {
				sum(plus, t.a)
			} else {
				sum("less", t.a)
			}
			held = nil
		}
		if !k.wait && result[0] == acc[0] {
			held = l.to
		}
		switch {
		case k.wait || held != nil && !l.to.pinned && i+1 < len(p.list) && p.onlyBegins(l.to, p.list[i+1]):
		case how == byCalls:
			place(l.to, RDI)
			sum("store", nil)
		default:
			copyWords(g.file, place(l.to, RDI).six(), result)
		}
	}
}

// leaf is a product of the elements at SI and CX, with s at R15. CX is lost.
func (g *writer384) leaf(k fusion) {
	frame := byteAt(8, RSP)
	g.timed(g.unit, nil, func() {
		taken := []GPPhysical{RCX}
		var s placed
		if k.start != bare {
			s = from(byteAt(0, R15))
		}
		multiply(g.file, k, from(byteAt(0, RSI)), from(byteAt(0, RCX)), s, frame, taken[oneIf(k.square):]...)
		if !k.wait {
			g.LEAQ(byteAt(k.bias(), RBP), RDI)
		}
	})
	if k.wait {
		g.RET()
		return
	}
	g.leaves["reduce"] = func() {
		g.timed(g.unit, nil, func() { reduce384(g.file, frame, RDI, false) })
		g.RET()
	}
	g.JMP(unitAt("full384reduce"))
}
