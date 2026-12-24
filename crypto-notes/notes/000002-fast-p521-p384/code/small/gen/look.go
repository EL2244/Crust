package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A combShape says which signs of m = 2k − n = Σ ±2^i, i < signs, make up the entries that a comb adds: [k]G = [m]H for
// H = G/2. A leaf is an entry in each lane, from the table of its set.
type combShape struct {
	*laneField
	curve               elliptic.Curve
	sets, leaves, signs int
	scale               int64                                          // of the entries, as a power of two
	set, twin           func(leaf int) int                             // twin reads the same set at the same time, or is nothing
	teeth               func(leaf, lane int) (places []int, first int) // and the row at which their entries begin
	below               func(leaf, lane int) int                       // by how many places the leaf lies above its entry
	turned              func(leaf, lane int) bool                      // takes the opposite
	negate              func(g *graph, y *value, k, j int) *value      // limb k of ±y, for leaf j of the step
	asks                int                                            // lines that a look-up asks for
	pairs               bool                                           // see look
	signMasks           func(f *file)                                  // what negate needs
}

var anyLanes = same(-1<<63, 1<<63-1)

// rows has the entries of a set as (F²x, F³y), at the scale F. The top tooth has +, and tooth j if bit j of the row is
// set. Rows that no lane takes are zero.
func (c *combShape) rows(set int) (rows [32][2]*big.Int) {
	n, p := c.curve.Params().N, c.curve.Params().P
	for r := range rows {
		rows[r] = [2]*big.Int{new(big.Int), new(big.Int)}
	}
	for _, lane := range []int{0, 1} {
		places, first := c.teeth(set, lane)
		for r := range 1 << (len(places) - 1) {
			m := new(big.Int)
			for j, at := range places {
				power := new(big.Int).Lsh(big.NewInt(1), uint(at-c.below(set, lane)))
				if r>>j&1 == 0 && j < len(places)-1 {
					power.Neg(power)
				}
				m.Add(m, power)
			}
			m.Mul(m, new(big.Int).Rsh(new(big.Int).Add(n, big.NewInt(1)), 1))
			x, y := c.curve.ScalarBaseMult(m.Mod(m, n).Bytes())
			F := new(big.Int).Exp(big.NewInt(2), big.NewInt(c.scale), p)
			x.Mul(x, F).Mul(x, F)
			y.Mul(y, F).Mul(y, F).Mul(y, F)
			rows[first+r] = [2]*big.Int{x.Mod(x, p), y.Mod(y, p)}
		}
	}
	return rows
}

// entries looks up all leaves.
func (c *combShape) entries(m *program) []pointPair {
	leaf := make([]pointPair, c.leaves)
	for i := range leaf {
		if leaf[i].x == nil {
			group := []int{i}
			if c.twin(i) != nothing {
				group = append(group, c.twin(i))
			}
			if c.pairs {
				group = append(group, i+1, c.twin(i+1))
			}
			x, n := c.look(m, 0, group), c.look(m, 1, group)
			for j, at := range group {
				leaf[at].x, leaf[at].n = x[j], n[j]
			}
		}
		for l := range 4 {
			places, _ := c.teeth(i, l)
			leaf[i].of[l] = signs{places}.up(-c.below(i, l))[0]
		}
		leaf[i].of.neverZero(c.group)
		c.fits(i)
	}
	return leaf
}

// fits stops the generator unless each lane finds its entries among those that rows makes for the lanes 0 and 1. So the
// first four lanes stand for all.
func (c *combShape) fits(leaf int) {
	entry := func(leaf, lane int) string {
		places, first := c.teeth(leaf, lane)
		return fmt.Sprint(signs{places}.up(-c.below(leaf, lane))[0], first)
	}
	for l := range c.lanes() {
		require(entry(leaf, l) == entry(c.set(leaf), min(l, 1)), "the table lacks these entries")
	}
}

func (c *combShape) width(k int) int { i := slices.Index(c.limb, k); return c.at[i+1] - c.at[i] }

// look is part 0 (x) or 1 (y) of the entries of a leaf and its twin. With pairs it reads the next set too, and leaves
// differences and sums, which is all that level asks for.
func (c *combShape) look(m *program, part int, leaves []int) (entries []sum) {
	s := &laneStep{laneField: c.laneField, kind: "look", part: part, leaves: leaves, local: map[*waiting]element{}}
	for j := range leaves {
		r := func(k int) span {
			if t := newGraph(); part == 1 {
				return widest(c.negate(t, t.arrives(nothing, same(0, 1<<c.width(k)-1)), k, j).ranges)
			}
			return span{0, 1<<c.width(k) - 1}
		}
		if c.pairs {
			entries = append(entries, c.given(nothing, r))
		} else {
			entries = append(entries, s.gives(r))
		}
	}
	for j := range 2 * oneIf(c.pairs) {
		for _, a := range []sum{entries[2+j].less(entries[j]), entries[j].and(entries[2+j])} {
			t := newGraph()
			for _, e := range entries {
				s.local[e[0].waiting] = c.each(func(k int) *value { return t.arrives(nothing, e[0].ranges(k)) })
			}
			s.sums, s.forms = append(s.sums, a), append(s.forms, firstFactor)
			e := s.added(t, len(s.sums)-1)
			s.gives(func(k int) span { return widest(e[k].ranges) })
		}
	}
	if c.pairs { // scan finds the table, the rows and the masks of the second set behind those of the first
		require(c.set(leaves[2]) == c.set(leaves[0])+1 && leaves[2] == leaves[0]+1 && leaves[3] == leaves[1]+1, "not neighbours")
		m.sums = append(m.sums, s)
	}
	s.point = func(f *file) {
		f.LEAQ(NewDataAddr(NewStaticSymbol(c.table()), planeBytes*c.planes()*(2*c.set(leaves[0])+part)), RSI)
		f.LEAQ(byteAt(rowsAt+c.vector()*leaves[0], RSP), RDX)
		for j := range min(len(leaves), 2) * part {
			f.LEAQ(byteAt(c.masksAt()+c.vector()*leaves[j], RSP), laneOperands[2+j])
		}
	}
	s.own = func(f *file, g *graph) { c.scan(f, g, s, part, entries) }
	return entries
}

// A table has planes for x and then for y of each set: plane i has the bits from 32i on of its 32 entries.
const planeBytes = 128

func (c *combShape) planes() int   { return (c.curve.Params().BitSize + 31) / 32 }
func (c *combShape) table() string { return "L" + c.label(0) + "_comb" }

func (c *combShape) writeTable(f *file) {
	f.line("\trodata\n\t.p2align 6\n%s:", c.table())
	for set := range c.sets {
		rows := c.rows(set)
		for i := range 2 * c.planes() {
			for r := 0; r < 32; r += 8 {
				var w []any
				for _, e := range rows[r : r+8] {
					w = append(w, new(big.Int).Rsh(e[i/c.planes()], uint(32*(i%c.planes()))).Uint64()&(1<<32-1))
				}
				f.line("\t.long %#x, %#x, %#x, %#x, %#x, %#x, %#x, %#x", w...)
			}
		}
	}
	f.line("\t.text")
}

// upperRows are K1 and, for the second set, K3.
var upperRows = []int{ownMask, secret(1)}

// scan reads all of a part of a set at SI. DX points to eight rows, in the order in which unpacking parts the leaves. A
// permutation picks among sixteen entries, and a mask has the rows from 16 on. y is negated under the masks at CX and R8.
// All that is of the second set lies behind.
func (c *combShape) scan(f *file, g *graph, s *laneStep, part int, entries []sum) {
	any, sets := anyLanes, 1+oneIf(c.pairs)
	var rows []*value
	for t := range sets {
		if move(f, 15-t, byteAt(32*t, RDX), z(15-t)); !c.wide {
			f.VPTESTMD(wideWords(slices.Repeat([]uint64{16<<32 | 16}, 4)), z(15-t), kreg(1+2*t))
		}
		rows = append(rows, g.arrives(15-t, any))
	}
	for line := range c.asks { // code, as the products do
		f.PREFETCHT1(byteAt(64*line, R10))
	}
	if c.asks > 0 {
		f.ADDQ(imm32(64*c.asks), R10)
	}
	if part == 1 && c.signMasks != nil {
		c.signMasks(f)
	}
	plane := func(t, i int) *value {
		half := func(at int) *value {
			at += planeBytes * (2*c.planes()*t + i)
			return g.op("VPERMT2D", nothing, allLanes, g.load(byteAt(at, RSI), any), rows[t], g.load(byteAt(at+c.vector(), RSI), any), unknown)
		}
		if c.wide { // among all 32
			return half(0)
		}
		return g.op("VMOVDQA32", nothing, upperRows[t], half(0), nil, half(64), unknown)
	}
	var words [4][9]*value
	var sums []func(int) *value
	for i := range s.sums {
		sums = append(sums, s.adds(g, i))
	}
	done := 0
	for w := range (c.planes() + 1) / 2 {
		for t := range sets {
			low := plane(t, 2*w)
			high := low // the last word of P-521 has nine bits
			if 2*w+1 < c.planes() {
				high = plane(t, 2*w+1)
			}
			for j := range len(entries) / sets {
				words[2*t+j][w] = g.op([]string{"VPUNPCKLDQ", "VPUNPCKHDQ"}[j], nothing, allLanes, nil, low, high, unknown)
			}
		}
		for ; done < c.limbs() && c.at[done+1] <= 64*(w+1); done++ {
			k, at := c.limb[done], c.at[done]
			put := func(x *value, j int) {
				within(element{x}, func(int) ranges { return s.out[j].ranges(k) })
				g.store(x, byteAt(c.vector()*k, laneResults[j]))
			}
			for j, e := range entries {
				x := words[j][at/64]
				if at/64 < w && c.at[done+1] > 64*w {
					x = g.op("VPSHRDQ", at%64, allLanes, nil, x, words[j][w], unknown)
				} else if at%64 > 0 {
					x = g.op("VPSRLQ", at%64, allLanes, nil, nil, x, func(_, _ span) span { return span{0, 1<<(64-at%64) - 1} })
				}
				if top := c.pairs && c.at[done+1]%64 == 0; !top && (part == 0 || c.signMasks != nil) { // else the shift has cut x, or negate cuts y
					x = g.low(x, c.width(k))
				}
				if part == 1 {
					x = c.negate(g, x, k, j)
				}
				if !c.pairs {
					put(x, j)
				} else {
					s.local[e[0].waiting][k] = x
				}
			}
			for j, add := range sums {
				put(add(k), j)
			}
		}
	}
}

// begin writes a routine in four lanes up to its last step. It asks for its first calls, and for the first texts.
func (c *combShape) begin(f *file, m *program, symbol string, steps []*laneStep, early int) {
	body := x86File()
	body.forIFMA, body.unit = f.forIFMA, symbol
	frame := m.run(body, steps)
	m.enter(f, symbol, frame, fmt.Sprintf("BASE on %s in four lanes: SI points to the scalar, DI to the result.", c.curve.Params().Name))
	ahead(f, "calls", f.PREFETCHT1, LabelRef("L"+symbol), f.to("steps")+LabelRef(fmt.Sprint("+", callsAhead)))
	ahead(f, "texts", f.PREFETCHT1, unitAt(m.label(0)), unitAt(m.label(early)))
	c.digits(f)
	if m.asks == nil { // products and look-ups ask for the texts that follow, to the end
		f.LEAQ(codeAt(unitAt(m.label(early))), R10)
	}
	f.label("steps")
	f.line("%s", strings.TrimSuffix(body.String(), "\n"))
}

// The frame, in bytes: the signs, for each leaf its rows and its mask, and the slots.
const signsAt, rowsAt = 0, 128

func (c *combShape) masksAt() int { return rowsAt + c.vector()*c.leaves }
func (c *combShape) slotsAt() int { return rowsAt + 2*c.vector()*c.leaves + c.vector() }

// digits finds the rows and masks. A product brings the lower teeth together; its terms are tried for all teeth.
// Bit j of a row says that tooth j has the sign of the top one, and the entry is negated if that is −.
func (c *combShape) digits(f *file) {
	offset := new(big.Int).Lsh(big.NewInt(1), uint(c.signs))
	offset.Sub(offset, c.group).Rsh(offset.Sub(offset, big.NewInt(1)), 1)
	clear32(f, RAX)
	words := (c.planes() + 1) / 2
	for i := range words {
		f.VMOVQ(at(i, RSI), X0) // through a vector (x86.go)
		f.VMOVQ(X0, RCX)
		f.MOVQ(U64(new(big.Int).Rsh(offset, uint(64*i)).Uint64()), RAX)
		f.ADCQ(RCX, RAX)
		f.MOVQ(RAX, byteAt(signsAt+8*i, RSP))
	}
	f.MOVL(I32(0), EAX)
	f.MOVQ(RAX, byteAt(signsAt+8*words, RSP))
	clear32(f, RCX) // the top word of the scalar, which a signal would save
	g, m, any := newGraph(), maskSet{}, anyLanes[0]
	byLane := func(x [8]int64) *value {
		if c.wide {
			return g.eight(func(l, h int) int64 { return x[l+4*h] })
		}
		return g.constant([4]int64(x[:4]))
	}
	rows := make([]*value, c.leaves)
	for leaf := range rows {
		places := make([][]int, c.lanes())
		var down, keep, gather, top, ones, first, turn [8]int64
		from, shift := never, 0
		for l := range places {
			p, row := c.teeth(leaf, l)
			places[l], first[l], from = p, int64(row), min(from, p[0]/8)
			shift = max(shift, p[len(p)-2]-p[0]-len(p)+2)
		}
		upper := from + oneIf(slices.Max(places[len(places)-1])-8*from > 63)
		for l, p := range places {
			n := len(p) - 1
			require(0 <= p[n]-8*upper && p[n]-8*upper < 64 && p[n-1]-8*from < 64, "a tooth lies outside its word")
			down[l], top[l], ones[l], turn[l] = int64(p[0]-8*from), int64(p[n]-8*upper), 1<<n-1, -int64(oneIf(c.turned(leaf, l)))
			for j, at := range p[:n] {
				keep[l], gather[l] = keep[l]|1<<(at-p[0]), gather[l]|1<<(shift+j-at+p[0])
			}
			for bits := range int64(1) << n {
				spread := int64(0)
				for j, at := range p[:n] {
					spread |= bits >> j & 1 << (at - p[0])
				}
				require(uint64(spread)*uint64(gather[l])&(1<<52-1)>>shift&uint64(ones[l]) == uint64(bits), "the teeth do not come together")
			}
		}
		moved := func(at int, by [8]int64) *value {
			return g.op("VPSRLVQ", nothing, allLanes, nil, g.spread(byteAt(signsAt+at, RSP), any), byLane(by), unknown)
		}
		kept := g.op("VPANDQ", nothing, allLanes, nil, moved(from, down), byLane(keep), func(_, b span) span { return span{0, b.hi} })
		lower := g.shr(g.mulLow(g.zero(), kept, byLane(gather)), shift)
		minus := g.sub(g.low(moved(upper, top), 1), g.constant(all(1)))
		const xorAnd, xor = 0x28, 0x3c
		rows[leaf] = g.op("VPTERNLOGQ", xorAnd, allLanes, lower, minus, byLane(ones), func(_, b span) span { return span{0, b.hi} })
		if first != [8]int64{} {
			rows[leaf] = g.add(rows[leaf], byLane(first))
		}
		g.store(g.op("VPTERNLOGQ", xor, allLanes, minus, byLane(turn), byLane(turn), unknown), byteAt(c.masksAt()+c.vector()*leaf, RSP))
		twin := leaf // the first of the two; a leaf that is one itself waits for the second
		for other := range leaf {
			if c.twin(other) == leaf {
				twin = other
			}
		}
		if c.twin(leaf) == nothing {
			both := g.add(rows[twin], g.shl(rows[leaf], 32))
			g.store(g.op("VPSHUFD", 0xd8, allLanes, nil, nil, both, unknown), byteAt(rowsAt+c.vector()*twin, RSP))
		}
	}
	g.emit(f, &m)
}
