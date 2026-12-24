package main

import (
	"fmt"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/build"
	"github.com/mmcloughlin/avo/gotypes"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The units for AVX2, which multiplies the low 32 bits of two words. They work on four elements at a time. A plane has
// two signed limbs of each; avx2_amd64.go has the layout and the bounds on limbs. This file has what both curves share:
// mul, sum, move and scan on runs of elements, then double and step, written from tables of rounds. avx2_384.go and
// avx2_521.go have the products and carries.
//
// DI points at the result d, SI and DX at the operands, R8 at the scratch, and CX counts. Plane j of four elements lies
// in Yj. AVX2 has no arithmetic shift of 64 bits, so sums of products start from a positive multiple of p, or from a
// power of two that is taken off again, and are shifted as unsigned numbers.

// A pairs is one of the two fields.
type pairs struct {
	name   string
	planes int
	// spread writes what the product needs of a plane of its second factor, which is in r, to the three vectors of the
	// scratch from at on, or on P-384 to the first. It can overwrite Y13 to Y15.
	spread  func(r VecPhysical, at Mem)
	product func()    // the body of the subroutine
	scratch string    // how it lays out the scratch, for its head
	carry   func()    // for sums in the first registers; it keeps Y13
	fresh   limbRange // of a product; argued at fits, tested by TestPairsProducts
	fits    func(a, b limbRange) bool
}

// A limbRange is the range of limbs, in halves of the bound u on those of elements. fits384 and fits521 give the sizes.
type limbRange struct{ lo, hi int }

var anyElement = limbRange{-2, 2}

// times is the range of products, in quarters.
func (a limbRange) times(b limbRange) limbRange {
	all := []int{a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi}
	return limbRange{slices.Min(all), slices.Max(all)}
}

// The scratch of these products, from avx2_amd64.go.
var scratchPlane, scratchWords int

// vector is four words of the scratch.
func vector(i int) Mem {
	if lanes*(i+1) > scratchWords {
		fail("vector %d lies beyond scratchWords, which clear wipes", i)
	}
	return Mem{Base: scratch, Disp: 32 * i}
}

// Orders for VPSHUFD: swap the halves of each word; copy the low halves up.
const swapHalves, lowUp = 0xb1, 0xa0

// vectors are the constants of these units, four words each.
var (
	vectors     [][4]uint64
	vectorNames = map[int][]string{}
)

// fourWords is the address of a constant that repeats x. use names it in the assembly.
func fourWords(use string, x ...uint64) Mem {
	v := [4]uint64{x[0], x[1%len(x)], x[2%len(x)], x[3%len(x)]}
	i := slices.Index(vectors, v)
	if i < 0 {
		i, vectors = len(vectors), append(vectors, v)
	}
	if !slices.Contains(vectorNames[i], use) {
		vectorNames[i] = append(vectorNames[i], use)
	}
	return NewDataAddr(Symbol{Name: "vectors", Static: true}, 32*i)
}

// annotate adds what avo cannot write: the head of the file, and the names of the constants.
func annotate(text string) string {
	head := fmt.Sprintf(`
// avx2_amd64.go and division30_amd64.go have the contracts of the units and the ranges of limbs. In the units of the
// fields, plane j of element i lies %d·j + 8·i bytes from w, and %s points at the scratch, plane %d. Arguments reach
// general registers through X15 (secrets.go). Comments at the end of the file name the constants.
`, plane(base, 1).Disp, scratch.Asm(), scratchPlane)
	text = strings.Replace(text, "\n// func ", head+"\n// func ", 1)
	for i, names := range vectorNames {
		data := fmt.Sprintf("\nDATA vectors<>+%d(SB)", 32*i)
		text = strings.Replace(text, data, "\n// "+strings.Join(names, "; ")+data, 1)
	}
	return text
}

func writeVectors() {
	GLOBL("vectors", RODATA|NOPTR)
	for i, v := range vectors {
		for j, x := range v {
			DATA(32*i+8*j, U64(x))
		}
	}
}

// both is a word with two limbs.
func both(low, high int32) uint64 { return uint64(uint32(high))<<32 | uint64(uint32(low)) }

// fetch2 is fetch through X15.
func fetch2(argument gotypes.Component, to Register) {
	VMOVQ(addr(argument), X15)
	VMOVQ(X15, to)
}

// open2 opens a function whose first argument is w, with doc at its head. It points the registers given at the elements
// that the next arguments name, and scratch at its plane, also for sum, move and scan, which do not use it.
func open2(name, doc string, elements map[string]Register) {
	implement(name)
	Comment(strings.Split(doc, "\n")...)
	fetch2(Param("w"), RAX)
	for _, p := range []string{"d", "a", "b", "x", "y"} {
		if r := elements[p]; r != nil {
			fetch2(Param(p), r)
			LEAQ(index(RAX, r), r)
		}
	}
	LEAQ(plane(RAX, scratchPlane), scratch)
}

// fours runs body on the CX elements from DI, SI and DX on, four at a time, and stores the planes that it leaves in the
// first registers. next moves SI and DX on.
func (f pairs) fours(body, next func()) {
	Label("four")
	body()
	CMPQ(RCX, U8(lanes))
	JAE(LabelRef("whole"))
	Comment("The lanes from CX on keep their values.")
	VMOVQ(RCX, X15)
	VPBROADCASTQ(X15, Y15)
	VPCMPGTQ(fourWords("numbers of lanes", 0, 1, 2, 3), Y15, Y15)
	for j, r := range Y[:f.planes] {
		VMOVDQU(plane(RDI, j), Y14)
		VPBLENDVB(Y15, r, Y14, r)
	}

	Label("whole")
	for j, r := range Y[:f.planes] {
		VMOVDQU(r, plane(RDI, j))
	}
	ADDQ(U8(8*lanes), RDI)
	SUBQ(U8(lanes), RCX)
	JLE(LabelRef("done"))
	next()
	JMP(LabelRef("four"))

	Label("done")
	VZEROUPPER()
	RET()
}

// load reads the planes of four elements into the first registers, or those of one if step is 0. Those loads
// of eight bytes are unrolled, and the address of each stays the same in a call (secrets.go; TestSteppingLoads).
func (f pairs) load(from, step Register) {
	TESTQ(step, step)
	JEQ(LabelRef("single"))
	for j, r := range Y[:f.planes] {
		VMOVDQU(plane(from, j), r)
	}
	JMP(LabelRef("loaded"))

	Label("single")
	for j, r := range Y[:f.planes] {
		VPBROADCASTQ(plane(from, j), r)
	}

	Label("loaded")
}

// mul spreads a single b only once.
func (f pairs) mul() {
	if !f.fits(anyElement, anyElement) {
		fail("elements are too large for a product")
	}
	step := RBX
	open2("mul"+f.name, "d[i] = a[i]·b[i·step] for i < n. DI, SI and DX point at d, a and b, and BX is the step in bytes.", map[string]Register{"d": RDI, "a": RSI, "b": RDX})
	fetch2(Param("n"), RCX)
	fetch2(Param("step"), step)
	SHLQ(U8(5), step)
	setFlags()
	f.fours(func() {
		f.load(RDX, step)
		Comment("b goes to the scratch, in the form that the product reads.")
		for j, r := range Y[:f.planes] {
			f.spread(r, vector(3*j))
		}

		Label("spread")
		call("product" + f.name)
	}, func() {
		ADDQ(U8(8*lanes), RSI)
		ADDQ(step, RDX)
		TESTQ(step, step)
		JEQ(LabelRef("spread"))
	})

	subroutine("product"+f.name, "The elements at SI times those spread at R8 come out in %s to %s. All vector registers are overwritten,\n"+
		"no general one. The spread factor stays, for mul to use again; the rest of the scratch may be overwritten.\n"+f.scratch,
		Y0, Y[f.planes-1])
	f.product()
	RET()
}

// sum makes −b as ^b + 1.
func (f pairs) sum() {
	sign := Y13
	open2("sum"+f.name, "d[i] = a[i] ± b[i] for i < n, limb by limb, then one carry. Y13 has sign, 0 or all ones.", map[string]Register{"d": RDI, "a": RSI, "b": RDX})
	fetch2(Param("n"), RCX)
	VPBROADCASTQ(addr(Param("sign")), sign)
	f.fours(func() {
		for j, r := range Y[:f.planes] {
			VPXOR(plane(RDX, j), sign, r)
			acc(VPADDD, plane(RSI, j), r)
			acc(VPSUBD, sign, r)
		}
		Comment("Each limb carries into the next, all at once.")
		f.carry()
	}, func() {
		ADDQ(U8(8*lanes), RSI)
		ADDQ(U8(8*lanes), RDX)
	})
}

// move copies runs, or repeats one element if step is 0.
func (f pairs) move() {
	step := RBX
	open2("move"+f.name, "d[i] = a[i·step] for i < n.", map[string]Register{"d": RDI, "a": RSI})
	fetch2(Param("n"), RCX)
	fetch2(Param("step"), step)
	SHLQ(U8(5), step)
	f.fours(func() { f.load(RSI, step) }, func() { ADDQ(step, RSI) })
}

// scan picks for up to four digits by a shuffle of bytes, which gives zero outside their groups of four entries (chapter 5).
// A plane of a group has the low limbs of its entries in one half of a vector and the high limbs in the other (weave in
// avx2_amd64.go), since VPSHUFB works within halves. Digits are read sixteen bytes at a time (secrets.go, prefetchers).
func (f pairs) scan() {
	table, size, bytes, order, t := RSI, RBX, Y14, Y13, Y12
	open2("scan"+f.name, "d[i] = entry digits[i]>>1&63 of t, negated if digits[i]&negate is 1, for i < n ≤ 4.\n"+
		"SI runs through all of t, BX counts its words, and DX points at the digits.", map[string]Register{"d": RDI})
	fetch2(Param("n"), RCX)
	fetch2(Param("t").Base(), table)
	fetch2(Param("t").Len(), size)
	fetch2(Param("digits").Base(), RDX)
	f.fours(func() {
		Comment("Bits 1 to 6 of a digit are its entry i. Y14 gets the bytes 4i to 4i + 3 for each digit, in both halves.")
		VBROADCASTI128(Mem{Base: RDX}, bytes)
		VPSHUFB(fourWords("the low byte of each digit, four times", 0x0202020200000000, 0x0606060604040404), bytes, bytes)
		VPAND(fourWords("bits 1 to 6", 0x7e7e7e7e7e7e7e7e), bytes, bytes)
		acc(VPADDB, bytes, bytes)
		VPOR(fourWords("bytes of an entry", 0x0302010003020100), bytes, bytes)
		for _, r := range Y[:f.planes] {
			VPXOR(r.AsX(), r.AsX(), r.AsX())
		}

		Label("group")
		Comment("The saturating sum sets the top bit of each byte of 16 or more, and VPSHUFB gives zero for these. Each group",
			"subtracts 16, modulo 256, so in up to 16 groups a digit's bytes are below 16 in one group at most.")
		VPADDUSB(fourWords("128 − 16", 0x7070707070707070), bytes, order)
		acc(VPSUBB, fourWords("bytes of a group", 0x1010101010101010), bytes)
		for j, r := range Y[:f.planes] {
			VMOVDQU(Mem{Base: table, Disp: 32 * j}, t)
			VPSHUFB(order, t, t)
			VPOR(t, r, r)
		}
		ADDQ(U32(32*f.planes), table)
		SUBQ(U8(4*f.planes), size)
		JGT(LabelRef("group"))
		Comment("Low and high limbs are paired, and negated by a mask.")
		VMOVDQU(Mem{Base: RDX}, t.AsX())
		VPMOVZXWQ(t.AsX(), t)
		VPBROADCASTQ(addr(Param("negate")), bytes)
		VPAND(bytes, t, t)
		VPXOR(bytes.AsX(), bytes.AsX(), bytes.AsX())
		VPSUBQ(t, bytes, t)
		VMOVDQU(fourWords("pairs of low and high limbs", both(0, 4), both(1, 5), both(2, 6), both(3, 7)), order)
		for _, r := range Y[:f.planes] {
			VPERMD(r, order, r)
			VPXOR(t, r, r)
			acc(VPSUBD, t, r)
		}
	}, func() { Comment("Not reached, since n ≤ 4.") })
}

// A pairRound makes four products side by side (chapter 10). Each string has a place for each lane. The factors are sums
// of names; a lane with _ multiplies what the loads leave there, and no name takes its result. Results get the names
// in out, once the sums in add have joined them; there a digit names the product of a lane. So the first round of
// stepping makes the products p0 = n·e, p1 = (b − X)² and p2 = −m·e, and then r = p0 − p2 − w, I = p1 + p1 and
// N = p2 + w. A name stands for a place, so it has the value of the turn before until its round has stored.
type pairRound struct{ out, a, b, add string }

// formulas spells a round out for the assembly: its products, and the sums that follow if it has any. A product that a
// sum changes or takes is named by its lane.
func (r pairRound) formulas() (products, sums string) {
	lane := strings.NewReplacer("0", "p0", "1", "p1", "2", "p2", "3", "p3")
	spaced := strings.NewReplacer("+", " + ", "-", " − ")
	factor := func(sum string) string {
		if len(terms(sum)) > 1 {
			return "(" + spaced.Replace(sum) + ")"
		}
		return strings.Replace(sum, "-", "−", 1)
	}
	var p, s []string
	for l, out := range strings.Fields(r.out) {
		a, b, add := strings.Fields(r.a)[l], strings.Fields(r.b)[l], strings.Fields(r.add + " _ _ _ _")[l]
		if add != "_" {
			add = strings.Join(terms(add), "+")
			s = append(s, fmt.Sprintf("%s = p%d", out, l)+spaced.Replace(strings.ReplaceAll("+"+lane.Replace(add), "+-", "-")))
		}
		if add != "_" || strings.Contains(r.add, fmt.Sprint(l)) {
			out = fmt.Sprint("p", l)
		}
		if a != "_" {
			p = append(p, out+" = "+factor(a)+"·"+factor(b))
		}
	}
	return strings.Join(p, ", "), strings.Join(s, ", ")
}

// doubling is frame.double, with s for σ, eta for η, ee for e², u for w² and tt for t².
var doubling = []pairRound{
	{"ee G u tt", "H-s-t H-s-t H-s t", "H-s-t s H-s t", ""},
	{"s eta t H", "G G-u G-u G-u", "ee eta G-u tt", ""},
}

// stepping is a turn of frame.steps for the column (x, n), begun at another place (see pairs.join). Here m is the n of
// the column before, v the x of the next, and EE = E². With h = b − X:
//
//	N = w − m·e   r = n·e − N   I = 2h²        (frame.steps calls N and r Y and m)
//	E = r² − 2·(b + 2X)·I       d = 2·N·h
//	k = r·E + d·I               j = k + d·I
//	D = 2k·d   EEE = E³   Nn = 2·j·N   z ← z·E²
//	e ← e·E³   X = x·z + D   w = 2·(Nn + E²)·k   b = v·z
var stepping = []pairRound{
	{"r I N _", "n b-X -m _", "e b-X e _", "-2-w 1 w _"},
	{"E _ d _", "r b+X+X N _", "r I b-X _", "-1-1 _ 2 _"},
	{"k EE j _", "E E d _", "r E I _", "2 _ 0+2 _"},
	{"D EEE Nn z", "k+k EE j z", "d E N EE", "_ _ 2 _"},
	{"e X w b", "e x Nn+EE v", "EEE z k z", "_ D 2 _"},
}

// A source is a load that serves some lanes of four sums, with a coefficient for each.
type source struct {
	at    Op
	whole bool // four elements, or else one
	odd   bool // whether the one lies in an odd lane
	times [lanes]int32
	names [lanes]string // for comments
}

// remark writes what an instruction takes from s for the lanes with a sign.
func (s source) remark(verb string, signs [lanes]int32) {
	text := [lanes]string{"_", "_", "_", "_"}
	for l, c := range signs {
		if c != 0 {
			text[l] = map[bool]string{true: "−"}[c < 0] + s.names[l]
		}
	}
	Commentf("%s (%s)", verb, strings.Join(text[:], " "))
}

// sources lists what the sums take. A name that only its own lane takes comes by a load of its four elements, any other
// by a load of one. find gives the address of a name and its lane, plus 4 for a column, so that a column is never loaded
// as four elements. A sum that stands in the same lane of made is taken from held, the register that has made. So
// "e b-X e _" after "n b-X -m _" takes held for lane 1, and the one element e for lanes 0 and 2.
func sources(sums, made string, held Register, find func(name string) (Mem, int)) (list []source) {
	takes := func(sum, name string) bool {
		return slices.Contains(terms(sum), name) || slices.Contains(terms(sum), "-"+name)
	}
	add := func(s source, lane int, times int32, name string) {
		i := slices.IndexFunc(list, func(t source) bool { return t.at == s.at && t.whole == s.whole })
		if i < 0 {
			i, list = len(list), append(list, s)
		}
		list[i].times[lane] += times
		list[i].names[lane] = name
	}
	places := strings.Fields(sums)
	for lane, sum := range places {
		if made != "" && sum == strings.Fields(made)[lane] && len(terms(sum)) > 1 {
			add(source{at: held, whole: true}, lane, 1, strings.ReplaceAll(sum, "-", "−"))
			places[lane] = "_"
		}
	}
	for lane, sum := range places {
		for _, term := range terms(sum) {
			name, minus := strings.CutPrefix(term, "-")
			at, home := find(name)
			elsewhere := takes(strings.Join(slices.Delete(slices.Clone(places), lane, lane+1), "+"), name)
			s := source{at: at, odd: home%2 == 1}
			if home == lane && !elsewhere {
				s = source{at: at.Offset(-8 * lane), whole: true}
			}
			if isLane(name) {
				name = "p" + name
			}
			add(s, lane, sign(minus), name)
		}
	}
	return list
}

func sign(minus bool) int32 {
	if minus {
		return -1
	}
	return 1
}

// isLane says whether a name in add is a digit.
func isLane(name string) bool { return '0' <= name[0] && name[0] < '0'+lanes }

// A loader gives the operand for a source. It brings a single element into a register once, to the lanes that take it.
type loader struct {
	held  map[Op]VecPhysical
	lanes map[Op]int
}

func newLoader(lists ...[]source) loader {
	ld := loader{map[Op]VecPhysical{}, map[Op]int{}}
	for _, s := range slices.Concat(lists...) {
		for l, c := range s.times {
			if c != 0 {
				ld.lanes[s.at] |= 1 << l
			}
		}
	}
	return ld
}

// load reads the half of a vector that has the element, sixteen bytes, since the address steps from plane to plane
// (secrets.go). So it comes to the even or to the odd lanes, and to the others by a shuffle.
func (ld loader) load(s source) Op {
	if s.whole {
		return s.at
	}
	if ld.held[s.at] == nil {
		const even, odd = 0b0101, 0b1010
		r, at, to := Y[2:12][len(ld.held)], s.at.(Mem), ld.lanes[s.at]
		ld.held[s.at] = r
		if s.odd {
			at = at.Offset(-8)
		}
		VBROADCASTI128(at, r)
		if s.odd && to&even != 0 {
			VPUNPCKHQDQ(r, r, r)
		} else if !s.odd && to&odd != 0 {
			VPUNPCKLQDQ(r, r, r)
		}
	}
	return ld.held[s.at]
}

// signed sets r to x, −x or 0 in each lane, for x from ld, and takes that off the coefficients of s.
func (s *source) signed(verb string, ld loader, r VecPhysical) {
	var signs [lanes]uint64
	s.remark(verb, s.times)
	x := ld.load(*s)
	for l, c := range s.times {
		sign := max(-1, min(c, 1))
		signs[l], s.times[l] = both(sign, sign), c-sign
	}
	if _, inMemory := x.(Mem); inMemory {
		VMOVDQU(x, r)
		x = r
	}
	VPSIGND(fourWords("signs of lanes", signs[:]...), x.(Register), r)
}

// begin sets each lane of r to one of its terms, and takes these off the list. A lane whose terms are all negative has
// to begin by a change of sign, which zeroes the other lanes, so that comes first; the others are blended in.
func (ld loader) begin(r VecPhysical, list []source) {
	var begun [lanes]bool
	fresh := true
	for l := range begun {
		added := slices.ContainsFunc(list, func(s source) bool { return s.times[l] > 0 })
		if i := slices.IndexFunc(list, func(s source) bool { return s.times[l] < 0 }); !begun[l] && !added && i >= 0 {
			if !fresh {
				fail("lanes with negative terms alone have to begin from one source")
			}
			for k, c := range list[i].times {
				begun[k] = c != 0
			}
			list[i].signed(r.Asm()+" =", ld, r)
			fresh = false
		}
	}
	for i, s := range list {
		blend, taken := 0, [lanes]int32{}
		for l, c := range s.times {
			if c > 0 && !begun[l] {
				blend, list[i].times[l], begun[l], taken[l] = blend|3<<(2*l), c-1, true, 1
			}
		}
		if blend != 0 {
			s.remark(r.Asm()+" gets", taken)
		}
		if blend != 0 && fresh {
			VMOVDQU(ld.load(s), r)
			fresh = false
		} else if blend != 0 {
			VPBLENDD(U8(blend), ld.load(s), r, r)
		}
	}
}

// add adds the sources to r.
func (ld loader) add(r VecPhysical, list []source) {
	for _, s := range list {
		for s.times != [lanes]int32{} {
			twice := !slices.ContainsFunc(s.times[:], func(c int32) bool { return c != 0 && c != 2 && c != -2 })
			s.signed(r.Asm()+map[bool]string{false: " +=", true: " += twice"}[twice], ld, Y12)
			acc(VPADDD, Y12, r)
			if twice {
				acc(VPADDD, Y12, r)
				break
			}
		}
	}
}

// terms splits a sum into names with signs.
func terms(sum string) []string {
	return strings.FieldsFunc(strings.ReplaceAll(sum, "-", "+-"), func(c rune) bool { return c == '+' || c == '_' })
}

// check follows the ranges of limbs through the rounds, from those of the state on, and stops at factors that are too
// large. Names that it has not met are elements.
func (f pairs) check(list []pairRound, state map[string]limbRange) {
	total := func(s limbRange, sum string) limbRange {
		for _, term := range terms(sum) {
			name, minus := strings.CutPrefix(term, "-")
			t, known := state[name]
			if isLane(name) {
				t = f.fresh
			} else if !known {
				t = anyElement
			}
			if minus {
				t = limbRange{-t.hi, -t.lo}
			}
			s = limbRange{s.lo + t.lo, s.hi + t.hi}
		}
		return s
	}
	for grown := true; grown; {
		grown = false
		for _, r := range list {
			out, made := strings.Fields(r.out), [lanes]limbRange{}
			for l := range out {
				a, b := strings.Fields(r.a)[l], strings.Fields(r.b)[l]
				if x, y := total(limbRange{}, a), total(limbRange{}, b); !f.fits(x, y) {
					fail("(%s)·(%s) is too large, with limbs in %v and %v halves", a, b, x, y)
				}
				made[l] = total(f.fresh, strings.Fields(r.add + " _ _ _ _")[l])
			}
			for l, name := range out {
				old := state[name]
				state[name] = limbRange{min(old.lo, made[l].lo), max(old.hi, made[l].hi)}
				grown = grown || state[name] != old
			}
		}
	}
}

// A column is an element outside the state. It is read with the element behind it if lane is 0, and with the one before
// it if lane is 1.
type column struct {
	at   Mem
	lane int
}

// rounds runs the list CX times on the elements from DI on: round i leaves its results at 4i, and the first factor
// stands behind the last. others has the names that lie elsewhere, whose registers step down by an element a turn.
func (f pairs) rounds(list []pairRound, others map[string]column, moving ...Register) {
	at, to, first := RAX, R9, lanes*len(list) // at counts bytes, from plane to plane
	element := func(i int) Mem { return Mem{Base: RDI, Index: at, Scale: 1, Disp: 8 * i} }
	find := func(now int) func(string) (Mem, int) {
		return func(name string) (Mem, int) {
			if m, ok := others[name]; ok {
				return m.at.Idx(at, 1), lanes + m.lane
			}
			if isLane(name) {
				return element(lanes*now + int(name[0]-'0')), int(name[0] - '0')
			}
			for i, r := range list {
				for lane, out := range strings.Fields(r.out) {
					if out == name {
						return element(lanes*i + lane), lane
					}
				}
			}
			panic(f.name + ": no round makes " + name)
		}
	}
	// planes writes a loop over the planes. to runs through the scratch, three vectors a plane; only the make loops use it.
	planes := func(name string, body func()) {
		XORL(at.As32(), at.As32())
		MOVQ(scratch, to)

		Label(name)
		body()
		ADDQ(U8(96), to)
		ADDQ(U32(plane(RAX, 1).Disp), at)
		CMPQ(at, U32(plane(RAX, 1).Disp*f.planes))
		JNE(LabelRef(name))
	}
	setFlags()
	LEAQ(word(RDI, first), RSI)

	Label("turn")
	for i, r := range list {
		name := strings.Fields(r.out)[0]
		products, sums := r.formulas()
		Commentf("d[%d] to d[%d]: %s", lanes*i, lanes*i+lanes-1, products)
		planes("make_"+name, func() {
			a, b := sources(r.a, "", nil, find(i)), sources(r.b, r.a, Y0, find(i))
			ld := newLoader(a, b)
			ld.begin(Y0, a)
			ld.add(Y0, a)
			VMOVDQU(Y0, element(first))
			ld.begin(Y1, b)
			ld.add(Y1, b)
			f.spread(Y1, Mem{Base: to})
		})
		call("product" + f.name)
		for j, y := range Y[:f.planes] {
			VMOVDQU(y, plane(RDI, j).Offset(32*i))
		}
		if r.add != "" {
			Comment(sums)
			planes("add_"+name, func() {
				VMOVDQU(element(lanes*i), Y0)
				list := sources(r.add, "", nil, find(i))
				own := slices.IndexFunc(list, func(s source) bool { return s.whole && s.at == element(lanes*i) })
				if own >= 0 { // lanes that are doubled
					t := list[own].times
					if slices.Min(t[:]) < 0 || slices.Max(t[:]) > 1 {
						fail("%s: a lane can be added to itself once", r.add)
					}
					list[own].remark("Y0 +=", t)
					VPSLLVD(fourWords("lanes to double", both(t[0], t[0]), both(t[1], t[1]), both(t[2], t[2]), both(t[3], t[3])), Y0, Y0)
					list = slices.Delete(list, own, own+1)
				}
				newLoader(list).add(Y0, list)
				VMOVDQU(Y0, element(lanes*i))
			})
		}
	}
	for _, r := range moving {
		SUBQ(U8(8), r)
	}
	DECQ(RCX)
	JNE(LabelRef("turn"))
	VZEROUPPER()
	RET()
}

const roundsDoc = "\nEach round loops over the planes, with AX as the offset. It sums the first factors in Y0 and stores them at SI, and\n" +
	"sums the second ones in Y1 and spreads them at R9. Single elements are loaded in pairs, 16 bytes (secrets.go,\n" +
	"prefetchers). VPSIGND by 1, −1 or 0 keeps, negates or zeroes a lane. Brackets list one entry for each lane."

func (f pairs) double() {
	open2("double"+f.name, "n doublings of (s, eta, t, H) in d[4] to d[7]."+roundsDoc, map[string]Register{"d": RDI})
	fetch2(Param("n"), RCX)
	f.check(doubling, map[string]limbRange{"s": f.fresh, "eta": f.fresh, "t": f.fresh, "H": f.fresh})
	f.rounds(doubling, nil)
}

// step runs along the columns from the last down: x and n are the column's, v and m those of its neighbours.
func (f pairs) step() {
	xs, ns := R10, R11
	open2("step"+f.name, "Steps R ← 2R + (x[i], y[i]) on (z, e, X, w, b) in d[15] to d[19], for i from CX − 1 down. R10 and R11 step down\n"+
		"through x and y. In the rounds x and v are x[i] and x[i − 1], n and m are y[i] and y[i + 1]."+roundsDoc, map[string]Register{"d": RDI, "x": xs, "y": ns})
	fetch2(Param("n"), RCX)
	LEAQ(index(xs, RCX), xs)
	LEAQ(index(ns, RCX), ns)
	f.check(stepping, map[string]limbRange{"z": anyElement, "e": anyElement, "X": anyElement, "w": anyElement, "b": f.fresh})
	f.rounds(stepping, map[string]column{"x": {word(xs, -1), 1}, "v": {word(xs, -2), 0}, "n": {word(ns, -1), 0}, "m": {word(ns, 0), 1}}, xs, ns)
}

func avx2() {
	scratchPlane, scratchWords = number("scratchPlane"), number("scratchWords")
	for _, f := range []pairs{pairs384, pairs521} {
		f.mul()
		f.sum()
		f.move()
		f.scan()
		f.double()
		f.step()
	}
	updateUnit30()
	divideUnit30()
	writeVectors()
}
