package main

import (
	"fmt"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The fields "avx2" have signed limbs of 32 bits at most, four elements side by side as in the fields "ifma". Plane j has
// limb j in the low and limb j + planes in the high half of a word. The units that write elements leave plane j in
// register Yj and call put. Columns of products are signed too, but AVX2 shifts 64 bits down only without a sign. So
// sums get a positive start before they are shifted, and the starts add up to a multiple of p. follow.go checks the ranges.
type avx2Field struct {
	name, form   string
	planes       int
	tight        bool     // mul takes no sums, so the loops carry them (P-521)
	last         int64    // the last limb has so many times the ranges of the others
	fresh, loose interval // of a limb: as a product or a sum leaves it, and of any element
	set, get     func(avx2Field, *file)
	product      func(*file) // of four elements at SI and DX
	again        func(*file) // between the turns of mul, or nil if product overwrites what it made of b
	square       func(*file) // the columns of squares at SI, up to the label carries of product; or nil
	carry        func(*file) // once through the planes of a sum
}

func init() {
	for _, v := range []avx2Field{avx2384, avx2521} {
		units := map[string]string{"MUL": "mul+32", "MULBY": "mul+0", "SQR": "sqr+32", "ADD": "add", "SUB": "sub", "MOV": "move+32",
			"FILL": "move+0", "SET": "set", "GET": "get", "SCAN": "scan", "TWICE": "twice", "STEP": "step"}
		if v.square != nil {
			units["SQR"] = "sqr+1"
		}
		for code := range units {
			units[code] = v.name + units[code]
		}
		plain := "plain" + v.name[4:] + "routine"
		units["BASE"], units["TIMES"] = plain+"+0", plain+"+1"
		x86Fields = append(x86Fields, x86Field{v.name, false, false, units, v.write})
	}
}

func (v avx2Field) write(f *file) {
	in := " See gen/" + v.name + ".go."
	f.begin(v.name+"set", "SET: the number at SI as the limbs of the element at DI."+in, v.form,
		fmt.Sprintf("Plane j of an element lies %d·j bytes behind it, with limb j in the low half and limb j + %d in the high half.", 8*stride, v.planes))
	v.set(v, f)
	f.begin(v.name+"get", "GET: the element at SI as a number below p at DI."+in)
	v.get(v, f)
	if v.square != nil {
		f.begin(v.name+"sqr", "SQR: makes the columns of four squares, and goes on in mul, which comes back since BX is 1.")
		v.follow(v.loose, v.loose, 1, func(f *file) { v.square(f); columns521v(f) })
		v.square(f)
		f.JMP(unitAt(v.name + "mul_carries"))
	} else {
		f.begin(v.name+"sqr", "SQR: falls through to mul with b = a; squares have no code of their own.")
		f.MOVQ(RSI, RDX)
	}
	f.begin(v.name+"mul", "MUL if BX is 32, MULBY if it is 0: CX products of the elements a at SI and b at DX to DI."+in,
		fmt.Sprintf("Takes loose limbs, in [%#x, %#x], and leaves fresh ones, in [%#x, %#x].%s", v.loose.lo, v.loose.hi,
			v.fresh.lo, v.fresh.hi, map[int64]string{2: " The last limb has twice these."}[v.last]),
		map[bool]string{false: "TWICE and STEP pass uncarried sums, of up to five terms at SI and four at DX; check in gen/avx2.go follows each pair.",
			true: "TWICE and STEP carry their sums, write b to the scratch and enter at the label vector."}[v.tight],
		"Uses the scratch, whose vectors are named beside the instructions. Keeps BX, BP and R8 to R12.")
	v.check(v.loose, v.loose)
	v.fours(f, imm8(32), RBX, v.product, v.again)
	f.begin(v.name+"put", "Stores the planes from Y0 on to the first CX elements at DI, four at most. Reads the others of the four and writes them back.",
		"Changes the flags, Y11, Y12 and the lanes of the planes from CX on.")
	v.put(f)
	f.begin(v.name+"add", "ADD: CX sums of the elements at SI and DX to DI, carried once: loose limbs to fresh ones."+in)
	v.sum(f, (*file).VPADDD)
	f.begin(v.name+"sub", "SUB: CX differences of the elements at SI and DX to DI, carried as in add.")
	v.sum(f, (*file).VPSUBD)
	f.begin(v.name+"move", "MOV if BX is 32, FILL if it is 0: CX elements from SI to DI.")
	v.fours(f, RBX, RBX, func(f *file) { factors(f, RSI, v.planes, 0) }, nil)
	f.begin(v.name+"scan", "SCAN: for the CX digits at DX, the x of their entries to DI, and to SI the second coordinates n,",
		"negated for odd digits. It reads all R10 entries of the table at R9, which table in c/avx2.c lays out.")
	v.scan(f)
	f.begin(v.name+"twice", "TWICE: CX doublings, as fastp_plane_double in c/formulas.c. The state is s, eta, t and H, fresh.",
		elementsBehind(twiceRounds))
	v.twice(f)
	f.begin(v.name+"step", "STEP: CX turns of fastp_step in c/formulas.c, named as in gen/rounds.go.",
		"The state is z, e, a, w and b, fresh; a is X before the first turn and after the last.", elementsBehind(stepRounds),
		"The columns x at SI and n at DX are taken from the last down; v is x[i − 1] and m is n[i + 1].")
	v.step(f)
}

// elementsBehind says what a loop of rounds keeps behind DI.
func elementsBehind(list []round) string {
	text := "The elements behind DI, which R9 keeps, in fours: "
	for _, r := range list {
		text += r.out + " | "
	}
	return text + "factors for DX | for SI."
}

// check stops the generator unless mul takes limbs in these ranges at SI and DX.
func (v avx2Field) check(a, b interval) {
	require(v.loose.holds(v.fresh) && v.loose.lo == -v.loose.hi, "fresh or negated limbs are not loose")
	v.follow(a, b, 32, v.product)
	v.follow(a, b, 0, v.product)
	if v.again != nil { // the next turn of MULBY finds the scratch as it was left
		v.follow(a, b, 0, func(f *file) {
			v.product(f)
			f.CALL(unitAt(v.name + "put"))
			v.again(f)
			v.product(f)
		})
	}
}

// limb is the range of limb k, if the others have r.
func (v avx2Field) limb(k int, r interval) extent {
	if k == 2*v.planes-1 {
		return between(v.last*r.lo, v.last*r.hi)
	}
	return between(r.lo, r.hi)
}

// biased is the range of limb k with what GET adds to it, which has to fit 32 bits without a sign.
func (v avx2Field) biased(k int, bias uint64) extent {
	return v.limb(k, v.loose).plus(between(int64(bias), int64(bias))).within(between(0, 1<<32-1))
}

// An interval holds the integers from lo to hi.
type interval struct{ lo, hi int64 }

func (x interval) plus(y interval) interval  { return interval{x.lo + y.lo, x.hi + y.hi} }
func (x interval) minus(y interval) interval { return interval{x.lo - y.hi, x.hi - y.lo} }
func (x interval) holds(y interval) bool     { return x.lo <= y.lo && y.hi <= x.hi }

// require stops the generator if a bound does not hold.
func require(ok bool, what string) {
	if !ok {
		panic("out of range: " + what)
	}
}

// Orders for VPSHUFD: swap the halves of each word; copy the low halves up; copy the high halves down.
const swapHalves, lowUp, highDown = 0xb1, 0xa0, 0xf5

// named lists registers for a note.
func named(list []Op) string {
	var names []string
	for _, r := range list {
		names = append(names, r.Asm())
	}
	return listed(names)
}

// limbAt is the address of limb k of the element at base.
func (v avx2Field) limbAt(base Register, k int) Mem {
	return plane(base, k%v.planes).Offset(4 * (k / v.planes))
}

// remark puts a text beside the instruction just written.
func (f *file) remark(format string, args ...any) {
	list := f.take()
	for _, i := range list[:len(list)-1] {
		f.put(i, "")
	}
	f.put(list[len(list)-1], fmt.Sprintf(format, args...))
}

// A spot is a vector in memory, with the name of what it holds at the time.
type spot struct {
	Mem
	name string
}

func scratchSpot(i int, format string, args ...any) spot {
	return spot{vec32(i), fmt.Sprintf(format, args...)}
}

func (c spot) load(f *file, r Op) {
	f.VMOVDQU(c.Mem, r)
	f.remark("%s", c.name)
}

func (c spot) store(f *file, r Op) {
	f.VMOVDQU(r, c.Mem)
	f.remark("to %s", c.name)
}

// add leaves the sum of the spot and x in register to.
func (c spot) add(f *file, x, to Op) {
	f.VPADDQ(c.Mem, x, to)
	f.remark("%s", c.name)
}

// keepLow clears all but the low bits of each word of a register, by shifts, which need no constant.
func keepLow(f *file, bits int, r Op) {
	f.VPSLLQ(imm8(64-bits), r, r)
	f.VPSRLQ(imm8(64-bits), r, r)
}

// put leaves the other elements of the four as they are.
func (v avx2Field) put(f *file) {
	count, numbers, keep := X12, X11, Y12
	f.CMPQ(RCX, imm8(4))
	f.JAE(f.to("all"))
	f.VMOVQ(RCX, count)
	f.VPBROADCASTW(count, count)
	f.VMOVQ(word(0x0004_0003_0002_0001), numbers)
	f.VPCMPGTW(count, numbers, count)
	f.note("all ones in the lanes from CX on")
	f.VPMOVSXWQ(count, keep)
	for j := range v.planes {
		f.VPBLENDVB(keep, plane(RDI, j), y(j), y(j))
	}
	f.label("all")
	for j := range v.planes {
		f.VMOVDQU(y(j), plane(RDI, j))
	}
	f.RET()
}

// fours runs body and put on four elements at a time. SI and DX move on by their steps; again runs between the turns.
func (v avx2Field) fours(f *file, stepA, stepB Op, body, again func(*file)) {
	f.label("four")
	body(f)
	f.CALL(unitAt(v.name + "put"))
	f.ADDQ(imm8(32), RDI)
	f.ADDQ(stepA, RSI)
	f.ADDQ(stepB, RDX)
	f.SUBQ(imm8(4), RCX)
	f.JLE(f.to("done"))
	if again != nil {
		again(f)
	}
	f.JMP(f.to("four"))
	f.label("done")
	f.RET()
}

// sum adds or subtracts, and carries once.
func (v avx2Field) sum(f *file, op func(*file, ...Op)) {
	text := func(f *file) {
		for j := range v.planes {
			f.VMOVDQU(plane(RSI, j), y(j))
			op(f, plane(RDX, j), y(j), y(j))
		}
		v.carry(f)
	}
	v.follow(v.loose, v.loose, 32, text)
	v.fours(f, imm8(32), imm8(32), text, nil)
}

// vec32 is the address of vector i of the scratch.
func vec32(i int) Mem {
	require(scratchAt+32*(i+1) <= fieldAt, "scratch")
	return byteAt(scratchAt+32*i, R14)
}

// packHalves moves the low halves of high up beside those of r.
func packHalves(f *file, high, r Op) {
	f.VPSHUFD(U8(lowUp), high, high)
	f.VPBLENDD(U8(0xaa), high, r, r)
}

// scan reads a table of R10 entries, a multiple of four (machine.h), in groups of four: a vector has limb j of each, then
// limb j + planes. A byte shuffle picks for four digits, and gives zero outside their groups (chapter 5).
// A first pass reads the x and a second the n, BX bytes into a group. A table has at most 64 entries, so 4i + 3 fits
// a byte, which falls by 16 a group and is below 16 once in sixteen groups. Digits step by eight bytes, so they are
// loaded 32 and 16 bytes wide (the rule for Granite Rapids in x86.go).
func (v avx2Field) scan(f *file) {
	half := 32 * v.planes // bytes of the x of a group
	require(half>>8 == 1 && v.planes <= 10, "the flag of the second pass, or the registers")
	digits, table, entries, toN, pass, from, left := RDX, R9, R10, R11, RBX, RSI, RAX
	bytes, t, order, sixteen, outside, negate, second := Y14, Y13, Y12, Y13, Y15, Y13, Y14
	f.MOVQ(RSI, toN)
	f.SUBQ(RDI, toN)
	f.label("four")
	f.XORL(pass.As32(), pass.As32())
	f.label("pass")
	f.note("the four bytes of entry i are 4i to 4i + 3, counted from the first group")
	f.VPERMQ(imm8(0), ptr(digits), bytes)
	f.remark("four digits 2i + sign, in each word")
	f.VPSRLW(imm8(1), bytes, bytes)
	f.VPSLLW(imm8(2), bytes, bytes)
	f.remark("4i")
	f.VPUNPCKLWD(bytes, bytes, bytes)
	f.VPSLLW(imm8(8), bytes, t)
	f.VPOR(t, bytes, bytes)
	f.remark("4i in the four bytes of a limb, for low and for high limbs")
	f.VPBROADCASTQ(word(0x0302010003020100), t)
	f.VPOR(t, bytes, bytes)
	f.LEAQ(ptr(table).Idx(pass, 1), from)
	f.MOVQ(entries, left)
	f.VPBROADCASTQ(word(0x1010101010101010), sixteen)
	f.VPBROADCASTQ(word(0x7070707070707070), outside)
	for j := range v.planes {
		f.VPXOR(xmm(j), xmm(j), xmm(j))
	}
	f.label("group")
	f.note("sets the top bit, which gives zero, for bytes from 16 on")
	f.VPADDUSB(outside, bytes, order)
	f.VPSUBB(sixteen, bytes, bytes)
	for j := range v.planes {
		limbs := y(10 + j%2)
		f.VMOVDQU(byteAt(32*j, from), limbs)
		f.VPSHUFB(order, limbs, limbs)
		f.VPOR(limbs, y(j), y(j))
	}
	f.ADDQ(imm32(2*half), from)
	f.SUBQ(imm8(4), left)
	f.JNE(f.to("group"))
	f.note("interleave low and high limbs; in the second pass negate where a digit is odd")
	f.VPMOVZXBD(word(0x0703060205010400), order)
	f.VMOVDQU(ptr(digits), negate.AsX())
	f.VPMOVZXWQ(negate.AsX(), negate)
	f.VMOVQ(pass, second.AsX())
	f.VPBROADCASTQ(second.AsX(), second)
	f.note("1 in the second pass")
	f.VPSRLQ(imm8(8), second, second)
	f.VPAND(second, negate, negate)
	f.VPSLLQ(imm8(63), negate, negate)
	f.VPSHUFD(U8(highDown), negate, negate)
	f.VPSRAD(imm8(31), negate, negate)
	for j := range v.planes {
		f.VPERMD(y(j), order, y(j))
		f.VPXOR(negate, y(j), y(j))
		f.VPSUBD(negate, y(j), y(j))
	}
	f.CALL(unitAt(v.name + "put"))
	f.ADDQ(toN, RDI)
	f.XORL(imm32(half), pass.As32())
	f.remark("zero after the second pass")
	f.JNE(f.to("pass"))
	f.SUBQ(toN, RDI)
	f.SUBQ(toN, RDI)
	f.ADDQ(imm8(32), RDI)
	f.ADDQ(imm8(8), digits)
	f.SUBQ(imm8(4), RCX)
	f.JGT(f.to("four"))
	f.RET()
}

// A term is one instruction's share of a factor: a load, to be added or subtracted in some lanes.
type term struct {
	from         spot
	whole, minus bool // whole: four words, else one for all lanes
	lanes        int  // two bits a lane, as VPBLENDD takes them
}

func (t term) load(f *file, r Op) {
	if t.whole {
		t.from.load(f, r)
	} else {
		f.VPBROADCASTQ(t.from.Mem, r)
		f.remark("%s", t.from.name)
	}
}

// blend takes the lanes of the term from x, and the others from under.
func (t term) blend(f *file, x, under, to Op) {
	f.VPBLENDD(imm8(t.lanes), x, under, to)
	var lanes []int
	for lane := range 4 {
		if has(t.lanes, 2*lane) {
			lanes = append(lanes, lane)
		}
	}
	f.remark("lanes %s", listed(lanes))
}

// A column is an input of a list of rounds: the element so many places behind a register.
type column struct {
	base Register
	at   int
}

// A roundFrame knows where the names of a list of rounds lie. BP runs over the planes, and counts up to zero.
type roundFrame struct {
	avx2Field
	place   map[string]int // results, as elements behind R9
	columns map[string]column
}

func (fr roundFrame) at(base Register, i int) Mem {
	return at(stride*fr.planes+i, base).Idx(RBP, 1)
}

// limbs is the range of the limbs of a sum.
func (fr roundFrame) limbs(sum string) (r interval) {
	for _, s := range summands(sum) {
		x := fr.fresh
		if _, found := fr.columns[s.name]; found {
			x = fr.loose
		} else if _, found := fr.place[s.name]; !found {
			panic("no name " + s.name)
		}
		if s.minus {
			r = r.minus(x)
		} else {
			r = r.plus(x)
		}
	}
	return r
}

// terms lists the summands number i of the sums in four lanes, but for the lanes in skip. Lanes that want the same load
// share it. A result is broadcast, unless only its own lane reads it: then it is loaded with its neighbours.
// For "H-s-t H-s-t H-s t" the summands number 0 are H for lanes 012 and t for lane 3, number 1 is -s for lanes 012, and
// number 2 is -t for lanes 01.
func (fr roundFrame) terms(sums []string, i, skip int) (list []term) {
	reads := map[string]int{}
	for _, sum := range sums {
		for _, s := range summands(sum) {
			reads[s.name]++
		}
	}
next:
	for lane, sum := range sums {
		if i >= len(summands(sum)) || has(skip, lane) {
			continue
		}
		s := summands(sum)[i]
		t := term{spot{fr.at(R9, fr.place[s.name]), s.name}, false, s.minus, 3 << (2 * lane)}
		if c, found := fr.columns[s.name]; found {
			t.from.Mem = fr.at(c.base, c.at)
		} else if fr.place[s.name]%4 == lane && reads[s.name] == 1 {
			t.from.Mem, t.whole = fr.at(R9, fr.place[s.name]-lane), true
		}
		for j, u := range list {
			if u.from.Mem == t.from.Mem && u.whole == t.whole && u.minus == t.minus {
				list[j].lanes |= t.lanes
				if t.whole {
					list[j].from.name += " " + s.name
				}
				continue next
			}
		}
		list = append(list, t)
	}
	return list
}

// factor puts one plane of four sums together in register r. The lanes in same are taken from Y0.
func (fr roundFrame) factor(f *file, r VecPhysical, sums []string, same int) {
	t, under := Y2, Y0
	require(same != allLanes, "a round of squares alone")
	for j, head := range fr.terms(sums, 0, same) {
		if j == 0 && same == 0 {
			head.load(f, r)
		} else {
			head.load(f, t)
			head.blend(f, t, under, r)
		}
		under = r
	}
	for i := 1; ; i++ {
		terms := fr.terms(sums, i, same)
		if terms == nil {
			return
		}
		for _, more := range terms { // the blend keeps the new sum in the lanes that take part
			more.load(f, t)
			if more.minus {
				f.VPSUBD(t, r, t)
			} else {
				f.VPADDD(t, r, t)
			}
			more.blend(f, t, r, r)
		}
	}
}

// rounds writes a loop of R10 turns over the list, with the results of round i at the elements 4i to 4i + 3 behind R9,
// and the two factors behind the last. The registers in back go down a word in each turn. The limbs are signed, so
// factors need no bias, and blends stand for masks. A lane that is not used squares what the first load of the round
// brought, and nothing reads the result.
func (v avx2Field) rounds(f *file, list []round, room int, columns map[string]column, back ...Register) {
	fr := roundFrame{v, places(list), columns}
	pointers := []Register{RDX, RSI} // to the round's a and b: b has the longest sum, which mul takes only at SI
	place := func(k int) int {
		require(4*(len(list)+k+1) <= room, "elements behind d")
		return 4 * (len(list) + k)
	}
	f.label("loop")
	var kept [2][]string // tight: the sums a of the last two rounds, carried
	for i, r := range list {
		a, b := strings.Fields(r.a), strings.Fields(r.b)
		to, first, entry := [2]int{place(0), place(1)}, [2]Mem{}, "mul"
		if v.tight { // a goes to SI and stays for two rounds; b goes to the scratch, where mul would copy it
			to[0], pointers, entry = place(i%2), []Register{RSI}, "mul_vector"
			sums := slices.Clone(a)
			for lane := range 8 {
				sum := &[][]string{a, b}[lane/4][lane%4]
				for k, list := range kept {
					if at := slices.Index(list, *sum); at >= 0 && len(summands(*sum)) > 1 {
						*sum = "(" + strings.NewReplacer("+", "＋", "-", "−").Replace(*sum) + ")"
						fr.place[*sum] = place(k) + at
					}
				}
			}
			kept[i%2] = sums
		}
		var carried [2]bool
		for lane := range a {
			x, y := fr.limbs(a[lane]), fr.limbs(b[lane])
			if v.tight { // a carry is below 8, and a limb gets at most four times that
				require(-1<<31 <= min(x.lo, y.lo) && max(x.hi, y.hi)+centre29 < 1<<31 && centre29+32 <= v.loose.hi, "a carried factor")
				carried[0] = carried[0] || len(summands(a[lane])) > 1
				carried[1] = carried[1] || len(summands(b[lane])) > 1 && a[lane] != b[lane]
				x, y = v.loose, v.loose
			}
			v.check(y, x)
		}
		same := sameLanes(a, b)
		f.note("(%s) = (%s) times (%s)", r.out, r.a, r.b)
		if v.tight {
			first = [2]Mem{at(to[0], R9), planeOfB(0).Mem}
			constants521v(f)
			f.LEAQ(first[1], RAX)
		}
		for k := range carried {
			if carried[k] {
				f.VPXOR(xmm(3+k), xmm(3+k), xmm(3+k))
			}
		}
		f.MOVQ(imm32(-8*stride*v.planes), RBP)
		f.remark("plane by plane, up to zero")
		f.label(fmt.Sprint("limb", i))
		for k, sums := range [][]string{a, b} {
			fr.factor(f, y(k), sums, k*same)
			if carried[k] {
				cut521v(f, y(k), y(3+k), Y2)
				f.VMOVDQU(Y2, y(3+k))
			}
		}
		for k, r := range pointers {
			spot{fr.at(R9, to[k]), "the factors for " + r.Asm()}.store(f, y(k))
		}
		if v.tight {
			spot{ptr(RAX), "the planes of b in the scratch"}.store(f, Y1)
			f.ADDQ(imm8(32), RAX)
		}
		f.ADDQ(imm32(8*stride), RBP)
		f.JNE(f.to(fmt.Sprint("limb", i)))
		fix := func(k int, carries Op) { // those of the last plane go to the first
			f.VPADDD(first[k], carries, Y0)
			f.VMOVDQU(Y0, first[k])
		}
		if carried[1] {
			round521v(f, Y4)
			fix(1, Y4)
		}
		if carried[0] {
			round521v(f, Y3)
			fix(0, Y3)
		}
		if carried[0] && same != 0 {
			f.note("b has the carries of a where it is a copy")
			f.VPXOR(X2, X2, X2)
			term{lanes: same&1*3 | same&2*6 | same&4*12 | same&8*24}.blend(f, Y3, Y2, Y2)
			fix(1, Y2)
		}
		for k, r := range pointers {
			f.LEAQ(at(to[k], R9), r)
		}
		f.LEAQ(at(4*i, R9), RDI)
		f.MOVL(I32(4), ECX)
		f.MOVL(I32(32), EBX)
		f.CALL(unitAt(v.name + entry))
	}
	for _, r := range back {
		f.SUBQ(imm8(8), r)
	}
	f.DECQ(R10)
	f.JNE(f.to("loop"))
}

func (v avx2Field) twice(f *file) {
	f.MOVQ(RDI, R9)
	f.MOVQ(RCX, R10)
	v.rounds(f, twiceRounds, twiceRoom, nil)
	f.RET()
}

// step begins with a = X and D = 0, and ends with X = a + D.
func (v avx2Field) step(f *file) {
	place := places(stepRounds)
	f.MOVQ(RDI, R9)
	f.MOVQ(RCX, R10)
	f.note("the last column")
	f.LEAQ(at(-1, RSI).Idx(RCX, 8), R11)
	f.LEAQ(at(-1, RDX).Idx(RCX, 8), R12)
	f.note("D = 0")
	f.VPXOR(X0, X0, X0)
	for j := range v.planes {
		f.VMOVQ(X0, at(stride*j+placeOf(place, "D"), R9))
	}
	v.rounds(f, stepRounds, stepRoom, map[string]column{"x": {R11, 0}, "v": {R11, -1}, "n": {R12, 0}, "m": {R12, 1}}, R11, R12)
	f.note("a + D to a")
	f.LEAQ(at(placeOf(place, "a"), R9), RDI)
	f.LEAQ(at(placeOf(place, "D"), R9), RDX)
	f.MOVQ(RDI, RSI)
	f.MOVL(I32(1), ECX)
	f.JMP(unitAt(v.name + "add"))
}
