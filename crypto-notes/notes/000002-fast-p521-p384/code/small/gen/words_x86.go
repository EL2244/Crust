package main

import (
	"math"
	"math/bits"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// The units on numbers of nine words, which all x86-64 machines share. They are not hot, but they hold keys and nonces,
// so they keep the rules of x86.go too.

// scratch is the address of word i of the scratch.
func scratch(i int) Mem {
	require(0 <= i && scratchAt+8*i < fieldAt, "scratch")
	return byteAt(scratchAt+8*i, R14)
}

// viaR8 is the same through R8, which a unit is called with.
func viaR8(i int) Mem {
	scratch(i)
	return at(i, R8)
}

// differenceAt is where reduce keeps nine words.
const differenceAt = 32

func check(f *file) {
	f.begin("check", "CHECK: clears the word ok of the frame unless 0 < [SI] < [DX]. As fastp_check in c/machine.c.")
	a, b, t, zero := RSI, RDX, RAX, RBX
	clear32(f, zero)
	for i := range 9 {
		f.MOVQ(at(i, a), t)
		f.SBBQ(at(i, b), t)
	}
	f.note("all ones if [a] < [b]")
	f.SBBQ(t, t)
	f.VMOVQ(at(8, a), X0)
	for i := 0; i < 8; i += 2 {
		f.VPOR(at(i, a), X0, X0)
	}
	f.VPTEST(X0, X0)
	f.note("none if [a] = 0")
	f.CMOVQEQ(zero, t)
	f.VMOVQ(t, X0)
	f.VMOVQ(called(ok), X1)
	f.VPAND(X0, X1, X1)
	f.VMOVQ(X1, called(ok))
	f.RET()
}

func storeBytes(f *file) {
	f.begin("store", "STORE: CX bytes of [SI], under the mask ok, to the output. As fastp_store in c/machine.c.")
	fetch(f, called(ok), RBX)
	fetch(f, called(output), RAX)
	operand(f, 16, RDI)
	f.ADDQ(RAX, RDI)
	f.JMP(unitAt("load_copy"))
}

func loadBytes(f *file) {
	f.begin("load", "LOAD: [DI] = CX bytes of an input, from byte b on. As fastp_set_bytes in c/modulus.c.",
		"From copy on it writes the CX bytes at SI to DI in reverse order, under the mask in BX.")
	d, a, n, mask := RDI, RSI, RCX, EBX
	operand(f, 32, RAX)
	fetch(f, called(inputs), a)
	fetch(f, called(inputs+8), RDX)
	f.TESTL(EAX, EAX)
	f.note("input 1")
	f.CMOVQNE(RDX, a)
	operand(f, 48, RAX)
	f.ADDQ(RAX, a)
	f.VPXOR(X0, X0, X0)
	for i := 0; i < 8; i += 2 {
		f.VMOVDQU(X0, at(i, d))
	}
	f.VMOVQ(X0, at(8, d))
	f.MOVL(I32(-1), mask)
	f.label("copy")
	f.VMOVD(mask, X1)
	f.VPBROADCASTD(X1, X1)
	f.JMP(f.to("more"))
	f.label("sixteen")
	f.VMOVDQU(ptr(a).Idx(n, 1), X0)
	f.VPSHUFB(word(0x08090a0b0c0d0e0f, 0x0001020304050607), X0, X0) // reverses the bytes
	f.VPAND(X1, X0, X0)
	f.VMOVDQU(X0, ptr(d))
	f.ADDQ(imm8(16), d)
	f.label("more")
	f.SUBQ(imm8(16), n)
	f.JCC(f.to("sixteen"))
	f.ADDQ(imm8(16), n)
	f.JEQ(f.to("done"))
	f.label("byte")
	f.MOVBLZX(byteAt(-1, a).Idx(n, 1), EAX)
	f.ANDL(mask, EAX)
	f.MOVB(AL, ptr(d))
	f.INCQ(d)
	f.DECQ(n)
	f.JNE(f.to("byte"))
	f.label("done")
	f.RET()
}

func wadd(f *file) {
	f.begin("wadd", "WADD: [DI] = [SI] + [DX]. As fastp_add in c/modulus.c.")
	// With loads of eight bytes here the prefetcher of Granite Rapids (x86.go) fired in tests that trained it.
	// Such tests still see words followed elsewhere (chapter 13). This follows a measurement, not a rule: check and reduce,
	// unrolled too, keep their loads.
	f.note("loads of sixteen bytes (gen/words_x86.go); word 8 comes with word 7")
	clear32(f, RAX)
	for i := range 9 {
		if i%2 == 0 {
			f.VMOVDQU(at(min(i, 7), RSI), X0)
			f.VMOVDQU(at(min(i, 7), RDX), X1)
		}
		if i%2 == 0 && i < 8 {
			f.VMOVQ(X0, RAX)
			f.VMOVQ(X1, RCX)
		} else {
			f.VPEXTRQ(imm8(1), X0, RAX)
			f.VPEXTRQ(imm8(1), X1, RCX)
		}
		f.ADCQ(RCX, RAX)
		f.MOVQ(RAX, at(i, RDI))
	}
	f.RET()
}

func reduce(f *file) {
	f.begin("reduce", "REDUCE: [DI] = [SI] mod [DX], for [SI] < 2[DX], with words 32 to 40 of the scratch at R8.",
		"As fastp_reduce in c/modulus.c: it takes [DX] off once if it can. Changes AX, CX and the flags.")
	d, a, b, t, u := RDI, RSI, RDX, RAX, RCX
	clear32(f, t)
	for i := range 9 {
		f.MOVQ(at(i, a), t)
		f.SBBQ(at(i, b), t)
		f.MOVQ(t, viaR8(differenceAt+i))
	}
	for i := range 9 {
		f.MOVQ(viaR8(differenceAt+i), t)
		f.MOVQ(at(i, a), u)
		f.note("[a] if the difference is negative")
		f.CMOVQCS(u, t)
		f.MOVQ(t, at(i, d))
	}
	f.RET()
}

// moveSlot copies the ten words of a slot to word to of the scratch at base.
func moveSlot(f *file, from Register, to int, base Register) {
	require(slot%16 == 0, "the size of a slot")
	scratch(to + slot/8 - 1)
	for i := 0; i < slot/8; i += 2 {
		f.VMOVDQU(at(i, from), X0)
		f.VMOVDQU(X0, at(to+i, base))
	}
}

func wmul(f *file) {
	f.begin("wmul", "WMUL: [DI] = [DI]·[SI]/2^(64·CX) mod [DX]. As fastp_mul in c/modulus.c.",
		"For [DI] < m = [DX] < 2^575, CX from 1 to 9 and [SI] < 2^(64·CX). Each of CX rows takes a word x of [SI] and all nine of [DI] and m. With a",
		"sum below 2m before a row, sum + x·[DI] + q·m is below 2^65·m, which ten words hold, and the sum after it below 2m again.",
		"The sum is in BX BP SI DI R8 to R13. That leaves no pointer but R14, so the operands move to the scratch: [DI] from word 0,",
		"m from 10, and the first CX words of [SI] up to word 29. DI, DX and R15 wait in X1 to X3.")
	// The ten words of [SI] lie from word rows − CX on, and reduce writes over some of them after the rows.
	const factor, rows, mostRows = 0, 30, 9
	modulus := factor + slot/8
	inverse := modulus + 9
	require(modulus+slot/8 <= rows-mostRows, "the scratch of wmul")
	sum := []GPPhysical{RBX, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13}
	addRow := func(from int) { // sum += DX times nine words of the scratch
		clear32(f, RAX)
		for j := range 9 {
			f.MULXQ(scratch(from+j), RAX, RCX)
			f.ADCXQ(RAX, sum[j])
			f.ADOXQ(RCX, sum[j+1])
		}
		f.ADCQ(imm8(0), sum[9])
	}
	d, a, b, n, count := RDI, RSI, RDX, RCX, R15
	keptD, keptB, keptPC := X1, X2, X3
	f.VMOVQ(d, keptD)
	f.VMOVQ(b, keptB)
	f.VMOVQ(pc, keptPC)
	f.note("R15 counts from −n to −1")
	f.NEGQ(n)
	f.MOVQ(n, count)
	f.LEAQ(ptr(R8).Idx(n, 8), RAX)
	moveSlot(f, d, factor, R8)
	moveSlot(f, b, modulus, R8)
	moveSlot(f, a, rows, RAX)
	clear32(f, sum...)
	f.label("row")
	step(f, scratch(rows).Idx(count, 8), RDX)
	addRow(factor)
	f.note("q, by −1/m in word 9 of m")
	f.MOVQ(sum[0], RDX)
	f.IMULQ(scratch(inverse), RDX)
	addRow(modulus)
	f.note("the lowest word is zero: shift down")
	for j := range 9 {
		f.MOVQ(sum[j+1], sum[j])
	}
	clear32(f, sum[9])
	f.INCQ(count)
	f.JNE(f.to("row"))
	for j := range 9 {
		f.MOVQ(sum[j], scratch(j))
	}
	f.VMOVQ(keptD, d)
	f.VMOVQ(keptB, b)
	f.VMOVQ(keptPC, pc)
	f.LEAQ(scratch(0), a)
	f.MOVQ(a, R8)
	f.JMP(unitAt("reduce"))
}

const mask60, mask30 = 1<<60 - 1, 1<<30 - 1

// The lanes of a vector of INVERT, and where the scratch has limb i of 30 bits in them, and limb i of the modulus.
// Limb −1 takes the lowest limb of an update, which the division by 2^30 drops.
const laneF, laneG, laneD, laneE = 0, 1, 2, 3

const limbs30, modulusAt30 = 18, 96

func limb(i, lane int) Mem { return scratch(4*(i+1) + lane) }
func limbOfM(i int) Mem    { return scratch(modulusAt30 + i) }

// The numbers of invert. A group takes steps divsteps on words, which are then applied to the limbs, and newton
// iterations for 1/f. marker is a bit of gg, see group. There are ((scale + 1)·passes + round)/4 groups. The last update
// takes j ≥ least, and all raise their sums.
type shape30 struct {
	steps, marker, newton, scale, round int
	least, raise                        uint64
}

var invert30 = shape30{steps: 27, marker: 62, newton: 3, scale: 8, round: 7, least: 1 << 29, raise: 1 << 62}

func (s shape30) groups(passes int) int { return ((s.scale+1)*passes + s.round) >> 2 }

// fill brings a matrix to the 2^30 by which an update divides. v comes out at bit vAt of ff, and r one higher in gg.
func (s shape30) fill() int { return 30 - s.steps }
func (s shape30) vAt() int  { return s.marker - 1 - s.steps }

// mostD bounds |d| and |e| in units of m: e starts below 2m, the first group changes nothing, and each other adds less
// than m, since a row of a matrix has |u| + |v| ≤ 2^30, and j < 2^30.
func (s shape30) mostD() uint64 { return uint64(s.groups(passes(521))) + 1 }

// check stops the generator if the numbers do not fit together.
func (s shape30) check() {
	for _, size := range []int{384, 521} {
		require(s.steps*(s.groups(passes(size))-1) >= 60*passes(size), "too few groups")
	}
	require(2*s.steps == 3*limbs30 && 30*limbs30 == 9*60, "three steps for two limbs")
	require(s.marker <= 62 && 6+s.steps < s.vAt(), "the marker") // gg keeps its sign; |64f₁| < 2^(vAt − 1) is rounded off
	require(5<<s.newton >= 32, "1/f")
	for size, limbs := range map[int]int{384: 14, 521: limbs30} {
		require(size+bits.Len64(s.mostD())-30*(limbs-1) <= 31, "the top limb")
	}
	// The last update makes (±2^23·d + j·m)/2^30, which has to lie in [0, 2m).
	require(s.mostD()<<23 <= s.least && s.mostD()<<23+s.least+1<<30 <= 2<<30, "the last update")
	// A limb is below 2^31 in size (e, at the start), and a carry below 2^34, as it comes from 64 bits.
	const products, carry = 1 << 30 << 31, 1 << 34
	most := products + carry + (s.least+1<<30)<<30
	require(s.raise&mask30 == 0 && s.raise >= products+carry && s.raise <= math.MaxUint64-most, "the raise")
	require(4*(limbs30+3) <= modulusAt30, "the limbs reach those of m") // the end reads two limbs more
	limbOfM(limbs30 + 2)                                                // group reads four words at a time
}

// The registers that invert and group share: the matrix, the counter of the steps, the low words of f and g, and vectors.
var (
	u30, v30, q30, r30                                  = RAX, RBX, RCX, RDX
	end30                                               = R13 // eight times the limbs in use
	counter30, f0, g0                                   = R12, R8L, R9L
	any30, raise30, least30, inverse30, carryIn, ones30 = X10, X11, X12, X13, X14, X15
)

func invert(f *file) {
	f.begin("invert", "INVERT: what fastp_inverse in c/modulus.c computes, with f and d not negated, in groups of 27 steps.",
		"f, g, d, e lie side by side in limbs of 30 bits. They are updated while the steps of the next group run (chapter 7),",
		"so the first update is the identity and the last two groups of steps are idle.",
		"e starts doubled, in limbs of up to 31 bits, and the end divides by 128, since |d| grows up to 47m.",
		"It reads d and the passes from R11, and has room for 18 limbs. Limb i of f, g, d, e is at word 4(i + 1) of",
		"the scratch, limb i of m at word 96 + i. The result passes through the slot WORK. X1 has &d and &b, X2 the bit for a",
		"public input, X3 the caller's R15, and R15 the groups to come.")
	s := invert30
	s.check()
	a, b, passes, groups := RSI, RDX, R13, R15
	kept, public, keptPC := X1, X2, X3
	operand(f, 16, passes)
	f.note("d in the low 11 bits, the passes above")
	f.MOVL(passes.As32(), EAX)
	f.ANDL(I32(2047), EAX)
	f.LEAQ(ptr(R14).Idx(RAX, 8), RAX)
	f.VMOVQ(RAX, kept)
	f.VPINSRQ(imm8(1), b, kept, kept)
	f.SHRL(imm8(11), passes.As32())
	f.VMOVQ(pc, keptPC)
	f.note("(9·passes + 7)/4 groups, and one more for the end: all but the last two make at least 60 steps for each pass")
	f.LEAQ(byteAt(s.round, passes).Idx(passes, uint8(s.scale)), groups)
	f.SHRL(imm8(2), groups.As32())
	f.note("two limbs for each of the n of c/modulus.c")
	f.MOVL(ECX, end30.As32())
	f.ANDL(imm8(15), end30.As32())
	f.SHLL(imm8(4), end30.As32())
	f.SHRL(imm8(4), ECX)
	f.VMOVQ(RCX, public)

	nibble, place, fLimb, gLimb, zero, eLimb, m := RCX, R8, RAX, RBX, RDI, RBP, R9
	clear32(f, nibble, place)
	f.note("nine turns of 60 bits of f = m, g = [a], d = 0, e = 2·start and m; CX counts nibbles of [a], R8 bytes of the limbs of [b]")
	f.label("split")
	f.MOVL(nibble.As32(), gLimb.As32())
	f.SHRL(imm8(1), gLimb.As32())
	step(f, ptr(a).Idx(gLimb, 1), gLimb)
	f.other("LEAL", Mem{Index: nibble, Scale: 4}, eLimb.As32())
	f.ANDL(imm8(4), eLimb.As32())
	f.SHRXQ(eLimb, gLimb, gLimb)
	f.ANDQ(word(mask60), gLimb)
	step(f, at(layout("LIMBS"), b).Idx(place, 1), fLimb)
	clear32(f, zero)
	step(f, at(layout("START"), b).Idx(place, 1), eLimb)
	f.ADDQ(eLimb, eLimb)
	f.MOVQ(fLimb, m)
	halves := func(x GPPhysical, low, high Mem) {
		f.MOVL(x.As32(), R10L)
		f.ANDL(U32(mask30), R10L)
		f.MOVQ(R10, low)
		f.SARQ(imm8(30), x)
		f.MOVQ(x, high)
	}
	for lane, x := range [4]GPPhysical{laneF: fLimb, laneG: gLimb, laneD: zero, laneE: eLimb} {
		halves(x, limb(0, lane).Idx(place, 8), limb(1, lane).Idx(place, 8))
	}
	halves(m, limbOfM(0).Idx(place, 2), limbOfM(1).Idx(place, 2))
	f.ADDL(imm8(15), nibble.As32())
	f.ADDL(imm8(8), place.As32())
	f.CMPL(place.As32(), imm8(72))
	f.JNE(f.to("split"))
	f.note("two zero limbs above d, which the end reads")
	f.MOVQ(zero, limb(limbs30, laneD))
	f.MOVQ(zero, limb(limbs30+1, laneD))

	u, v, q, r := u30, v30, q30, r30
	f.note("AVX2 shifts no signs into 64 bits, so sums are raised by 2^62: X11 adds 2^62 − 2^32 and the carry 2^32; X14 is the first carry")
	f.VPBROADCASTQ(word(s.raise-s.raise>>30), raise30)
	f.VPBROADCASTQ(word(s.raise>>30), carryIn)
	f.VPBROADCASTQ(word(mask30), ones30)
	f.VPXOR(least30, least30, least30)
	f.note("−1/m")
	f.VPBROADCASTQ(at(9, b), inverse30)
	f.note("the counter 0 and the identity")
	clear32(f, counter30)
	f.MOVL(imm32(1<<s.steps), u.As32())
	clear32(f, v, q)
	f.MOVL(u.As32(), r.As32())
	f.note("the low limbs of f and g, in one load of sixteen bytes as in wadd")
	f.VMOVDQU(limb(0, laneF), X4)
	f.VMOVQ(X4, f0.As64())
	f.VPEXTRQ(imm8(1), X4, g0.As64())
	f.label("group")
	s.group(f)
	f.note("at 0 the end follows, at −1 it is done")
	f.DECQ(groups)
	f.JS(f.to("words"))
	f.JEQ(f.to("last"))
	f.VMOVQ(public, RSI)
	f.TESTQ(RSI, RSI)
	f.JEQ(f.to("group"))
	f.note("a public input: stop when g is zero")
	f.VPSRLDQ(imm8(8), any30, any30)
	f.VPTEST(any30, any30)
	f.JNE(f.to("group"))
	f.note("d = ±d/128 plus a multiple of m that makes it positive, by the sign of f")
	f.label("last")
	f.VPBROADCASTQ(word(s.least), least30)
	clear32(f, groups, v, q, r)
	f.MOVL(I32(2), u.As32())
	f.ANDQ(limb(0, laneF), u)
	f.DECQ(u)
	f.NEGQ(u)
	f.SHLQ(imm8(23-s.fill()), u) // 2^30/128, less what group fills up
	f.JMP(f.to("group"))

	low, high := RAX, RBX
	f.label("words")
	f.LEAQ(byteAt(work, R14), a)
	for j := range 5 {
		f.note("15 bytes from four limbs of d; the 16th is zero")
		for i, x := range []Register{low, high} {
			f.MOVQ(limb(4*j+2*i+1, laneD), x)
			f.SHLQ(imm8(30), x)
			f.ORQ(limb(4*j+2*i, laneD), x)
		}
		f.MOVQ(high, RDX)
		f.SHLQ(imm8(60), RDX)
		f.ORQ(RDX, low)
		f.SHRQ(imm8(4), high)
		f.MOVQ(low, byteAt(15*j, a))
		f.MOVQ(high, byteAt(15*j+8, a))
	}
	f.VMOVQ(kept, RDI)
	f.VPEXTRQ(imm8(1), kept, b)
	f.VMOVQ(keptPC, pc)
	f.LEAQ(scratch(0), R8)
	f.JMP(unitAt("reduce"))
}

// group applies the matrix (u, v, q, r) to the limbs, and meanwhile makes the next matrix from the low words f0 and g0.
// It leaves the low words after that in f0 and g0, and the or of the new limbs in any. d and e take multiples j ≥ least
// of m. Sums are raised, since AVX2 shifts no signs in: each has raise − raise/2^30 added, and raise/2^30 in its carry.
//
// A step (chapter 7) works on ff = 64f and gg = 128g, with the counter c (−1 − t in divsteps of c/modulus.c). The low
// byte of gg is at least 128 if g is odd and at most 1 if not, so BZHI gives ff or 0. If g is odd and the counter is not
// negative, which CMP finds as sign < odd (unsigned), f takes the old g, g becomes (g − f)/2 and the counter changes
// sign. Else g becomes (g + f)/2 or g/2; a negative counter takes off the complement, which leaves a 1 that the next
// shift drops. A marker 2^62 in gg follows the matrix: after 27 steps
// ff = 64f₁ + 2^34·v and gg = 128g₁ + 2^35·r, with |f₁|, |g₁| < 2^27 and |v|, |r| ≤ 2^27. BZHI with a secret index is
// not on Intel's list of instructions in constant time, and rests on timing tests (README, Security claims).
//
// The update leaves f = f₀ + 2^27·f_h and g = g₀ + 2^27·g_h, which the new matrix takes to f₁ + u·f_h + v·g_h. Since
// u·f₀ + v·g₀ = 2^27·f₁, that is f₁ + vγ modulo 2^27 for γ = g_h − (g₀/f₀)·f_h, and the same holds for g with r.
func (s shape30) group(f *file) {
	u, v, q, r, counter := u30, v30, q30, r30, counter30
	diagonal, across, j, carry, x, y := X4, X5, X6, []Register{X7, X0}, X8, X9 // carries of (f, g) and of (d, e)
	products := func(limbs Mem) {
		f.VMOVDQU(limbs, x)
		f.VPSHUFD(U8(0x4e), x, y)
		f.VPMULDQ(diagonal, x, x)
		f.VPMULDQ(across, y, y)
	}
	twice := func(low, high Register, to VecPhysical, note string) {
		f.VMOVQ(low, to.AsX())
		f.VPINSRQ(imm8(1), high, to.AsX(), to.AsX())
		f.note("%s", note)
	}
	ff, gg, inv := RSI, RDI, R10L
	f.note("A group (gen/words_x86.go): AX BX CX DX have the matrix u v q r in their low halves, R8 and R9 the low words f₀ and g₀.")
	twice(u, r, diagonal, "(u, r)")
	twice(v, q, across, "(v, q)")
	f.note("27 steps, limbs of 30 bits")
	f.VPSLLQ(imm8(s.fill()), diagonal, diagonal)
	f.VPSLLQ(imm8(s.fill()), across, across)
	f.ANDL(imm32(1<<s.steps-1), f0)
	f.ANDL(imm32(1<<s.steps-1), g0)
	f.MOVL(f0, ff.As32())
	f.note("64f")
	f.SHLQ(imm8(6), ff)
	f.MOVL(g0, gg.As32())
	f.BTSQ(imm8(s.marker-7), gg)
	f.note("128g, with a marker on top")
	f.SHLQ(imm8(7), gg)
	f.note("j in X6, at least X12: the multiples of m that clear the low limbs of d and e")
	products(limb(0, laneD))
	f.VPADDQ(x, y, j)
	f.VPMULUDQ(inverse30, j, j)
	f.VPSUBQ(least30, j, j)
	f.VPAND(ones30, j, j)
	f.VPADDQ(least30, j, j)
	f.VMOVDQA(carryIn, carry[0])
	f.VMOVDQA(carryIn, carry[1])
	f.VPXOR(any30, any30, any30)
	f.note("1/f modulo 2^5, then 2^10, 2^20 and 2^32")
	f.LEAL(ptr(f0.As64()).Idx(f0.As64(), 2), inv)
	f.XORL(imm8(2), inv)
	for range s.newton {
		f.MOVL(f0, EAX)
		f.IMULL(inv, EAX)
		f.NEGL(EAX)
		f.ADDL(imm8(2), EAX)
		f.IMULL(EAX, inv)
	}
	place, sign, odd, next := R8, RAX, RBX, RCX
	clear32(f, place)
	f.MOVL(I32(63), EBP) // the count of SARX
	f.note("nine turns of three steps and two limbs, with SI = 64f, DI = 128g, R12 the counter c, and R8 the place of the limb")
	step := func() {
		f.BZHIQ(gg, ff, odd)
		f.SARXQ(RBP, counter, sign)
		f.SARQ(imm8(1), gg)
		f.LEAQ(byteAt(1, counter), next)
		f.NEGQ(counter)
		f.CMPQ(sign, odd)
		f.CMOVQCS(gg, ff)
		f.CMOVQCC(next, counter)
		f.XORQ(sign, odd)
		f.SUBQ(odd, gg)
	}
	f.label("steps")
	f.timed("invert", nil, func() {
		for i := range 3 {
			if i == 0 {
				f.note("BX = 64f if g is odd, by the low byte of DI as index, else 0; AX = 0, or all ones if c < 0. If AX < BX (unsigned),")
				f.note("f = g and c = −c, else c = c + 1. DI = 64g − BX, or 64g + BX + 1 if c was negative.")
			} else {
				f.note("a step, then a limb")
			}
			step()
			if i == 0 {
				continue
			}
			for k, lane := range []int{laneF, laneD} {
				products(limb(0, lane).Idx(place, 4))
				f.VPADDQ(y, x, x)
				if lane == laneD {
					f.note("the limb of m, by a wide load since the address steps")
					f.VPSHUFD(U8(0x44), limbOfM(0).Idx(place, 1), y)
					f.VPMULUDQ(j, y, y)
					f.VPADDQ(y, x, x)
				}
				f.VPADDQ(raise30, x, x)
				f.VPADDQ(x, carry[k], carry[k])
				f.VPAND(ones30, carry[k], x)
				f.VMOVDQU(x, limb(-1, lane).Idx(place, 4))
				if lane == laneF {
					f.VPOR(x, any30, any30)
				}
				f.VPSRLQ(imm8(30), carry[k], carry[k])
			}
			f.ADDL(imm8(8), place.As32())
		}
	})
	f.CMPL(place.As32(), end30.As32())
	f.JNE(f.to("steps"))
	f.note("the top limb, without the raise")
	for k, lane := range []int{laneF, laneD} {
		f.VPSUBQ(carryIn, carry[k], carry[k])
		f.VMOVDQU(carry[k], limb(-1, lane).Idx(place, 4))
	}
	f.VPOR(carry[0], any30, any30)
	f.note("the turns for which the shorter modulus has no limbs")
	f.JMP(f.to("enough"))
	f.label("idle")
	for range 3 {
		step()
	}
	f.ADDL(imm8(16), place.As32())
	f.label("enough")
	f.CMPL(place.As32(), I32(limbs30*8))
	f.JNE(f.to("idle"))
	f.note("The next low words are f₁ + vγ and g₁ + rγ modulo 2^27, for γ = g_h − (g₀/f₀)·f_h from the bits above the group.")
	fh, gamma := R8L, R11L
	for lane, h := range [2]Register{laneF: fh.As64(), laneG: gamma.As64()} {
		f.MOVQ(limb(1, lane), h)
		f.SHLQ(imm8(30), h)
		f.ORQ(limb(0, lane), h)
		f.SHRQ(imm8(s.steps), h)
	}
	f.IMULL(g0, fh)
	f.IMULL(inv, fh)
	f.SUBL(fh, gamma)
	f.note("the marker comes out as v and r, rounded")
	f.MOVQ(U64(1<<(s.vAt()-1)), RCX)
	f.LEAQ(ptr(ff).Idx(RCX, 1), v)
	f.SARQ(imm8(s.vAt()), v)
	f.LEAQ(ptr(gg).Idx(RCX, 2), r)
	f.SARQ(imm8(s.vAt()+1), r)
	f.note("f₁ and g₁ modulo 2^28")
	f.SHRQ(imm8(6), ff)
	f.SHRQ(imm8(7), gg)
	row := func(w1 GPPhysical, left, right, low Register) {
		f.note("u or q, by a division modulo 2^32")
		f.MOVL(w1.As32(), left)
		f.SHLL(imm8(s.steps), left)
		f.MOVL(right, EBP)
		f.IMULL(g0, EBP)
		f.SUBL(EBP, left)
		f.IMULL(inv, left)
		f.MOVL(gamma, EBP)
		f.IMULL(right, EBP)
		f.LEAL(ptr(w1).Idx(RBP, 1), low)
	}
	row(ff, u.As32(), v.As32(), f0)
	row(gg, q.As32(), r.As32(), gamma)
	f.MOVL(gamma, g0)
}

func digits(f *file) {
	f.begin("digits", "DIGITS: four digits at a time, in the 16-bit parts of a register. As fastp_digits in c/machine.c,",
		"but without the tag in bit 15, and it keeps the digits behind the last.",
		"top moves with the columns and lo stays: the teeth end in time, since the first of four columns is below n.",
		"The teeth of a digit fit its part, since a digit has 15 bits. BX = top·n + column, R10 = lo·n, R9 = n, R12 = top − lo;",
		"AX runs down the teeth, R11 collects their bits, and R13 is the end.")
	d, a, n := RDI, RSI, RCX
	end, columns, lo, high, top, signs := R13, R9, R10, R12, RBX, R11
	ones, spread, behind, place, tooth, minus := R8, RBP, X1, RAX, RDX, RAX
	operand(f, 16, d)
	f.LEAQ(byteAt(digitsAt, R14).Idx(d, 2), d)
	f.LEAQ(ptr(d).Idx(n, 2), end)
	f.MOVL(n.As32(), columns.As32())
	f.RORXQ(imm8(48), instruction, lo)
	f.MOVBLZX(lo.As8(), lo.As32())
	f.SHRQ(imm8(56), instruction)
	f.MOVL(instruction.As32(), high.As32())
	f.note("the bit of the top tooth")
	f.SUBL(lo.As32(), high.As32())
	f.note("the first places of the lowest and the top tooth")
	f.IMULL(columns.As32(), lo.As32())
	f.MOVL(instruction.As32(), top.As32())
	f.IMULL(columns.As32(), top.As32())
	f.MOVQ(U64(0x0001_0001_0001_0001), ones)
	f.MOVQ(U64(0x2000_4000_8001), spread)
	f.note("what the last four may run over")
	f.VMOVDQU(ptr(end), behind)
	f.label("four")
	clear32(f, signs)
	f.MOVQ(top, place)
	f.label("tooth")
	f.MOVL(place.As32(), tooth.As32())
	f.SHRL(imm8(3), tooth.As32())
	f.MOVWLZX(ptr(a).Idx(tooth, 1), tooth.As32())
	f.MOVL(place.As32(), ECX)
	f.ANDL(imm8(7), ECX)
	f.SHRXL(ECX, tooth.As32(), tooth.As32())
	f.ANDL(imm8(15), tooth.As32())
	f.note("four bits to four parts")
	f.IMULQ(spread, tooth)
	f.ANDQ(ones, tooth)
	f.LEAQ(ptr(tooth).Idx(signs, 2), signs)
	f.SUBQ(columns, place)
	f.CMPQ(place, lo)
	f.JGE(f.to("tooth"))
	f.SHRXQ(high, signs, minus)
	f.note("1 where the top tooth is negative")
	f.ANDNQ(ones, minus, minus)
	f.SHLXQ(high, minus, RDX)
	f.note("in those parts, ones below the bit of the top tooth")
	f.SUBQ(minus, RDX)
	f.SHLXQ(high, ones, RCX)
	f.ANDNQ(signs, RCX, signs)
	f.XORQ(RDX, signs)
	f.LEAQ(ptr(minus).Idx(signs, 2), signs)
	f.MOVQ(signs, ptr(d))
	f.ADDQ(imm8(4), top)
	f.ADDQ(imm8(8), d)
	f.CMPQ(d, end)
	f.JB(f.to("four"))
	f.VMOVQ(behind, ptr(end))
	f.RET()
}
