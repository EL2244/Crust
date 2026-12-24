package main

import (
	"fmt"
	"math/big"
	"math/bits"
	"slices"
	"strings"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// INVERT for cores with IFMA gives the result of fastp_inverse in c/modulus.c by other divsteps, those of the
// period-three rule (chapter 7); their plain form is plain.steps in invert_test.go. Step i has the sign s = −1, −1, +1
// and the increment 0, 1, 1 for i = 0, 1, 2 modulo 3. It halves g, or g + s·f if g is odd. If g is odd and the counter
// c ≥ 0, f becomes the old g and c becomes −c; else c takes the increment.
//
// A pass has two groups, of 26 and 25 steps, on words in general registers. Meanwhile the matrix of the pass before is
// applied to (f, g, d, e), which lie in lanes 0 to 3 of eleven registers, in limbs of 52 bits. They begin as twice
// (m, x, 0, start), for x = [a] and START of c/modulus.c. A group takes the low words (f₀, g₀) to (f₁, g₁), by the
// matrix with the rows (u, v) and (q, r) over 2^26. In the second group these letters are −2 times the matrix of its 25
// steps, and give (−f₁, −g₁). A pass is one turn of the loop; the passes of c/modulus.c, of 60 steps, only set the count.
//
// For odd f ≤ 2^b, 0 ≤ g ≤ f, gcd(f, g) = 1 and c = 0 at first, f = ±1 from 1,014 steps on if b = 384, and from 1,377 on
// if b = 521 (periodThree_384_unit and _521_unit in proofs/NistP/Inversion/CountThree.lean). So 20 and 27 passes
// count, and the loop takes one more for the last update. No known input needs the last passes, so check compares the
// count with these numbers, of which the second is 27·51 exactly.
//
// Words. A = 64·f and G = 128·g, for the low 26 bits of f and g, so the low byte of G is 128 or 0, and BZHI gives A or
// 0 (its index is secret, as in invert; its time is taken to be fixed). A marker ±2^60 in G comes out as the column (v,
// r) of the matrix: A = 64·f₁ + 2^33·v and G = 128·g₁ + 2^34·r, with |v|, |r| ≤ 2^26. The column (u, q) follows by a
// division modulo 2^32.
//
// The counter lies in a byte y, so that one comparison with the low byte of G decides a swap, and the complement
// negates c:
//
//	i mod 3  y before  swap if          y after a swap    else   H gets, if g is odd
//	0        128 − c   G ≥ y, no carry  ^y = 127 + c      y − 1  − A
//	1        127 − c   y < G, carry     that of row 0     y − 1  − A
//	2        127 − c   y < G, carry     ^y = 128 + c      y      + A
//
// A swap sets A = H. Row 1 can use the complement of row 0 (see steps). In row 0 y must not be 0, or an even g would
// swap. A pass raises c by at most 34. In its last step the size of c (c, or −c − 1 below zero) is cut to 63, which
// leaves c in [−63, 64]; rest ≤ 0 is minus what was cut off, and joins the size again at the next cut. So the byte does
// not wrap, and while rest is not 0 it keeps the sign of c.
//
// Bounds. The marker of the second group is negative, so the matrix of a pass is −2 times that of its 51 steps: the
// entries are even (unbias halves them) and lie in [−2^52, 2^52), 52 bits and a sign. For in the steps' matrix the
// sizes in a row add up to at most 2^51, and since the matrix is regular, an entry has that size only where f is the
// first f or the first g: it is +2^51. All four numbers change sign with each pass, which keeps f·start ≡ d·x and
// g·start ≡ e·x. |f|, |g| ≤ m after the first update. d and e grow by less than m in each of at most 28 updates, from
// start < 2m (the first update halves), so they stay below 30m < 2^526 (mostD), and fits checks that their top limbs
// have room.
// Top limbs are held 2^51 larger. A sum in update has six halves of products, three further terms below 2^52 and a
// carry: it is below 2^56 in size. invert_test.go runs this text beside the plain steps, also from the ends of these
// bounds.
type inversion struct {
	*file
	shape52
	part  string        // for remarks
	names map[Op]string // too, of registers and places
	out   []*line       // see lines

	a, g, h                          GPPhysical // G and H = G/2 trade registers with each step
	y, negated, odd, rest, one, ones GPPhysical // one and ones serve SARX and ANDN, which write a third register
	scaled, ratio, uq0, vr0, last    Register   // from pass to pass
	diagonal, across, unbias         Register   // within a pass
	above0, above, above1            Register   // of f and g: limb 0 from bit 26 on; bits 26 to 77; those above the second group
	bias                             Mem

	twin *inversion // the second of a pair, which has its own steps
	half int        // 1 for that one
	size int        // lanes in a register
	n    int        // limbs
	zero Register   // if there is one to spare
}

// The four forms. Where the registers lack the lanes, d and e lie apart, in memory.
//
//	size  one inversion         a pair
//	2     f g        (d e)
//	4     f g d e               f g f' g'  (d e d' e')
//	8                           f g d e f' g' d' e'
func (v *inversion) apart() bool { return v.size == 2 || v.size == 4 && v.paired() }
func (v *inversion) register(i int) VecPhysical {
	return map[int]func(int) VecPhysical{2: xmm, 4: y, 8: zmm}[v.size](i)
}

// The numbers of invert52: the steps of the groups, the bit of the marker in H, the size to which c is cut, 2^17/3
// rounded up, and the least t of join.
type shape52 struct {
	count                     [2]int
	marker, cut, third, least int
}

var numbers52 = shape52{count: [2]int{26, 25}, marker: 59, cut: 63, third: 43691, least: 32}

// v comes out at bit vAt of A, and r one higher in G.
func (s shape52) vAt() int { return s.marker - s.count[0] }

// updates is the count of turns that the unit makes of the passes of c/modulus.c, by a formula that fits the two sizes
// (check). mostD is the bound of |d| and |e| in units of m.
func (s shape52) updates(passes int) int { return (4*passes + 4) * s.third >> 17 }
func (s shape52) mostD() int             { return s.updates(passes(521)) + 2 }

// check stops the generator if the numbers do not fit together. falls is how often a pass lowers the byte of the counter.
func (s shape52) check(falls int) {
	first, pass := s.count[0], s.count[0]+s.count[1]
	require(pass == 51 && first == s.count[1]+1, "a pass") // 52 less the doubling by the second marker; whole periods
	for size, proved := range map[int]int{384: 1014, 521: 1377} {
		require(s.updates(passes(size)) == (4*passes(size)+1)/3+1 && pass*(s.updates(passes(size))-1) >= proved, "too few passes")
	}
	require(s.marker <= 61 && 6+first < s.vAt(), "the marker") // G keeps its sign; |64f₁| < 2^(vAt − 1) is rounded off
	require(falls == pass/3*2, "the falls of the counter")
	require(falls <= 127-s.cut && falls <= s.cut, "the counter") // its byte does not wrap, and keeps the sign if cut
	s.fits(521, limbs52)
	require(s.mostD() <= s.least && s.mostD()+s.least+64 <= 2*64, "join")
}

// fits stops it unless a top limb with its bias lies in [0, 2^52).
func (s shape52) fits(size, limbs int) {
	require(size+bits.Len(uint(s.mostD())) < 52*limbs-1, "a top limb")
}

const (
	limbs52        = 11
	mask52, bias51 = 1<<52 - 1, 1 << 51
	firstLimb      = 5 // the register of limb 0
)

// markerOf is that of a group, for H.
func (s shape52) markerOf(group int) uint64 { return uint64(1-2*group) << s.marker }

// Places in the scratch: words that cross between the kinds of registers, then −1/m and the limbs of m in the lanes of
// d and e, with zeros in those of f and g. Only products read these (−1/m also through t), so their bits from 52 on do
// not count; join uses the place of m again. Where d and e lie apart, a row of eight words has limb j of (m m m' m') and
// of (d e d' e'), or in 128 bits the pairs at words 2 and 4. The second of a pair has its crossing words behind those of
// the first. Words cross by a store and a load at a fixed place, which needs no move or shuffle (chapter 11); IMUL loads
// its own operand (x86.go, Ice Lake). In 512 bits they cross by moves, since on Zen 5 the time of such loads depends on
// the place of the code.
const lastWords, firstWords, gammaAt, behind, inverseAt, modulusAt = 44, 46, 48, 8, 64, 72

var lastA, lastH, firstA, firstH, gamma52 = scratch(lastWords), scratch(lastWords + 1), scratch(firstWords), scratch(firstWords + 1), scratch(gammaAt)
var pairA, pairH, pairGamma, upperGamma, pairRest = Z29, Z28, Z27, Z31, X30

// own is the place that the second of a pair has for itself.
func (v *inversion) own(place Mem) Mem { return place.Offset(8 * behind * v.half) }

func (v *inversion) paired() bool        { return v.rest == nil }
func (v *inversion) limb(j int) Register { return v.register(firstLimb + j) }

// keepFirst keeps the words with which a group begins.
func (v *inversion) keepFirst(a, h Register) {
	switch {
	case v.size < 8:
		v.MOVQ(a, v.own(firstA))
		v.MOVQ(h, v.own(firstH))
	case v.half == 0:
		v.VPBROADCASTQ(a, pairA)
		v.VPBROADCASTQ(h, pairH)
	default:
		v.VPBROADCASTQ(a, upperLanes, pairA)
		v.VPBROADCASTQ(h, upperLanes, pairH)
	}
}

// Masks: the lanes of g and e, the signs of the matrix, and the lane of g if the input is public. The signs are secret,
// and mask no access to memory (check-steps).
var lanesGE, minusDiagonal, minusAcross, public52 = K3, K1, K2, K6

// For a pair: the lanes of f and d, of g and e, and all lanes of the second.
var upperFD, upperGE, upperLanes = K4, K5, K6

// A line is an instruction that pass moves among others, or several that share flags and stay together. Vectors that
// come from YMM get their registers from allocate.
type line struct {
	ops    []*ir.Instruction
	remark string
}

// settle makes lines of the instructions so far, with the part as a remark.
func (v *inversion) settle() {
	for _, i := range v.take() {
		v.out = append(v.out, &line{[]*ir.Instruction{i}, v.part})
	}
}

// begins starts a part, says adds to the remark of the last line, and together makes one line of what text writes.
func (v *inversion) begins(part ...any) {
	v.settle()
	v.part = fmt.Sprint(part...)
}
func (v *inversion) says(remark string) {
	v.settle()
	v.out[len(v.out)-1].remark += ": " + remark
}
func (v *inversion) together(text func()) {
	v.settle()
	text()
	v.out = append(v.out, &line{v.take(), v.part})
}

// vector is a value with a name.
func (v *inversion) vector(name string) Register {
	x := Register(v.YMM())
	if v.size == 8 {
		x = v.ZMM()
	} else if v.size == 2 {
		x = v.XMM()
	}
	v.names[x] = name
	return x
}

// lines hands over those written since the last call.
func (v *inversion) lines() (out []*line) {
	v.settle()
	out, v.out = v.out, nil
	return out
}

// steps returns those of group 0 or 1.
func (v *inversion) steps(group int) []*line {
	a, y, negated, odd, rest := v.a, v.y, v.negated, v.odd, v.rest
	for i := range v.count[group] {
		g, h, n := v.g, v.h, v.count[0]*group+i
		v.g, v.h = h, g
		v.begins("step ", n)
		v.BZHIQ(g, a, odd)
		v.says("A if g is odd")
		if i > 0 { // else handOver has made it
			v.SARXQ(v.one, g, h)
		}
		switch {
		case group == 1 && i == v.count[1]-1:
			least := 127 - v.cut // y for the largest c
			sign, swap := negated, odd
			v.MOVBQSX(y.As8(), sign)
			v.SARQ(imm8(63), sign)
			v.says("all ones if c < 0")
			v.together(func() {
				v.CMPB(y.As8(), g.As8())
				v.CMOVQCS(h, a)
				v.LEAQ(ptr(h).Idx(odd, 1), h)
				v.SBBQ(swap, swap)
			})
			v.says("SBB keeps the swap")
			v.MOVBQSX(y.As8(), y)
			v.XORQ(sign, y)
			v.says("127 − c, or 127 − (−c − 1) if c < 0")
			v.XORQ(sign, swap)
			v.says("all ones after a swap or if c < 0: the next c is minus the size")
			if v.paired() { // which has no register for it
				rest = sign
				v.VPEXTRQ(imm8(v.half), pairRest, rest)
			}
			v.ADDQ(rest, y)
			v.says("127 − the whole size")
			v.MOVQ(y, rest)
			v.together(func() {
				v.MOVL(imm32(least), y.As32())
				v.CMPQ(y, rest)
				v.CMOVQLT(rest, y)
			})
			v.says("the cut")
			v.SUBQ(y, rest)
			v.says("rest")
			if v.paired() {
				v.VPINSRQ(imm8(v.half), rest, pairRest, pairRest)
			}
			v.XORQ(swap, y)
			v.says("128 − c for the next step")
		case n%3 == 0:
			v.ANDNQ(v.ones, y, negated)
			v.together(func() {
				v.CMPB(g.As8(), y.As8())
				v.LEAQ(byteAt(-1, y), y)
				v.CMOVQCC(h, a)
				v.CMOVQCC(negated, y)
			})
			v.SUBQ(odd, h)
		case n%3 == 1: // negated serves again: c is as before, or a swap has left c ≤ 0, and only c = 0 swaps now
			v.together(func() {
				v.CMPB(y.As8(), g.As8())
				v.LEAQ(byteAt(-1, y), y)
				v.CMOVQCS(h, a)
				v.CMOVQCS(negated, y)
			})
			v.SUBQ(odd, h)
		default:
			v.ANDNQ(v.ones, y, negated)
			v.together(func() {
				v.CMPB(y.As8(), g.As8())
				v.CMOVQCS(h, a)
				v.CMOVQCS(negated, y)
			})
			v.ADDQ(odd, h)
		}
	}
	return v.lines()
}

// handOver rounds A and G, so that v and r are their top bits, and gives them to the lanes. The next low words are
// ±f₁ + v·γ and ±g₁ + r·γ modulo 2^26 (chapter 7): with u = (2^26·f₁ − v·g₀)/f₀, the bits (f_h, g_h) above the group add
// u·f_h + v·g_h ≡ v·γ, as 2^26 ≡ 0. A and H are 64 times 26 bits, so sums of 32 bits hold them. G agrees with 2H in its
// low byte, which is all that the first step reads. f₁ and g₁ count with + after group 0, and with − after group 1,
// whose marker is negative.
func (v *inversion) handOver(group int) []*line {
	v.begins("handOver ", group)
	a, g, half, entryV := v.a, v.g, v.odd, v.negated
	marker, roundA, roundG := word(v.markerOf(1-group)), word(1<<(v.vAt()-1)), word(1<<v.vAt())
	if group == 1 { // the registers of G and H trade back, since a pass has an odd number of steps
		v.g, v.h = v.h, v.g
	}
	nextG, nextH := v.g, v.h
	v.ADDQ(roundG, g)
	v.ADDQ(roundA, a)
	v.SARXQ(v.one, g, half)
	v.RORXQ(imm8(v.vAt()+1), g, nextH)
	v.says("r modulo 2^30, of which 26 bits count")
	v.RORXQ(imm8(v.vAt()), a, entryV)
	v.says("v modulo 2^31")
	switch {
	case v.size < 8:
		v.MOVQ(a, v.own(lastA))
		v.MOVQ(half, v.own(lastH))
		if v.half == 0 {
			v.VPBROADCASTQ(lastA, v.last)
			v.VPBROADCASTQ(lastH, lanesGE, v.last)
		} else {
			v.VPBROADCASTQ(v.own(lastA), upperFD, v.last)
			v.VPBROADCASTQ(v.own(lastH), upperGE, v.last)
		}
		v.IMULL(v.own(gamma52), entryV.As32())
		v.IMULL(v.own(gamma52), nextH.As32())
	case v.half == 0:
		v.VPBROADCASTQ(a, v.last)
		v.VPBROADCASTQ(half, lanesGE, v.last)
		v.VMOVQ(pairGamma.AsX(), v.ones)
	default:
		v.VPBROADCASTQ(a, upperFD, v.last)
		v.VPBROADCASTQ(half, upperGE, v.last)
		v.VMOVQ(upperGamma.AsX(), v.ones)
	}
	if v.size == 8 {
		v.IMULL(v.ones.As32(), entryV.As32())
		v.IMULL(v.ones.As32(), nextH.As32())
		v.MOVQ(I32(-1), v.ones)
		v.says("which held 64·γ")
	}
	if group == 0 {
		v.LEAL(ptr(g).Idx(nextH, 2), nextG.As32())
		v.ADDL(entryV.As32(), a.As32())
		v.ADDL(half.As32(), nextH.As32())
	} else {
		v.NEGL(a.As32())
		v.LEAL(ptr(half).Idx(half, 1), nextG.As32())
		v.says("G again, whose register has r·γ")
		v.LEAL(ptr(nextG).Idx(nextH, 2), nextG.As32())
		v.says("+ for −, the same in the low byte")
		v.ADDL(entryV.As32(), a.As32())
		v.SUBL(half.As32(), nextH.As32())
	}
	v.keepFirst(a, nextH)
	v.ADDQ(marker, nextH)
	return v.lines()
}

// columns makes (u, q) and (v, r) of the group that has ended, in the low halves of the lanes:
// u = (±2^26·f₁ − v·g₀)/f₀ modulo 2^32, and q alike, with the sign of the group's marker.
func (v *inversion) columns(group int, uq, vr Register) {
	t := v.vector("t")
	v.VPSRAQ(imm8(v.vAt()), v.last, vr)
	v.VPMULUDQ(v.scaled, v.last, t)
	v.VPMULUDQ(v.ratio, vr, uq)
	if group == 0 {
		v.VPSUBQ(t, uq, uq)
	} else {
		v.VPADDQ(t, uq, uq)
	}
}

// reciprocal sets ratio = i·g₀ and scaled = 2^20·i, for i = −1/f₀ and the words with which a group has begun. 3f xor −4
// is right modulo 2^5, and with e = 1 + f·i the product i·(1 + e)(1 + e²)(1 + e⁴) modulo 2^38 (e² comes from 32 bits of e).
func (v *inversion) reciprocal(group int) []*line {
	v.begins("reciprocal ", group)
	i, g0, f0, e, e2, e4 := v.vector("i"), v.vector("g0"), v.vector("f0"), v.vector("e"), v.vector("e2"), v.vector("e4")
	if v.size == 8 {
		i, g0 = pairA, pairH
	} else {
		v.VPBROADCASTQ(firstA, i)
		v.VPBROADCASTQ(firstH, g0)
	}
	if v.size == 4 && v.paired() {
		v.VPBROADCASTQ(v.twin.own(firstA), upperLanes, i)
		v.VPBROADCASTQ(v.twin.own(firstH), upperLanes, g0)
	}
	v.VPSRLQ(imm8(6), i, f0)
	v.VPSRLQ(imm8(5), i, i)
	v.VPADDQ(f0, i, i)
	v.VPXORQ_BCST(word(1<<64-4), i, i)
	v.VPBROADCASTQ(word(1), e)
	v.VPMADD52LUQ(f0, i, e)
	v.VPMULUDQ(e, e, e2)
	v.VPMADD52LUQ(e, i, i)
	v.VPMULUDQ(e2, e2, e4)
	v.VPMADD52LUQ(e2, i, i)
	v.VPSRLQ(imm8(6), g0, g0)
	v.VPMADD52LUQ(e4, i, i)
	v.VPMULUDQ(g0, i, v.ratio)
	v.VPSLLQ(imm8(v.count[0]-6), i, v.scaled)
	return v.lines()
}

// makeGamma stores 64·γ, for γ = g_h + ratio·f_h and the bits (f_h, g_h) above those of the group.
func (v *inversion) makeGamma(group int, above Register) []*line {
	v.begins("makeGamma ", group)
	t := v.vector("t")
	v.VPSHUFD(U8(0x4e), above, t)
	v.VPMADD52LUQ(v.ratio, above, t)
	if v.size == 8 {
		v.VPSLLQ(imm8(6), t, pairGamma)
		v.VALIGNQ(imm8(4), pairGamma, pairGamma, upperGamma)
	} else {
		v.VPSLLQ(imm8(6), t, t)
		v.VMOVDQU64(t, gamma52)
	}
	if v.size == 4 && v.paired() {
		v.VEXTRACTI64X2(imm8(1), t, v.twin.own(gamma52))
	}
	return v.lines()
}

// middle keeps the matrix of the first group, and applies it to the 52 bits above that group, which gives those above
// the second. update has taken 2^27 off g's lane of above, which cancels the 2^27·v and 2^27·r that last brings.
func (v *inversion) middle() []*line {
	v.begins("middle")
	v.columns(0, v.uq0, v.vr0)
	t, signed, fh, gh := v.vector("t"), v.vector("signed"), v.vector("fh"), v.vector("gh")
	v.VPSRAQ(imm8(6), v.last, t)
	v.VPSUBQ_BCST(word(1<<(v.vAt()-7)), t, t)
	v.says("(f₁ + 2^27·v, g₁ + 2^27·r)")
	v.VPSHUFD(U8(0xee), v.above, gh)
	v.VPSHUFD(U8(0x44), v.above, fh)
	v.VPMADD52LUQ(v.vr0, gh, t)
	v.VPMULDQ_BCST(word(1), v.uq0, signed)
	v.says("extends the sign of the low half")
	v.VPMADD52LUQ(signed, fh, t)
	v.VPSRLQ(imm8(v.count[0]), t, v.above1)
	return v.lines()
}

// matrix multiplies those of the two groups: diagonal = (u, r) and across = (v, q), in both halves, with their signs in
// masks.
func (v *inversion) matrix() []*line {
	v.begins("matrix")
	v.diagonal, v.across, v.unbias = v.vector("diagonal"), v.vector("across"), v.vector("unbias")
	uq, vr := v.vector("uq"), v.vector("vr")
	v.columns(1, uq, vr)
	for _, p := range [][3]Register{{v.diagonal, v.uq0, v.vr0}, {v.across, v.vr0, v.uq0}} {
		low, high := v.vector("low"), v.vector("high")
		v.VPUNPCKLQDQ(p[2], p[1], low)
		v.VPUNPCKHQDQ(p[2], p[1], high)
		v.VPMULDQ(vr, high, high)
		v.VPMULDQ(uq, low, low)
		v.VPADDQ(low, high, p[0])
	}
	v.VPMOVQ2M(v.diagonal, minusDiagonal)
	v.VPMOVQ2M(v.across, minusAcross)
	v.VPADDQ(v.diagonal, v.across, v.unbias)
	v.VPSRAQ(imm8(1), v.unbias, v.unbias)
	v.VPSUBQ_BCST(v.bias, v.unbias, v.unbias)
	v.says("what the bias of the top limbs adds, less the new bias")
	return v.lines()
}

// update sets x = (diagonal·x + across·other + t·m)/2^52, where other is x with neighbouring lanes exchanged and t
// clears the lowest limb of d and e. Limb j is the high halves of the products of limbs j, the low halves of those of
// limbs j + 1, and a carry. An entry below zero is multiplied as its low 52 bits, so limb j of the other factor is
// taken off. The first part ends with the bits of f and g above the first group.
//
// If d and e lie apart it is written twice: for f and g, which take nothing of m, and, if upper, for d and e in memory.
func (v *inversion) update(upper bool) (first, rest []*line) {
	v.begins("update")
	lower, withM, half := !upper, upper || !v.apart(), 2*oneIf(upper && v.size == 2)
	steps := lower && v.above != nil // steps follow, and want bits of f and g
	limb := func(j int) Register {
		if lower {
			return v.limb(j)
		}
		x := v.vector(fmt.Sprint("limb ", j, " of d and e"))
		v.VMOVDQU64(limbOfD(j), x)
		return x
	}
	result := func(j int, write func(x Register)) {
		if lower {
			write(v.limb(j))
			return
		}
		x := v.vector(fmt.Sprint("limb ", j, " of d and e"))
		write(x)
		v.VMOVDQU64(x, limbOfD(j))
	}
	next := limb(0)
	diagonal, across, low, t, carry, other := v.diagonal, v.across, v.vector("low"), v.vector("t"), v.vector("carry"), v.vector("other")
	mask, inverse, cancel := word(mask52), scratch(inverseAt+half), word(slices.Repeat([]uint64{0, 1 << (v.vAt() - 6)}, 4)...)
	v.VPSHUFD(U8(0x4e), next, other)
	v.VPBROADCASTQ(mask, low)
	v.says("2^52 − 1, so that the carry is rounded up, as the sum with t·m will be")
	v.VPMADD52LUQ(diagonal, next, low)
	v.VPMADD52LUQ(across, other, low)
	v.VPSRLQ(imm8(52), low, carry)
	for j := range v.n {
		v.begins("update, limb ", j)
		sum, x, m, nextM := v.vector("sum"), next, scratch(modulusAt+8*j+half), scratch(modulusAt+8*j+8+half)
		if v.zero != nil {
			v.VPSUBQ_Z(x, v.zero, minusDiagonal, sum)
		} else {
			v.VPXORQ(sum, sum, sum)
			v.VPSUBQ(x, sum, minusDiagonal, sum)
		}
		v.VPMADD52HUQ(diagonal, x, sum)
		v.VPMADD52HUQ(across, other, sum)
		v.VPSUBQ(other, sum, minusAcross, sum)
		if j == v.n-1 {
			v.VPSUBQ(v.unbias, sum, sum)
			if withM {
				v.VPMADD52HUQ(m, t, sum)
			}
			result(j, func(x Register) { v.VPADDQ(carry, sum, x) })
			break
		}
		other, next = v.vector("other"), limb(j+1)
		v.VPSHUFD(U8(0x4e), next, other)
		v.VPMADD52LUQ(diagonal, next, sum)
		v.VPMADD52LUQ(across, other, sum)
		switch j {
		case 0:
			v.VPADDQ(carry, sum, sum)
			if steps {
				v.VPSRAQ(imm8(v.count[0]), sum, v.above0)
				v.says("t·m is zero in the lanes of f and g; the carry into limb 1 comes along")
				first = v.lines()
			}
			if withM {
				v.VMOVDQU64(inverse, t)
				v.VPMADD52LUQ(inverse, low, t)
				v.says("(low + 1)·(−1/m) modulo 2^52; products read no higher bit of low or t")
			}
		case 1:
			if !steps {
				break
			}
			up := v.vector("up")
			v.VPSLLQ(imm8(52-v.count[0]), sum, up)
			v.says("limb 1 without the carry, which above0 has")
			v.VPSUBQ(cancel, v.above0, v.above)
			v.says("for middle")
			v.VPADDQ(up, v.above, v.above)
		}
		if withM {
			v.VPMADD52HUQ(m, t, sum)
			v.VPMADD52LUQ(nextM, t, sum)
		}
		if j > 0 {
			v.VPADDQ(carry, sum, sum)
		}
		carry = v.vector("carry")
		v.VPSRAQ(imm8(52), sum, carry)
		result(j, func(x Register) { v.VPANDQ_BCST(mask, sum, x) })
	}
	return first, v.lines()
}

// among spreads side evenly among the lines of chain, but for the last spare ones.
func among(chain, side []*line, spare int) (out []*line) {
	k := 0
	for i, l := range chain {
		out = append(out, l)
		for k < len(side) && k*(len(chain)-spare) <= i*len(side) {
			out = append(out, side[k])
			k++
		}
	}
	return append(out, side[k:]...)
}

// allocate writes the lines, with a register from 16 to 29 for each value, from its first mention to its last.
func (v *inversion) allocate(lines []*line) {
	last, at, free := map[Op]*line{}, map[Op]Op{}, []Op{}
	for _, l := range lines {
		for _, i := range l.ops {
			for _, x := range i.Operands {
				last[x] = l
			}
		}
	}
	for r := firstLimb + limbs52; r < 30-3*oneIf(v.size == 8)+2*oneIf(v.size == 2); r++ {
		free = append(free, v.limb(r-firstLimb))
	}
	for _, l := range lines {
		var ending []Op
		for _, i := range l.ops {
			part, more, found := strings.Cut(l.remark, ": ")
			remark := part + v.naming(i)
			if found {
				remark += "; " + more
			}
			for k, x := range i.Operands {
				if r, ok := x.(Register); !ok || !r.ID().IsVirtual() {
					continue
				}
				require(x.(Register).Size() == v.limb(0).Size(), "a value of another width")
				if at[x] == nil {
					zeroes := i.Opcode == "VPXORQ" && slices.Equal(i.Operands, []Op{x, x, x})
					if slices.Contains(i.Inputs, x) && !zeroes {
						panic("invert52: read before it is written: " + i.Opcode)
					}
					at[x], free = free[0], free[1:]
				}
				if last[x] == l && !slices.Contains(ending, at[x]) {
					ending = append(ending, at[x])
				}
				i.Operands[k] = at[x]
			}
			for _, list := range [][]Op{i.Inputs, i.Outputs} {
				for k, x := range list {
					if at[x] != nil {
						list[k] = at[x]
					}
				}
			}
			v.put(i, remark)
		}
		free = append(free, ending...)
	}
}

// naming gives the place that an instruction reads, and the name of what it writes.
func (v *inversion) naming(i *ir.Instruction) (text string) {
	for k, x := range i.Operands {
		name := v.names[x]
		if name != "" && k == len(i.Operands)-1 {
			text += " → " + name
		} else if name != "" && IsMem(x) {
			text += ", reads " + name
		}
	}
	return text
}

// sameOrder stops the generator if woven has changed the order of two lines of plain of which one writes what the
// other names. Words in memory go by their addresses. Only the steps and hand-overs use flags, and they keep
// their order.
func sameOrder(plain, woven []*line) {
	written, named := map[any]int{}, map[any]int{} // the last place so far, plus 1
	for _, l := range plain {
		place := slices.Index(woven, l) + 1
		if place == 0 || len(woven) != len(plain) {
			panic("invert52: a line is lost or doubled")
		}
		for _, i := range l.ops {
			touch := func(x any, writes bool) {
				if written[x] > place || writes && named[x] > place {
					panic("invert52: out of order: " + i.Opcode + ", " + l.remark)
				}
				if named[x] = max(named[x], place); writes {
					written[x] = place
				}
			}
			for _, r := range slices.Concat(i.Registers(), i.InputRegisters()) {
				touch(r.ID(), false)
			}
			for _, r := range i.OutputRegisters() {
				touch(r.ID(), true)
			}
			for _, x := range i.Operands {
				if IsMem(x) {
					touch(x, slices.Contains(i.Outputs, x))
				}
			}
		}
	}
}

// both writes a part for the inversion and its twin, which take turns step by step: they share the register odd.
func (v *inversion) both(part func(*inversion, int) []*line, group int) (out []*line) {
	first := part(v, group)
	if v.twin == nil {
		return first
	}
	second := part(v.twin, group)
	step := func(l *line) string { name, _, _ := strings.Cut(l.remark, ":"); return name }
	for len(first) > 0 {
		n := slices.IndexFunc(first, func(l *line) bool { return step(l) != step(first[0]) })
		if n < 0 {
			n = len(first)
		}
		m := len(second) - len(first) + n
		if n < len(first) {
			m = n
		}
		out, first, second = slices.Concat(out, first[:n], second[:m]), first[n:], second[m:]
	}
	return out
}

// pass weaves the work in lanes among the steps, in the order in which the hand-overs wait for it. Where the pieces are
// cut was picked by timing.
func (v *inversion) pass() {
	v.flush()
	follow := v.follow
	v.follow = func(*ir.Instruction) { panic("invert52: written within a pass") }
	v.above0, v.above, v.above1 = v.vector("above0"), v.vector("above"), v.vector("above1")
	matrix := v.matrix()
	first, rest := v.update(false)
	if v.apart() {
		_, upper := v.update(true)
		if v.paired() { // has no registers for both at once
			rest = append(rest, upper...)
		} else {
			rest = among(upper, rest, 0)
		}
	}
	reciprocal := v.reciprocal(0)
	gamma0 := slices.Concat(reciprocal, v.makeGamma(0, v.above0))
	group0, handOver0 := v.both((*inversion).steps, 0), v.both((*inversion).handOver, 0)
	gamma1 := slices.Concat(v.middle(), v.reciprocal(1), v.makeGamma(1, v.above1))
	group1, handOver1 := v.both((*inversion).steps, 1), v.both((*inversion).handOver, 1)
	falls := 0
	for _, l := range slices.Concat(group0, group1) {
		for _, i := range l.ops {
			if i.Opcode == "LEAQ" && i.Operands[0] == Op(byteAt(-1, v.y)) {
				falls++
			}
		}
	}
	v.check(falls)

	const early, spare = 6, 4 // lines: of matrix before reciprocal, of steps without company
	half, most := (len(first)+len(rest))/2-len(first), (len(first)+len(rest))*4/5-len(first)
	side0 := slices.Concat(matrix[:early], among(reciprocal, matrix[early:], 0), first, gamma0[len(reciprocal):], rest[:half])
	side1 := append(among(rest[half:most], gamma1, 0), rest[most:]...)
	lines := slices.Concat(among(group0, side0, spare), handOver0, among(group1, side1, spare), handOver1)
	sameOrder(slices.Concat(matrix, first, rest, gamma0, group0, handOver0, gamma1, group1, handOver1), lines)

	// END clears 16 KiB of stack after a secret. Asking for lines of the stack here, 768 bytes further down in each
	// pass, hides those misses. The last requests, up to 21 KiB down, are idle, and so are all for a public input. A
	// prefetch does not fault.
	v.begins("the stack that END clears")
	for i := range 12 {
		if v.twin == nil {
			v.other("PREFETCHW", byteAt(-64*i, RSI))
		} else {
			v.other("PREFETCHW", byteAt(-64*i, RSP).Idx(RCX, 8))
		}
		lines = slices.Insert(lines, 40*i, v.lines()...)
	}
	v.follow = follow
	v.timed(v.unit, nil, func() { v.allocate(lines) })
}

// split loads twice (m, [a], 0, start) into the lanes, and stores the limbs of m. Limb j of twice a number begins at its
// bit 52j − 1. start has limbs of 60 bits. The first update halves them, since 2^52 does not fit an entry.
func (v *inversion) split() {
	a, b, start, t, onlyF, onlyG, onlyE, lanesDE, mask := RSI, RDX, R9, Y0, K1, K2, K4, K5, word(mask52)
	for j := range limbs52 {
		x := y(firstLimb + j)
		v.note("limb %d of 2·start, 2m and 2[a], and of m", j)
		if j == 0 {
			v.VPSLLQ_BCST_Z(imm8(1), at(0, start), onlyE, x)
			v.VPSLLQ_BCST(imm8(1), at(0, b), onlyF, x)
			v.VPSLLQ_BCST(imm8(1), at(0, a), onlyG, x)
		} else {
			from := 52*j - 1
			low := at(from/60, start)
			v.VPSRLQ_BCST_Z(imm8(from%60), low, onlyE, x)
			if from%60+52 > 60 && from/60 < 8 {
				v.VPSLLQ_BCST_Z(imm8(60-from%60), low.Offset(8), onlyE, t)
				v.VPORQ(t, x, x)
			}
			v.VPSRLQ_BCST(imm8(from%8), byteAt(from/8, b), onlyF, x)
			v.VPSRLQ_BCST(imm8(from%8), byteAt(from/8, a), onlyG, x)
		}
		byteOfM := min(52*j/8, 64) // not into the tenth word
		v.VPSRLQ_BCST_Z(imm8(52*j-8*byteOfM), byteAt(byteOfM, b), lanesDE, t)
		v.VPANDQ_BCST(mask, x, x)
		v.VMOVDQU64(t, at(modulusAt+8*j, R8))
	}
	top52 := y(firstLimb + limbs52 - 1)
	v.VPORQ_BCST(v.bias, top52, top52)
	v.note("−1/m is the tenth word of m")
	v.VPBROADCASTQ_Z(at(9, b), lanesDE, t)
	v.VMOVDQU64(t, at(inverseAt, R8))
	v.RET()
}

// limbOfD is where d and e lie apart.
func limbOfD(j int) Mem { return scratch(modulusAt + 8*j + 4) }

// splitInPairs is split in 128 bits, where K2 marks the lane of g and that of e.
func (v *inversion) splitInPairs() {
	start := 8 * layout("START")
	a, b, t, u, second, mask := RSI, RDX, X0, X1, K2, word(mask52)
	v.MOVL(I32(2), EAX)
	v.KMOVW(EAX, second)
	v.KMOVW(EAX, lanesGE)
	for j := range limbs52 {
		x := xmm(firstLimb + j)
		v.note("limb %d of 2m and 2[a], of 2·start, and of m", j)
		if j == 0 {
			v.VPSLLQ_BCST(imm8(1), at(0, b), x)
			v.VPSLLQ_BCST(imm8(1), at(0, a), second, x)
			v.VPSLLQ_BCST_Z(imm8(1), byteAt(start, b), second, t)
		} else {
			from := 52*j - 1
			low := byteAt(start+from/60*8, b)
			v.VPSRLQ_BCST(imm8(from%8), byteAt(from/8, b), x)
			v.VPSRLQ_BCST(imm8(from%8), byteAt(from/8, a), second, x)
			v.VPSRLQ_BCST_Z(imm8(from%60), low, second, t)
			if from%60+52 > 60 && from/60 < 8 {
				v.VPSLLQ_BCST_Z(imm8(60-from%60), low.Offset(8), second, u)
				v.VPORQ(u, t, t)
			}
		}
		for _, r := range []Register{x, t} {
			if v.VPANDQ_BCST(mask, r, r); j == limbs52-1 {
				v.VPORQ_BCST(v.bias, r, r)
			}
		}
		v.VMOVDQU64(t, limbOfD(j))
		byteOfM := min(52*j/8, 64) // not into the tenth word
		v.VPSRLQ_BCST(imm8(52*j-8*byteOfM), byteAt(byteOfM, b), t)
		v.VMOVDQU64(t, scratch(modulusAt+8*j+2))
	}
	v.note("−1/m is the tenth word of m")
	v.VPBROADCASTQ(at(9, b), t)
	v.VMOVDQU64(t, scratch(inverseAt+2))
}

// join sets [d] = (±d + t·m)/64 modulo m, by the sign of f, with the t in [32, 96) that makes the division exact. f is
// ±1, or d is 0 since [a] is. start is 64·scale, as for fastp_inverse. The sum lies in (2m, 125m), so one reduction is
// enough, and below 2^576, so nine words hold it, and what they carry out is dropped.
func (v *inversion) join() {
	for j := range limbs52 * oneIf(v.size == 4) {
		v.VMOVDQU64(y(firstLimb+j), scratch(modulusAt+8*j))
	}
	sign, keptD, m, t := RAX, X1, RDI, RDX
	v.VMOVQ(RDI, keptD)
	v.remark("&d waits in a register (x86.go, Zen 3 and 4)")
	v.VMOVQ(xmm(firstLimb), sign)
	v.MOVQ(RDX, m)
	v.note("bit 1 of f")
	v.SHLQ(imm8(62), sign)
	v.SARQ(imm8(63), sign)
	w := []Op{RBX, RBP, RSI, R8, R9, R10, R11, R12, R13}
	v.note("d, in the words %s", named(w))
	for k, r := range w {
		for j := 64 * k / 52; j < limbs52 && 52*j < 64*k+64; j++ {
			limb := scratch(modulusAt + 8*j + laneD)
			if v.size == 2 {
				limb = limbOfD(j)
			}
			if 52*j > 64*k {
				v.MOVQ(limb, RCX)
				v.SHLQ(imm8(52*j-64*k), RCX)
				v.ORQ(RCX, r)
				continue
			}
			v.MOVQ(limb, r)
			if 52*j < 64*k {
				v.SHRQ(imm8(64*k-52*j), r)
			}
		}
	}
	v.SUBQ(word(bias51<<(52*(limbs52-1)-64*8)), w[8])
	v.remark("the bias of the top limb")
	v.note("±d")
	for _, r := range w {
		v.XORQ(sign, r)
	}
	v.NEGQ(sign) // sets the carry that completes a negation
	for _, r := range w {
		v.ADCQ(imm8(0), r)
	}
	v.note("plus t·m, over 64")
	v.MOVQ(w[0], t)
	v.IMULQ(at(9, m), t)
	v.SUBL(imm8(v.least), t.As32())
	v.ANDL(imm8(63), t.As32())
	v.ADDL(imm8(v.least), t.As32())
	v.XORL(EAX, EAX)
	for k, r := range w {
		v.MULXQ(at(k, m), RAX, RCX)
		v.ADCXQ(RAX, r)
		if k < 8 {
			v.ADOXQ(RCX, w[k+1])
		}
	}
	for k, r := range w {
		if k < 8 {
			v.SHRQ(imm8(6), w[k+1], r)
		} else {
			v.SHRQ(imm8(6), r)
		}
		v.MOVQ(r, scratch(k))
	}
	v.MOVQ(m, RDX)
	v.VMOVQ(keptD, RDI)
	v.LEAQ(scratch(0), R8)
	v.note("reduce's a")
	v.MOVQ(R8, RSI)
	v.JMP(unitAt("reduce"))
}

// invert128 is invert52 in 128 bits.
func invert128(f *file) {
	f.line("#ifndef FASTP_NO_IFMA")
	lanes = 2
	v := newInversion(f)
	f.begin("invert128", "As invert52, in 128 bits: f and g in X5 to X15, d and e in memory.")
	v.single()
	lanes = 4
	f.line("#endif")
}

func newInversion(f *file) *inversion {
	v := &inversion{file: f, shape52: numbers52, a: R8, g: R9, h: R11, y: R10, negated: R13, odd: R12, rest: RAX, one: RBP, ones: RBX,
		scaled: z(0), ratio: z(1), uq0: z(2), vr0: z(3), last: z(4), bias: word(bias51), size: lanes, n: limbs52}
	v.names = map[Op]string{z(0): "scaled", z(1): "ratio", z(2): "uq0", z(3): "vr0", z(4): "last", lastA: "lastA", lastH: "lastH",
		firstA: "firstA", firstH: "firstH", gamma52: "64·γ", scratch(inverseAt): "−1/m"}
	for j := range limbs52 {
		v.names[scratch(modulusAt+8*j)] = fmt.Sprint("limb ", j, " of m")
		v.names[z(firstLimb+j)] = fmt.Sprint("limb ", j)
	}
	return v
}

func invert52(f *file) {
	f.line("Lvectors:\n#ifndef FASTP_NO_IFMA")
	v := newInversion(f)
	f.begin("join52", "The end of invert52, for the limbs in Y5 to Y15, DI = &d and DX = &m.")
	v.join()
	f.begin("split52", "The lanes at the start of invert52, for SI = &a, DX = &m and R9 = &start. The limbs of m go to their places behind R8.")
	// K1 to K5, as split and lanesGE name them. After split, K1 and K2 hold the signs of the matrix.
	for k, mask := range []int{1 << laneF, 1 << laneG, 1<<laneG | 1<<laneE, 1 << laneE, 1<<laneD | 1<<laneE} {
		f.MOVL(imm32(mask), EAX)
		f.KMOVW(EAX, kreg(k+1))
		f.remark("the lanes of %s", []string{"f", "g", "g and e", "e", "d and e"}[k])
	}
	v.split()
	f.begin("invert52", "INVERT with IFMA, for both curves: fewer limbs would not shorten a pass. [d] = scale/[SI] mod m = [DX], for [SI] < m.",
		"It takes d and the passes of c/modulus.c from R11, and from bit 4 of CX whether [SI] is public. Changes Y0 to Y29,",
		"K1 to K7 and the scratch, and ends in reduce. Lanes 0 to 3 have f, g, d and e. A pass takes 51 divsteps on words,",
		"and applies the matrix of the pass before to the lanes. In the loop R8 is A, R9 and R11 are G and H, R10 is y, AX",
		"rest, BP 1 and BX −1; R12 and R13 hold odd and negated until step 50 and handOver. CX counts, SI runs down the stack,",
		"DI = &d and DX = &m wait. K1 and K2 have the signs of the matrix, K3 the lanes of g and e, K6 that of g if [SI] is",
		"public. The index of BZHI is secret (README, Security claims).")
	v.single()
	invertPair(f)
	invertTwo(f, v.names, "pair8", 8, 521)
	invertTwo(f, v.names, "pair4", 4, 521)
	invertTwo(f, v.names, "pair384", 4, 384)
	f.line("#endif")
}

// single is the text of one inversion.
func (v *inversion) single() {
	f, top52 := v.file, z(firstLimb+limbs52-1)
	n := ECX
	require(1<<laneG == 2, "the lane of g")
	f.SHRL(imm8(4), n)
	f.note("laneG is 1")
	f.ADDL(n, n)
	f.note("the lane of g, if the input is public")
	f.KMOVW(n, public52)
	operand(f, 16, RDI)
	f.note("(4n + 4)/3 turns for n passes of c/modulus.c: 20 or 27 whose steps count, and one for the last update")
	f.MOVL(EDI, n)
	f.SHRL(imm8(11), n)
	f.other("LEAL", Mem{Disp: 4, Index: RCX, Scale: 4}, n)
	f.note("2^17/3, rounded up")
	f.IMUL3Q(imm32(v.third), RCX, RCX)
	f.SHRQ(imm8(17), RCX)
	f.ANDL(I32(2047), EDI)
	f.LEAQ(ptr(R14).Idx(RDI, 8), RDI)
	if lanes == 2 {
		v.splitInPairs()
	} else {
		f.LEAQ(at(layout("START"), RDX), R9)
		f.label("divide")
		f.CALL(unitAt("split52"))
	}

	v.start()
	v.words(RSI, RDX)
	f.MOVL(I32(1), v.one.As32())
	f.MOVQ(I32(-1), v.ones)
	f.XORL(v.rest.As32(), v.rest.As32())
	f.MOVQ(RSP, RSI)
	f.label("pass")
	f.note("From pass to pass: scaled, ratio, uq0, vr0 and last in Y0 to Y4, the limbs of f, g, d and e in %s to %s,\n"+
		"\t * rest in AX, firstA and firstH at %s and %s. Beside an instruction stands its part of gen/invert52.go",
		z(firstLimb).Asm(), top52.Asm(), firstA.Asm(), firstH.Asm())
	v.pass()
	v.SUBQ(I32(768), RSI)
	sum := z(16)
	f.KORTESTW(public52, public52)
	f.JEQ(f.to("secret"))
	f.note("a public input: stop when g is zero")
	f.VPXORQ_BCST(v.bias, top52, sum)
	for j := 0; j < limbs52-1; j += 2 {
		f.VPTERNLOGQ(U8(0xfe), z(firstLimb+j), z(firstLimb+j+1), sum)
		f.remark("or of three")
	}
	f.VPTESTNMQ(sum, sum, public52, K7)
	f.KORTESTW(K7, K7)
	f.JNE(f.to("done"))
	f.label("secret")
	f.DECL(n)
	f.JNE(f.to("pass"))
	f.label("done")
	if lanes == 2 {
		v.join()
	} else {
		f.JMP(unitAt("join52"))
	}
}

// start sets the values that go from pass to pass.
func (v *inversion) start() {
	f, pairs := v.file, v.VBROADCASTI128
	if v.size == 8 {
		pairs = func(words, to Op) { v.VBROADCASTI64X2(words, to) }
	} else if v.size == 2 {
		pairs = v.VMOVDQU
	}
	f.note("the first update halves: it finds 2^26 and 2^25 times the unit matrix")
	first, second := uint64(1)<<v.count[0], uint64(1)<<v.count[1]
	pairs(word(1, 1), v.scaled)
	f.remark("scaled")
	pairs(word(0, 0), v.ratio)
	f.remark("ratio")
	pairs(word(first, 0), v.uq0)
	f.remark("uq0")
	pairs(word(0, first), v.vr0)
	f.remark("vr0")
	pairs(word(second, second<<v.vAt()), v.last)
	f.remark("last, which columns reads as u = r = 2^25")
}

// words begins the steps for [a] and [m].
func (v *inversion) words(a, m Register) {
	f := v.file
	f.MOVL(ptr(m), v.a.As32())
	f.MOVL(ptr(a), v.h.As32())
	f.SHLL(imm8(6), v.a.As32())
	f.SHLL(imm8(6), v.h.As32())
	f.LEAQ(ptr(v.h).Idx(v.h, 1), v.g)
	v.keepFirst(v.a, v.h)
	f.ADDQ(word(v.markerOf(0)), v.h)
	f.remark("the marker")
	f.MOVL(I32(128), v.y.As32())
}

// invertPair is two secret INVERTs in a row, of which neither writes what the other reads.
func invertPair(f *file) {
	f.begin("invertpair", "Two INVERTs at once: that in R11 and the next of the program. It goes on at pair8 if PACE has WIDE_PAIR,",
		"else at pair384 or pair4, by the limbs of c/modulus.c, which wait in R10.")
	address := func(from int, to GPPhysical) {
		operand(f, from, to)
		if from == 16 {
			f.ANDL(I32(2047), to.As32())
		}
		f.LEAQ(ptr(R14).Idx(to, 8), to)
	}
	address(16, RDI)
	f.MOVL(ECX, R10L)
	f.LEAQ(at(layout("START"), RDX), R9)
	f.note("the turns as in invert52")
	f.RORXQ(imm8(16+11), instruction, RCX)
	f.ANDL(imm8(31), ECX)
	f.other("LEAL", Mem{Disp: 4, Index: RCX, Scale: 4}, ECX)
	f.IMUL3Q(imm32(numbers52.third), RCX, RCX)
	f.SHRQ(imm8(17), RCX)
	fetch(f, ptr(pc), instruction)
	f.ADDQ(imm8(8), pc)
	address(16, RBX)
	address(32, R12)
	address(48, R13)
	f.label("width")
	f.KMOVW(K0, EAX)
	f.TESTL(imm32(layout("WIDE_PAIR")), EAX)
	f.JNE(unitAt("pair8"))
	f.CMPL(R10L, imm8(limbs60(384)))
	f.JA(unitAt("pair4"))
	f.JMP(unitAt("pair384"))
}

// limbs60 is the n that fastp_init gives INVERT; it tells the two sizes apart.
func limbs60(size int) int { return (size+6)/60 + 1 }

// limbsFor is the count of limbs of 52 bits.
var limbsFor = func(size int) int { return size/52 + 1 }

// endsAt is where a pair keeps the addresses for its end, and startAt where divide puts a start.
const endsAt, startAt = modulusAt + 8*limbs52, modulusAt + 8*limbs52 + 4

// invertTwo writes two secret inversions. Their steps wait for each other's results no more than for their own, and one
// instruction serves the lanes of both. AMD's cores take it in 512 bits, which would lower the clock of Intel's. In 256
// bits the count of instructions sets the time, so P-384 has a text with fewer limbs.
func invertTwo(f *file, names map[Op]string, name string, size, most int) {
	f.begin(name, fmt.Sprintf("Two inversions in %d bits, for moduli of up to %d bits, of CX ≥ 2 turns: for DI = &d, SI = &a, DX = &m and R9 = &start, and for BX = &d',", 64*size, most),
		"R12 = &a' and R13 = &m'. In the loop A, G, H, y and negated are R8, R9, R11, R10 and R13, and AX, DX, SI, DI and R15.",
		"R15 waits in K7. CX is −96 for each pass to go. The last turn has no steps, and stands behind the loop.")
	shared := inversion{file: f, shape52: numbers52, odd: R12, one: RBP, ones: RBX, names: names, size: size, n: limbsFor(most), bias: word(bias51)}
	shared.fits(most, shared.n)
	require(gammaAt+4 <= lastWords+behind && gammaAt+behind+2 <= inverseAt, "the places of the second")
	if size == 4 {
		shared.zero = Y31
		f.VPXORQ(Y31, Y31, Y31)
	}
	shared.scaled, shared.ratio, shared.uq0, shared.vr0, shared.last = shared.register(0), shared.register(1), shared.register(2), shared.register(3), shared.register(4)
	v, w := shared, shared
	v.a, v.g, v.h, v.y, v.negated, v.twin = R8, R9, R11, R10, R13, &w
	w.a, w.g, w.h, w.y, w.negated, w.half = RAX, RDX, RSI, RDI, pc, 1
	for i, r := range []Register{RDI, RDX, RBX, R13} {
		f.MOVQ(r, scratch(endsAt+i))
	}
	f.LEAQ(scratch(0), R8)
	f.CALL(unitAt("split52"))
	for j := range limbs52 {
		f.VMOVDQA64(y(firstLimb+j), y(16+j))
	}
	f.MOVQ(RSI, RBP)
	f.MOVQ(RDX, RBX)
	f.MOVQ(R12, RSI)
	f.MOVQ(R13, RDX)
	f.LEAQ(at(layout("START"), RDX), R9)
	f.LEAQ(scratch(4), R8)
	f.CALL(unitAt("split52"))
	halves := func(high int, second, first Op, to Register) { f.VSHUFI64X2(imm8(3*high), second, first, to) }
	for j := range v.n + 1 {
		first, second, place := y(16+j), y(firstLimb+j), modulusAt+8*j
		if j == v.n-1 && v.n < limbs52 {
			f.note("the top limb; those above are zero")
			f.VPORQ_BCST(v.bias, first, first)
			f.VPORQ_BCST(v.bias, second, second)
		}
		switch {
		case v.apart():
			if j == v.n {
				place = inverseAt
			}
			f.VMOVDQU(scratch(place), Y0)
			halves(1, scratch(place+4), Y0, Y0)
			f.VMOVDQU(Y0, scratch(place))
			if j < v.n {
				halves(1, second, first, Y0)
				f.VMOVDQU(Y0, limbOfD(j))
				halves(0, second, first, second)
			}
		case j < v.n:
			f.VINSERTI64X4(imm8(1), second, zmm(16+j), zmm(firstLimb+j))
		}
	}
	f.DECL(ECX)
	f.IMUL3Q(I32(-96), RCX, RCX)
	for k, mask := range []int{5, 10, 15} {
		f.MOVL(imm32(mask<<(size/2)&(1<<size-1)), EAX)
		f.KMOVW(EAX, kreg(4+k))
	}
	f.KMOVQ(pc, K7)
	v.start()
	v.words(RBP, RBX)
	w.words(RSI, RDX)
	f.MOVL(I32(1), v.one.As32())
	f.MOVQ(I32(-1), v.ones)
	f.VPXORQ(pairRest, pairRest, pairRest)
	f.onLine("pass")
	v.pass()
	f.ADDQ(imm8(96), RCX)
	f.JNE(f.to("pass"))
	f.KMOVQ(K7, pc)
	matrix := v.matrix()
	v.above = nil
	_, update := v.update(v.apart())
	v.allocate(append(matrix, update...))
	if v.apart() {
		f.note("f is not updated: A began the steps that would follow, so it has the low bits of the f that this matrix gives")
		f.SHRQ(imm8(6), v.a)
		f.SHRQ(imm8(6), w.a)
		f.VMOVQ(v.a, xmm(firstLimb))
		f.VMOVQ(w.a, X16)
	}
	if v.n < limbs52 {
		f.note("in all limbs")
		top, sign := Y0, Y1
		f.VMOVDQU(limbOfD(v.n-1), top)
		f.VPSUBQ_BCST(v.bias, top, top)
		f.VPSRAQ(imm8(63), top, sign)
		f.VPANDQ_BCST(word(mask52), top, top)
		f.VMOVDQU(top, limbOfD(v.n-1))
		f.VPADDQ_BCST(v.bias, sign, top)
		f.VMOVDQU(top, limbOfD(limbs52-1))
		f.VPANDQ_BCST(word(mask52), sign, sign)
		for j := v.n; j < limbs52-1; j++ {
			f.VMOVDQU(sign, limbOfD(j))
		}
	}
	f.note("join52 reads lane 0 of limb 0 and lane 2 of all; the second inversion waits from Y16 on")
	for j := range limbs52 {
		switch {
		case !v.apart():
			f.VEXTRACTI64X4(imm8(1), zmm(firstLimb+j), y(16+j))
		case j == 0:
			f.VSHUFI64X2(imm8(2), limbOfD(0), Y16, Y16)
			halves(0, limbOfD(0), y(firstLimb), y(firstLimb))
		default:
			f.VMOVDQU64(limbOfD(j), y(16+j))
			f.VBROADCASTI128(limbOfD(j), y(firstLimb+j))
		}
	}
	for i := range 2 {
		fetch(f, scratch(endsAt+2*i), RDI)
		fetch(f, scratch(endsAt+2*i+1), RDX)
		if i == 0 {
			f.CALL(unitAt("join52"))
			for j := range limbs52 {
				f.VMOVDQA64(y(16+j), y(firstLimb+j))
			}
		}
	}
	f.JMP(unitAt("join52"))
}

// divide is DIVIDE and PAIR: an inversion modulo p whose start is 64·[b], since join divides by 64. With q the bits of
// 64·[b] from the size of p on, q < 64, and 64·[b] − q·p is the bits below plus q·(2^size − p): less than 2p.
func divide(f *file, p *big.Int) {
	size := p.BitLen()
	name, words := fmt.Sprint("ifma", size), (size+63)/64
	f.begin(name+"divide", "DIVIDE if BX is 0, else PAIR.")
	f.MOVL(EBX, ECX)
	w, q := []GPPhysical{RAX, RBX, RBP, R8, R9, R10, R11, R12, R13}, RDX
	f.VMOVQ(RDX, X1)
	for k, r := range w[:words] {
		f.MOVQ(at(k, RDX), r)
	}
	require(size%64 == 0 || size%64+6 <= 64, "64 times the dividend fits its words")
	f.MOVQ(w[words-1], q)
	f.SHRQ(imm8((size-6)%64), q)
	for k := words - 1; k > 0; k-- {
		f.SHLQ(imm8(6), w[k-1], w[k])
	}
	f.SHLQ(imm8(6), w[0])
	if size%64 > 0 {
		f.ANDL(imm32(1<<(size%64)-1), w[words-1].As32())
	}
	f.note("plus q·(2^%d − p)", size)
	rest := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(size)), p).Bits()
	clear32(f, w[words:]...)
	if len(rest) == 1 && rest[0] == 1 {
		f.ORQ(q, w[0])
		f.remark("six bits into six zeros")
	} else {
		low, high := w[7], w[8]
		for k, r := range w[:7] {
			if k < len(rest) {
				f.MULXQ(word(uint64(rest[k])), low, high)
				f.ADCXQ(low, r)
				f.ADOXQ(high, w[k+1])
				continue
			}
			if k == len(rest) {
				f.MOVL(I32(0), low.As32())
				f.MOVL(I32(0), high.As32())
			} else {
				f.ADOXQ(low, r)
			}
			f.ADCXQ(low, r)
		}
	}
	f.note("in limbs of 60 bits")
	for k := 8; k >= 0; k-- {
		if k > 0 {
			f.SHLQ(imm8(4*k), w[k-1], w[k])
		}
		if k < 8 {
			f.ANDQ(word(1<<60-1), w[k])
		}
		f.MOVQ(w[k], scratch(startAt+k))
	}
	f.VMOVQ(X1, R12)
	f.LEAQ(byteAt(slot*layout("P"), R14), RDX)
	f.LEAQ(scratch(startAt), R9)
	f.LEAQ(scratch(0), R8)
	f.TESTL(ECX, ECX)
	f.MOVL(imm32(numbers52.updates(passes(size))), ECX)
	f.JNE(f.to("pair"))
	clear32(f, RAX)
	f.KMOVW(EAX, public52)
	f.JMP(unitAt("invert52_divide"))
	f.label("pair")
	f.LEAQ(byteAt(slot, RDI), RBX)
	f.ADDQ(imm8(slot), R12)
	f.LEAQ(byteAt(slot*layout("N"), R14), R13)
	f.MOVL(imm32(limbs60(size)), R10L)
	f.JMP(unitAt("invertpair_width"))

	f.begin(name+"ask", "ASK: for the code of DIVIDE if CX is 1, else of PAIR. Zen 5 drops requests that stop at the second cache.")
	lines := func(from, to string) { ahead(f, from, f.PREFETCHT0, unitAt(from), unitAt(to)) }
	lines("join52", "invert52")
	f.DECL(ECX)
	f.JNE(f.to("pair"))
	lines("invert52", "invertpair")
	f.RET()
	f.label("pair")
	f.KMOVW(K0, ECX)
	f.TESTL(imm32(layout("WIDE_PAIR")), ECX)
	f.JEQ(f.to("narrow"))
	lines("invertpair", "pair4")
	f.RET()
	f.label("narrow")
	if size == 384 {
		lines("pair384", "invert128")
	} else {
		lines("pair4", "pair384")
	}
	f.RET()
}
