package main

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A follower runs the text of a product or a sum of the fields avx2 on one lane, with the limbs a[i] at SI and b[j] at DX
// as unknowns. Sums may wrap, and products that cancel are seen to cancel. It stops the generator where an instruction
// reads a number that may not fit: a factor or a limb 32 bits with a sign, a column 64 bits without. It bounds ranges
// only, and only in MUL, MULBY, ADD and SUB (limbs in avx2.go adds up those of the factors in rounds). That the results are
// right modulo p is left to tests/field_test.c and the proofs.
type follower struct {
	a, b   [one + 1]extent
	words  map[string]halves // by register or address
	bx     int               // 0 for MULBY, 1 for a square
	tested bool              // the flags are those of BX
	target string            // the label of a jump that has been taken
}

// A quantity is the sum of times[i][j]·a[i]·b[j] and a number in rest, where a[one] = b[one] = 1.
type quantity struct {
	times [one + 1][one + 1]int64
	rest  extent
}

const one = 20 // the index behind the limbs of the longer field

// halves has what a word and its halves are congruent to, or nil. A cut word has lost bits on purpose, in a shift up.
type halves struct {
	word, low, high *quantity
	cut             bool
}

func known(x int64) *quantity { return &quantity{rest: between(x, x)} }

// plus is x + n·y.
func (x *quantity) plus(n int64, y *quantity) *quantity {
	if x == nil || y == nil {
		return nil
	}
	sum := &quantity{rest: x.rest.plus(y.rest.times(between(n, n)))}
	for i := range x.times {
		for j := range x.times {
			sum.times[i][j] = x.times[i][j] + n*y.times[i][j]
		}
	}
	return sum
}

// within returns the extent of x, which has to lie in r.
func (m *follower) within(x *quantity, r extent, what string) extent {
	require(x != nil, what)
	sum := x.rest
	for i := range x.times {
		for j, n := range x.times[i] {
			if n != 0 {
				sum = sum.plus(m.a[i].times(m.b[j]).times(between(n, n)))
			}
		}
	}
	require(sum.lo.Cmp(r.lo) >= 0 && sum.hi.Cmp(r.hi) <= 0, what)
	return sum
}

// fixed is the value of a constant.
func (x *quantity) fixed() int64 {
	require(x != nil && x.rest.lo.Cmp(x.rest.hi) == 0 && x.times == known(0).times, "not a constant")
	return x.rest.lo.Int64()
}

// bilinear multiplies a sum of limbs of a by one of limbs of b.
func bilinear(x, y *quantity) *quantity {
	if x.times[one] != known(0).times[one] {
		x, y = y, x
	}
	p, xRest, yRest := known(0), *x, *y
	for i := range one {
		for j := range one {
			p.times[i][j] = x.times[i][one] * y.times[one][j]
		}
		xRest.times[i][one], yRest.times[one][i] = 0, 0
	}
	require(xRest.fixed() == 0 && yRest.fixed() == 0, "not limbs of a times limbs of b")
	return p
}

func (m *follower) read(operand Op) halves {
	switch x := operand.(type) {
	case I8:
		return m.read(U8(x))
	case U8:
		return halves{low: known(int64(x)), high: known(int64(x))}
	case Mem:
		if x.Symbol == constantsAt {
			c := constants[x.Disp/8]
			whole := new(big.Int).SetUint64(c)
			return halves{word: &quantity{rest: extent{whole, whole}}, low: known(int64(int32(c))), high: known(int64(int32(c >> 32)))}
		}
	}
	w, ok := m.words[operand.Asm()]
	require(ok, "read before it is written: "+operand.Asm())
	return w
}

// apartFromOthers says whether x is a whole vector, which overlaps no other name, or a number.
func apartFromOthers(x Op, broadcast bool) bool {
	if m, ok := x.(Mem); ok {
		if m.Symbol.Name != "" {
			return broadcast
		}
		return m.Index == nil && m.Disp%32 == 0 && (m.Base == RSI || m.Base == RDX || m.Base == R14)
	}
	return IsYMM(x) || IsIMM8(x)
}

// run follows one instruction.
func (m *follower) run(i *ir.Instruction) {
	operands, last := i.Operands, len(i.Operands)-1
	switch {
	case i.Opcode == "TESTQ" && operands[0] == RBX && operands[1] == RBX:
		m.tested = true
		return
	case i.Opcode == "JMP" || i.Opcode == "JEQ" && m.tested:
		if i.Opcode == "JMP" || m.bx == 0 {
			m.target = operands[0].Asm()
		}
		return
	case i.Opcode == "CALL" && strings.HasSuffix(operands[0].Asm(), "put"): // changes the flags, Y11 and Y12
		m.tested = false
		delete(m.words, "Y11")
		delete(m.words, "Y12")
		return
	case i.Opcode[0] != 'V':
		panic("not followed: " + i.Opcode)
	}
	if i.Opcode == "VPXOR" && operands[0].Asm() == operands[1].Asm() { // on Xn it clears Yn
		m.words[operands[last].(VecPhysical).AsY().Asm()] = halves{word: known(0), low: known(0), high: known(0)}
		return
	}
	for _, x := range operands {
		require(apartFromOthers(x, i.Opcode == "VPBROADCASTQ"), "a part of a vector: "+x.Asm())
	}
	x, y := m.read(operands[0]), m.read(operands[last-1])
	each := func(half func(x, y *quantity) *quantity) halves {
		return halves{low: half(x.low, y.low), high: half(x.high, y.high)}
	}
	whole := func(w *quantity) halves { return halves{word: w, low: w} }
	signed, unsigned := between(-1<<31, 1<<31-1), extent{new(big.Int), new(big.Int).SetUint64(1<<64 - 1)}
	var to halves
	switch i.OpcodeWithSuffixes() {
	case "VMOVDQU", "VPBROADCASTQ":
		to = x
	case "VMOVSHDUP":
		to = halves{low: x.high, high: x.high}
	case "VPSHUFD":
		to = map[int64]halves{swapHalves: {low: y.high, high: y.low}, lowUp: {low: y.low, high: y.low}}[x.low.fixed()]
	case "VPBLENDD":
		require(x.low.fixed() == 0xaa, i.Opcode)
		to = halves{low: y.low, high: m.read(operands[1]).high}
	case "VPADDD":
		to = each(func(x, y *quantity) *quantity { return y.plus(1, x) })
	case "VPSUBD":
		to = each(func(x, y *quantity) *quantity { return y.plus(-1, x) })
	case "VPSIGND":
		to = each(func(x, y *quantity) *quantity { return known(0).plus(min(max(x.fixed(), -1), 1), y) })
	case "VPSLLD", "VPSLLVD":
		to = each(func(x, y *quantity) *quantity { return known(0).plus(1<<x.fixed(), y) })
	case "VPSRAD", "VPSRAVD":
		to = each(func(x, y *quantity) *quantity {
			return &quantity{rest: m.within(y, signed, "a limb leaves 32 bits").down(int(x.fixed()))}
		})
	case "VPAND":
		to = each(func(x, _ *quantity) *quantity {
			require(x.fixed() >= 0, i.Opcode)
			return &quantity{rest: between(0, x.fixed())}
		})
	case "VPMULDQ":
		m.within(x.low, signed, "a factor leaves 32 bits")
		m.within(y.low, signed, "a factor leaves 32 bits")
		if m.bx == 1 { // a square: the second factor counts as b, and a[i]·b[j] is a[j]·b[i]
			other := known(0)
			for i := range one {
				other.times[one][i] = y.low.times[i][one]
			}
			other.rest = y.low.rest
			p := bilinear(x.low, other)
			for i := range one {
				for j := range i {
					p.times[j][i], p.times[i][j] = p.times[j][i]+p.times[i][j], 0
				}
			}
			to = whole(p)
			break
		}
		to = whole(bilinear(x.low, y.low))
	case "VPADDQ":
		to = whole(y.word.plus(1, x.word))
	case "VPSUBQ":
		to = whole(y.word.plus(-1, x.word))
	case "VPSLLQ":
		if n := x.low.fixed(); n < 32 {
			to = whole(known(0).plus(1<<n, y.word))
		} else if to = (halves{low: known(0), cut: true}); n == 32 {
			to.high = y.low
		}
	case "VPSRLQ":
		if n := int(x.low.fixed()); y.cut {
			to = whole(&quantity{rest: unsigned.down(n)})
		} else if y.word == nil && n == 32 {
			to.low = y.high
		} else {
			to = whole(&quantity{rest: m.within(y.word, unsigned, "a column leaves 64 bits").down(n)})
		}
		if to.word == nil || to.word.rest.hi.BitLen() <= 32 {
			to.high = known(0)
		}
	default:
		panic("not followed: " + i.OpcodeWithSuffixes())
	}
	m.words[operands[last].Asm()] = to
}

// follow runs what text writes. Jumps go forward, to a label that f has written since.
func (m *follower) follow(text func(*file)) {
	f := x86File()
	arrived := func() bool {
		if strings.Contains("\n"+f.written.String(), "\n"+m.target+":\n") {
			m.target = ""
		}
		f.written.Reset()
		return m.target == ""
	}
	f.follow = func(i *ir.Instruction) {
		if arrived() {
			m.run(i)
		}
	}
	text(f)
	f.flush()
	require(arrived(), "a jump out of the text")
}

// follower starts from limbs in these ranges at SI and DX.
func (v avx2Field) follower(a, b interval) *follower {
	m := &follower{words: map[string]halves{}}
	m.a[one], m.b[one] = between(1, 1), between(1, 1)
	for k := range 2 * v.planes {
		m.a[k], m.b[k] = v.limb(k, a), v.limb(k, b)
	}
	for j := range v.planes {
		limbs := [4]*quantity{known(0), known(0), known(0), known(0)}
		limbs[0].times[j][one], limbs[1].times[j+v.planes][one] = 1, 1
		limbs[2].times[one][j], limbs[3].times[one][j+v.planes] = 1, 1
		m.words[plane(RSI, j).Asm()] = halves{low: limbs[0], high: limbs[1]}
		m.words[plane(RDX, j).Asm()] = halves{low: limbs[2], high: limbs[3]}
	}
	return m
}

// follow stops the generator unless text takes such limbs, and leaves fresh ones from Y0 on.
func (v avx2Field) follow(a, b interval, bx int, text func(*file)) {
	m := v.follower(a, b)
	m.bx = bx
	m.follow(text)
	for j := range v.planes {
		for half, x := range []*quantity{m.read(y(j)).low, m.read(y(j)).high} {
			k := j + half*v.planes
			m.within(x, v.limb(k, v.fresh), fmt.Sprint("limb ", k, " is not fresh"))
		}
	}
}
