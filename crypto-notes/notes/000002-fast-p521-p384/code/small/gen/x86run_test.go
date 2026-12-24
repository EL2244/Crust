package main

import (
	"crypto/elliptic"
	"encoding/binary"
	"fmt"
	"maps"
	"math/big"
	"math/bits"
	"math/rand"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// noise has a fixed seed, so that a failure repeats.
var noise = rand.New(rand.NewSource(1))

// An x86 runs the instructions of a unit as gen writes them, before gnu. Flags that an instruction spoils are made random.
type x86 struct {
	text           []*ir.Instruction // and labels
	unit           string
	reg            map[string]uint64
	vec            [32][4]uint64
	mem            []byte         // the memory from atR14 on, then the constants
	data           map[string]int // the places of tables, behind these
	cf, zf, sf, of bool
	stop           bool   // set by look
	lower          int    // bytes by which a routine's stack begins lower
	dirt           int64  // the seed for what lies on the stack
	stack          bool   // SP points into mem
	trace          uint64 // a sum over the places of instructions and of what they touch
	values         uint64 // a sum over what registers get
}

const atR14, constantsFrom, wideFrom = 1 << 10, 1 << 16, 1 << 17

// newX86 takes the text of some units, and runs the last unless one is named.
func newX86(unit func(*file), named ...string) *x86 {
	c, f := &x86{reg: map[string]uint64{}}, x86File()
	var ops []*ir.Instruction
	f.follow = func(i *ir.Instruction) { // an empty line keeps its place among the labels
		ops = append(ops, i)
		f.line("")
	}
	unit(f)
	lines := strings.Split(strings.ReplaceAll(f.String(), "\n\n/* ", "/* "), "\n")
	f.unit = append(named, f.unit)[0]
	c.unit, c.mem, c.data = "L"+f.unit+"_", make([]byte, wideFrom+8*len(wideConstants)+32), map[string]int{}
	for _, line := range lines[:len(lines)-1] {
		if line == "" {
			c.text, ops = append(c.text, ops[0]), ops[1:]
		} else if label, ok := strings.CutSuffix(line, ":"); ok && line[0] == 'L' {
			c.text = append(c.text, &ir.Instruction{Opcode: "label", Operands: []Op{LabelRef(label)}})
			c.data[label] = len(c.mem)
		} else if words, ok := strings.CutPrefix(line, "\t.quad "); ok {
			for _, w := range strings.Split(words, ", ") {
				x, err := strconv.ParseUint(w, 0, 64)
				require(err == nil, line)
				c.mem = binary.LittleEndian.AppendUint64(c.mem, x)
			}
		}
	}
	require(len(ops) == 0, "instructions are left")
	c.mem = append(c.mem, make([]byte, 32)...)
	for i, x := range wideConstants {
		c.put(wideFrom+8*i, x)
	}
	for i, x := range constants {
		c.put(constantsFrom+8*i, x)
	}
	return c
}

func (c *x86) put(at int, x uint64) { binary.LittleEndian.PutUint64(c.mem[at:], x) }
func (c *x86) at(at int) uint64     { return binary.LittleEndian.Uint64(c.mem[at:]) }

var names64 = strings.Fields("AX CX DX BX SP BP SI DI R8 R9 R10 R11 R12 R13 R14 R15")

// name is the same for all widths of a general register.
func name(r Register) string {
	if r, ok := r.(GPPhysical); ok {
		return names64[r.PhysicalIndex()]
	}
	return r.Asm()
}

func (c *x86) address(m Mem) int {
	if m.Symbol.Name == "Lwide" {
		return wideFrom + m.Disp
	} else if m.Symbol == constantsAt {
		return constantsFrom + m.Disp
	} else if m.Symbol.Name != "" {
		require(c.data[m.Symbol.Name] > 0, m.Asm())
		return c.data[m.Symbol.Name] + m.Disp
	}
	at := m.Disp
	if m.Base != nil {
		at += int(c.reg[name(m.Base)])
	}
	if m.Index != nil {
		at += int(c.reg[name(m.Index)]) * int(m.Scale)
	}
	c.trace = c.trace*1000003 + uint64(at)
	return at
}

func isVector(a Op) bool { return IsRegisterKind(a, KindVector) }

// lanes reads an operand. A number, a general register and a broadcast word fill all lanes.
func (c *x86) lanes(a Op, spread bool) [4]uint64 {
	w := uint64(0)
	switch x := a.(type) {
	case I8:
		w = uint64(uint8(x))
	case U8:
		w = uint64(x)
	case I32:
		w = uint64(x)
	case U32:
		w = uint64(x)
	case U64:
		w = uint64(x)
	case Register:
		if isVector(x) {
			return c.vec[x.(Physical).PhysicalIndex()]
		}
		w = c.reg[name(x)]
	case Mem:
		at := c.address(x)
		if w = c.at(at); !spread {
			return [4]uint64{w, c.at(at + 8), c.at(at + 16), c.at(at + 24)}
		}
	}
	return [4]uint64{w, w, w, w}
}

// set writes the first n lanes of x. A vector register loses the others.
func (c *x86) set(a Op, x [4]uint64, n int) {
	for _, w := range x[:n] {
		c.values = c.values*1000003 + w
	}
	if m, ok := a.(Mem); ok {
		for l := range n {
			c.put(c.address(m)+8*l, x[l])
		}
	} else if clear(x[n:]); isVector(a) {
		c.vec[a.(Physical).PhysicalIndex()] = x
	} else {
		c.reg[name(a.(Register))] = x[0]
	}
}

// run goes through the unit up to its jump to another, and calls look at each label.
func (c *x86) run(look func(label string)) {
	places := map[Op]int{}
	find := func(label Op) int {
		return slices.IndexFunc(c.text, func(i *ir.Instruction) bool { return i.Opcode == "label" && i.Operands[0] == label })
	}
	place := func(label Op) int {
		if _, found := places[label]; !found {
			places[label] = find(label)
		}
		return places[label]
	}
	var back []int
	for pc := place(LabelRef(strings.TrimSuffix(c.unit, "_"))) + 1; ; pc++ {
		op, args := c.text[pc].OpcodeWithSuffixes(), c.text[pc].Operands
		if c.trace = c.trace*1000003 + uint64(pc); op == "RET" && len(back) == 0 {
			return
		} else if op == "RET" {
			pc, back = back[len(back)-1], back[:len(back)-1]
			require(!c.stack || c.at(int(c.reg["SP"])) == uint64(pc), "the return address has changed")
			c.reg["SP"] += 8
			continue
		}
		label, inside := "", op == "JMP" && place(args[0]) >= 0
		if op == "CALL" || op == "label" {
			label, _ = strings.CutPrefix(args[0].Asm(), c.unit)
		}
		switch {
		case op == "CALL":
			if c.reg["SP"] -= 8; c.stack {
				c.put(int(c.reg["SP"]), uint64(pc))
			}
			back, pc = append(back, pc), place(args[0])
			look(label)
		case op == "label":
			if look(label); c.stop {
				c.stop = false
				return
			}
		case op == "JMP" && !inside:
			return
		case op[0] == 'J':
			taken, known := map[string]bool{"JMP": true, "JEQ": c.zf, "JNE": !c.zf, "JS": c.sf, "JB": c.cf, "JA": !c.cf && !c.zf}[op]
			if !known {
				panic("not run: " + op)
			} else if taken {
				pc = place(args[0]) - 1
			}
		case op[0] == 'V':
			c.vector(op, args)
		case op == "STC":
			c.cf = true
		case op != "PREFETCHW" && op != "ENDBR64":
			c.scalar(op, args)
		}
	}
}

func bit(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func (c *x86) scalar(op string, args []Op) {
	name, last := op[:len(op)-1], args[len(args)-1]
	size := map[byte]int{'B': 8, 'W': 16, 'L': 32}[op[len(op)-1]]
	if size == 0 || strings.HasPrefix(op, "CMOV") {
		size = 64
	}
	get := func(i int) uint64 { return c.lanes(args[i], true)[0] << (64 - size) >> (64 - size) }
	put := func(x uint64) {
		if m, ok := last.(Mem); ok && size < 64 {
			x = x&(1<<size-1) | c.at(c.address(m))&^(1<<size-1)
			c.put(c.address(m), x)
			return
		}
		c.set(last, [4]uint64{x << (64 - size) >> (64 - size)}, 1)
	}
	result := func(x uint64) uint64 { // sets the flags of zero and sign
		c.zf, c.sf = x<<(64-size) == 0, x>>(size-1)&1 == 1
		return x
	}
	add := func(x, y, carry uint64) uint64 { // at the top of a word, so that bits.Add64 finds the carry
		top, out := bits.Add64(x<<(64-size)|(1<<(64-size)-1)*carry, y<<(64-size), carry)
		c.cf, c.of = out == 1, (x^y)>>(size-1)&1 == 0 && (x<<(64-size)^top)>>63 == 1
		return result(top >> (64 - size))
	}
	sub := func(x, y, borrow uint64) uint64 {
		z := add(x, ^y, 1-borrow)
		c.cf = !c.cf
		return z
	}
	spoil := func(x uint64) {
		put(x)
		c.cf, c.zf, c.sf, c.of = noise.Intn(2) == 0, noise.Intn(2) == 0, noise.Intn(2) == 0, noise.Intn(2) == 0
	}
	switch name {
	case "CMOVQC", "CMOVQL":
		if taken, known := map[string]bool{"CMOVQCC": !c.cf, "CMOVQCS": c.cf, "CMOVQLT": c.sf != c.of}[op]; !known {
			panic("not run: " + op)
		} else if taken {
			put(get(0))
		}
	case "MOV", "KMOV":
		put(get(0))
	case "MOVBLZ":
		put(get(0) & 0xff)
	case "MOVWLZ":
		put(get(0) & 0xffff)
	case "MOVBQS":
		put(uint64(int8(get(0))))
	case "LEA":
		trace := c.trace // nothing is touched
		put(uint64(c.address(args[0].(Mem))))
		c.trace = trace
	case "ADD", "ADC":
		put(add(get(1), get(0), bit(c.cf && name == "ADC")))
	case "SUB", "SBB":
		put(sub(get(1), get(0), bit(c.cf && name == "SBB")))
	case "CMP":
		sub(get(0), get(1), 0)
	case "NEG":
		put(sub(0, get(0), 0))
	case "NOT":
		put(^get(0))
	case "DEC", "INC":
		carry := c.cf
		put(sub(get(0), 1-2*bit(name == "INC"), 0))
		c.cf = carry
	case "ADCX", "ADOX":
		flag := []*bool{&c.cf, &c.of}[oneIf(name == "ADOX")]
		sum, out := bits.Add64(get(1), get(0), bit(*flag))
		*flag = out == 1
		put(sum)
	case "AND", "OR", "XOR", "TEST", "KORTEST":
		x, y := get(0), get(1)
		z := result([]uint64{x & y, x | y, x ^ y}[oneIf(strings.Contains(name, "OR"))+oneIf(name == "XOR")])
		if c.cf, c.of = false, false; !strings.HasSuffix(name, "TEST") {
			put(z)
		}
	case "ANDN":
		spoil(get(0) &^ get(1))
		c.cf = false
	case "BZHI":
		spoil(get(1) & (1<<(get(0)&255) - 1))
	case "BTS":
		spoil(get(1) | 1<<get(0))
	case "IMUL", "IMUL3":
		if len(args) == 1 {
			a, b := c.reg["AX"], get(0)
			high, low := bits.Mul64(a, b)
			c.reg["AX"], c.reg["DX"] = low, high-a>>63*b-b>>63*a
			c.cf, c.zf, c.sf, c.of = noise.Intn(2) == 0, noise.Intn(2) == 0, noise.Intn(2) == 0, noise.Intn(2) == 0
			break
		}
		spoil(get(0) * get(1))
	case "SHL": // likewise
		spoil(get(len(args)-1)<<get(0) | get(1)>>(64-get(0))*uint64(len(args)-2))
	case "SHR": // with three operands, bits come in from the second
		spoil(get(len(args)-1)>>get(0) | get(1)<<(64-get(0))*uint64(len(args)-2))
	case "SAR":
		spoil(uint64(int64(get(1)) >> get(0)))
	case "SARX":
		put(uint64(int64(get(1)) >> (get(0) & 63)))
	case "SHRX":
		put(get(1) >> (get(0) & 63))
	case "SHLX":
		put(get(1) << (get(0) & 63))
	case "RORX":
		put(get(1)>>get(0) | get(1)<<(uint64(size)-get(0)))
	case "MULX":
		high, low := bits.Mul64(c.reg["DX"], get(0))
		c.set(args[1], [4]uint64{low}, 1)
		put(high)
	default:
		panic("not run: " + op)
	}
}

// moreVector has further instructions: lane l of the result, of which n lanes are written.
var moreVector = map[string]func(l uint64, x, y, z, old [4]uint64, n *int) uint64{}

func (c *x86) vector(op string, args []Op) {
	name, suffix, _ := strings.Cut(op, ".")
	last, mask, n := args[len(args)-1], uint64(allLanes), 4
	if k := args[len(args)-2]; IsK(k) {
		mask, args = c.reg[k.Asm()], args[:len(args)-2]
	} else {
		args = args[:len(args)-1]
	}
	if IsXMM(last) || !isVector(last) && IsXMM(args[len(args)-1]) {
		n = 2
	}
	in := func(i int) [4]uint64 { return c.lanes(args[min(i, len(args)-1)], strings.HasPrefix(suffix, "BCST")) }
	x, y, z := in(0), in(1), in(2) // with an immediate x, or as y op x
	var old, out [4]uint64
	if isVector(last) {
		old = c.lanes(last, false)
	}
	if name == "VPTEST" {
		require(n == 2, op)
		c.zf, c.cf, c.sf, c.of = x[0]&old[0]|x[1]&old[1] == 0, x[0]&^old[0]|x[1]&^old[1] == 0, false, false
		return
	}
	half := func(v [4]uint64, i uint64) uint64 { return v[i/2] >> (i % 2 * 32) & (1<<32 - 1) }
	for l := range uint64(4) {
		a, b, w := y[l], x[l], &out[l]
		high, low := bits.Mul64(a&mask52, b&mask52)
		// each makes the two halves of the word, which are the halves i of the vector
		each := func(f func(i uint64) uint64) { *w = f(2*l)&(1<<32-1) | f(2*l+1)<<32 }
		signed := func(v [4]uint64, i uint64) int32 { return int32(half(v, i)) }
		bytes := func(f func(a, b uint8) uint8) {
			for i := 0; i < 64; i += 8 {
				*w |= uint64(f(uint8(a>>i), uint8(b>>i))) << i
			}
		}
		switch name {
		case "VPADDB":
			bytes(func(a, b uint8) uint8 { return a + b })
		case "VPCMPEQB":
			bytes(func(a, b uint8) uint8 { return uint8(-bit(a == b)) })
		case "VPCMPGTB":
			bytes(func(a, b uint8) uint8 { return uint8(-bit(int8(a) > int8(b))) })
		case "VPCMPEQD":
			each(func(i uint64) uint64 { return -bit(half(y, i) == half(x, i)) })
		case "VPUNPCKLBW", "VPUNPCKHBW", "VPUNPCKLWD", "VPUNPCKHWD":
			size, from := 8+8*bit(name[8] == 'W'), l&2+bit(name[7] == 'H')
			for i := uint64(0); i < 32; i += size {
				part := func(v [4]uint64) uint64 { return v[from] >> (l%2*32 + i) & (1<<size - 1) }
				*w |= (part(y) | part(x)<<size) << (2 * i)
			}
		case "VMOVHPS": // a store has one source
			if *w = []uint64{y[0], x[0]}[l%2]; len(args) == 1 {
				*w, n = x[1], 1
			}
		case "VPADDD":
			each(func(i uint64) uint64 { return half(y, i) + half(x, i) })
		case "VPSUBD":
			each(func(i uint64) uint64 { return half(y, i) - half(x, i) })
		case "VPSLLD":
			each(func(i uint64) uint64 { return half(y, i) << b })
		case "VPSRLD":
			each(func(i uint64) uint64 { return half(y, i) >> b })
		case "VPSRAD":
			each(func(i uint64) uint64 { return uint64(signed(y, i) >> b) })
		case "VPSLLVD":
			each(func(i uint64) uint64 { return half(y, i) << half(x, i) })
		case "VPSRLVD":
			each(func(i uint64) uint64 { return half(y, i) >> half(x, i) })
		case "VPSIGND":
			each(func(i uint64) uint64 { return uint64(signed(y, i) * min(max(signed(x, i), -1), 1)) })
		case "VPERMD":
			each(func(i uint64) uint64 { return half(x, half(y, i)&7) })
		case "VPBROADCASTD":
			each(func(uint64) uint64 { return half(x, 0) })
		case "VMOVSHDUP":
			each(func(i uint64) uint64 { return half(x, i|1) })
		case "VBLENDVPS":
			each(func(i uint64) uint64 { return half([2][4]uint64{z, y}[half(x, i)>>31], i) })
		case "VSHUFPS":
			each(func(i uint64) uint64 { return half([2][4]uint64{z, y}[i/2%2], i&4+b>>(i%4*2)&3) })
		case "VPUNPCKLDQ", "VPUNPCKHDQ":
			each(func(i uint64) uint64 { return half([2][4]uint64{y, x}[i%2], i&4+i%4/2+2*bit(name[7] == 'H')) })
		case "VBLENDVPD":
			*w = [2]uint64{z[l], a}[b>>63]
		case "VPSHUFB":
			for i := range uint64(8) {
				if k := b >> (8 * i) & 255; k < 128 {
					*w |= y[l&2+k>>3&1] >> (k & 7 * 8) & 255 << (8 * i)
				}
			}
		case "VSHUFPD":
			*w = [2][4]uint64{z, y}[l%2][l&2+b>>l&1]
		case "VPERM2I128":
			from := b >> (l / 2 * 4) & 3
			*w = [2][4]uint64{z, y}[from/2][from%2*2+l%2]
		case "VEXTRACTI128":
			*w = y[b*2+l%2]
		case "VPANDN":
			*w = ^a & b
		case "VPSLLVQ":
			*w = a << b
		case "VPSRLVQ":
			*w = a >> b
		case "VMOVDQU", "VMOVDQA", "VMOVDQU64", "VMOVDQA64":
			*w = b
		case "VMOVQ":
			*w, n = b, 1
		case "VPBROADCASTQ":
			*w = x[0]
		case "VBROADCASTI128":
			*w = x[l%2]
		case "VPEXTRQ":
			*w = y[b]
		case "VPINSRQ":
			*w = map[bool]uint64{true: y[0], false: z[l]}[l == b]
		case "VINSERTI128":
			*w = map[bool]uint64{true: y[l%2], false: z[l]}[l/2 == b]
		case "VSHUFI64X2":
			*w = [2][4]uint64{z, y}[l/2][b>>(l/2)&1*2+l%2]
		case "VEXTRACTI64X2":
			*w, n = y[2*b+l%2], 2
		case "VPERMQ":
			*w = y[b>>(2*l)&3]
		case "VPSHUFD":
			*w = half(y, l/2*4+b>>(l%2*4)&3) | half(y, l/2*4+b>>(l%2*4+2)&3)<<32
		case "VPBLENDD":
			take := b>>(2*l)&1*(1<<32-1) | b>>(2*l+1)&1*(1<<32-1)<<32
			*w = a&take | z[l]&^take
		case "VPUNPCKLQDQ", "VPUNPCKHQDQ":
			*w = [2][4]uint64{y, x}[l%2][l/2*2+bit(name[7] == 'H')]
		case "VPMOVQ2M":
			out[0] |= b >> 63 << l
		case "VPTESTNMQ":
			out[0] |= bit(a&b == 0) & (mask >> l) << l
		case "VPTERNLOGQ":
			require(b == 0xfe, op)
			*w = a | z[l] | old[l]
		case "VPSRLDQ":
			require(b == 8, op)
			*w = y[l|1] * bit(l%2 == 0)
		case "VPADDQ":
			*w = a + b
		case "VPSUBQ":
			*w = a - b
		case "VPAND", "VPANDQ":
			*w = a & b
		case "VPOR", "VPORQ":
			*w = a | b
		case "VPXOR", "VPXORQ":
			*w = a ^ b
		case "VPSLLQ":
			*w = a << b
		case "VPSRLQ":
			*w = a >> b
		case "VPSRAQ":
			*w = uint64(int64(a) >> b)
		case "VPMULUDQ":
			*w = uint64(uint32(a)) * uint64(uint32(b))
		case "VPMULDQ":
			*w = uint64(int64(int32(a)) * int64(int32(b)))
		case "VPMADD52LUQ":
			*w = old[l] + low&mask52
		case "VPMADD52HUQ":
			*w = old[l] + (high<<12 | low>>52)
		default:
			more, known := moreVector[name]
			require(known, "not run: "+op)
			*w = more(l, x, y, z, old, &n)
		}
		if mask>>l&1 == 0 {
			*w = old[l] * bit(!strings.HasSuffix(suffix, "Z"))
		}
	}
	c.set(last, out, n)
}

// routine runs a routine of c/routines.h on k and the point (px, py) at the scale z. It says whether the result is (x, y),
// the registers of the caller are kept, and nothing is written outside the result and the stack that the row states.
func (c *x86) routine(r routine, k, px, py, z *big.Int, look func(label string)) bool {
	curve, words, limb := elliptic.P384(), 6, 64
	if r.bits == 521 {
		curve, words, limb = elliptic.P521(), 9, 58
	}
	p := curve.Params().P
	const scalar, point, result = 2048, 2176, 2432
	top := 1<<15 + 8 - c.lower
	noise.Read(c.mem[:constantsFrom])
	for i := range words {
		c.put(scalar+8*i, new(big.Int).Rsh(k, uint(64*i)).Uint64())
		for j, x := range []*big.Int{px, py, big.NewInt(1)} {
			s := new(big.Int).Exp(z, big.NewInt([]int64{2, 3, 1}[j]), p)
			c.put(point+8*(words*j+i), s.Rsh(s.Mod(s.Mul(s, x), p), uint(limb*i)).Uint64()&(1<<limb-1))
		}
	}
	rand.New(rand.NewSource(c.dirt)).Read(c.mem[top+8-r.stack : top])
	was := slices.Clone(c.mem)
	for i := range c.vec {
		c.vec[i] = [4]uint64{noise.Uint64() ^ uint64(c.dirt/2), noise.Uint64(), noise.Uint64(), noise.Uint64()}
	}
	for _, r := range slices.Concat(kept, []GPPhysical{RAX, RCX, R8, R9, R10, R11}) {
		c.reg[name(r)] = noise.Uint64()
	}
	c.reg["SI"], c.reg["DX"], c.reg["DI"], c.reg["SP"] = scalar, point, result, uint64(top)
	before := maps.Clone(c.reg)
	c.trace, c.stack, c.unit = 0, true, "L"+r.symbol+"_"
	c.run(look)
	ok := c.reg["SP"] == uint64(top)
	for _, x := range kept { // the unit for public numbers asks for less
		ok = ok && (c.reg[name(x)] == before[name(x)] || strings.Contains(r.symbol, "open") && !slices.Contains([]GPPhysical{R12, R14, R15}, x))
	}
	for i := range c.mem { // the row counts the return address
		ok = ok && (c.mem[i] == was[i] || top+8-r.stack <= i && i < top || result <= i && i < result+24*words)
	}
	var e [3]*big.Int
	for j := range e {
		e[j] = new(big.Int)
		for i := words - 1; i >= 0; i-- {
			e[j].Add(e[j].Lsh(e[j], uint(limb)), new(big.Int).SetUint64(c.at(result+8*(words*j+i))))
		}
	}
	x, y := curve.ScalarMult(px, py, k.Bytes())
	if r.code == "BASE" {
		x, y = curve.ScalarBaseMult(k.Bytes())
	}
	zz := new(big.Int).Mul(e[2], e[2])
	zero := func(a, b *big.Int) bool { return a.Mod(a.Sub(a, b), p).Sign() == 0 }
	return ok && !zero(new(big.Int).Set(e[2]), new(big.Int)) && zero(x.Mul(x, zz), e[0]) && zero(y.Mul(y, zz.Mul(zz, e[2])), e[1])
}

// onePath runs a routine on these scalars, on 1, 2, n − 1, n − 2 and on one at random, and wants one path through the
// same addresses.
func onePath(t *testing.T, unit func(*file), symbol string, scalars ...*big.Int) {
	r := routineNamed(symbol)
	curve := map[int]elliptic.Curve{384: elliptic.P384(), 521: elliptic.P521()}[r.bits]
	n, c, traces := curve.Params().N, newX86(unit, symbol), map[uint64]bool{}
	for _, k := range append(scalars, big.NewInt(1), big.NewInt(2), new(big.Int).Sub(n, big.NewInt(1)), new(big.Int).Sub(n, big.NewInt(2)), new(big.Int).Rand(noise, n)) {
		px, py := curve.ScalarBaseMult(new(big.Int).Rand(noise, n).Bytes())
		z := new(big.Int).Rand(noise, curve.Params().P)
		if strings.Contains(symbol, "open") {
			z.SetInt64(1)
		}
		if !c.routine(r, k, px, py, z, func(string) {}) {
			t.Errorf("%s: not the multiple by %x", symbol, k)
		}
		traces[c.trace] = true
	}
	if len(traces) > 1 {
		t.Error(symbol, ": the path depends on the scalar or the point")
	}
	for c.lower = 16; c.lower < 64; c.lower += 16 {
		if g := curve.Params(); !c.routine(r, big.NewInt(3), g.Gx, g.Gy, big.NewInt(1), func(string) {}) {
			t.Error(symbol, ": fails on a stack that is lower by ", c.lower)
		}
	}
}

// forgets wants the registers at a label behind the recoding to be the same for two scalars of the same parity,
// and no register to get a word that lay on the stack or in a vector register before.
func forgets(t *testing.T, unit func(*file), symbol, behind string) {
	defer func(was *rand.Rand) { noise = was }(noise)
	r, c, seen := routineNamed(symbol), newX86(unit, symbol), []string{}
	curve := map[int]elliptic.Curve{384: elliptic.P384(), 521: elliptic.P521()}[r.bits].Params()
	var values []uint64
	for i, d := range []int64{3, 7, 7} {
		noise, c.dirt, c.values = rand.New(rand.NewSource(5)), int64(i), 0
		k := new(big.Int).Div(curve.N, big.NewInt(d))
		c.routine(r, k.SetBit(k, 0, 1), curve.Gx, curve.Gy, big.NewInt(1), func(label string) {
			if label == behind {
				seen = append(seen, fmt.Sprint(c.reg, c.vec))
			}
		})
		values = append(values, c.values)
	}
	if values[1] != values[2] {
		t.Error(symbol, ": reads what it has not written")
	}
	if len(seen) != 3 || seen[0] != seen[1] {
		t.Error(symbol, ": a register keeps a word of the scalar")
	}
}
