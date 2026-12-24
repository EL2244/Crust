package main

import (
	"crypto/elliptic"
	"encoding/binary"
	"hash/fnv"
	"maps"
	"math/big"
	"math/bits"
	"os"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// A textMachine runs the routines of gen/lanes.go from the final text. trace sums up the places of instructions and of memory.
type textMachine struct {
	code   [][]string
	labels map[string]int // lines of code, or addresses from dataAt on
	mem    []byte
	r      map[string]uint64
	v      [32][8]uint64
	zero   bool
	carry  uint64
	trace  uint64
}

const dataAt, stackTop = 1 << 20, 1 << 19

func readText(text string) *textMachine {
	c := &textMachine{labels: map[string]int{}, mem: make([]byte, dataAt)}
	data := false
	for _, l := range strings.Split(regexp.MustCompile("(?s)/\\*.*?\\*/").ReplaceAllString(text, ""), "\n") {
		w := strings.Fields(strings.NewReplacer("{vex3}", "", ", ", " ", "{%k", " {%k", "{1to", " {1to").Replace(l))
		switch {
		case len(w) == 0:
		case w[0] == "rodata" || w[0] == ".text":
			data = w[0] == "rodata"
		case strings.HasSuffix(w[0], ":"):
			c.labels[w[0][:len(w[0])-1]] = []int{len(c.code), len(c.mem)}[oneIf(data)]
		case w[0] == ".quad" || w[0] == ".long":
			for _, x := range w[1:] {
				n, _ := strconv.ParseUint(x, 0, 64)
				c.mem = binary.LittleEndian.AppendUint64(c.mem, n)[:len(c.mem)+4+4*oneIf(w[0] == ".quad")]
			}
		case w[0][0] != '.' && w[0][0] != '#' && w[0] != "gap":
			c.code = append(c.code, w)
		}
	}
	return c
}

var textAddress = regexp.MustCompile("^(L\\w+)?\\+?(-?\\d+)?\\((%\\w+)(,%\\w+,1)?\\)$")

func (c *textMachine) note(x int) {
	h := fnv.New64()
	h.Write(binary.LittleEndian.AppendUint64(binary.LittleEndian.AppendUint64(nil, c.trace), uint64(x)))
	c.trace = h.Sum64()
}

func (c *textMachine) address(a string) int {
	m := textAddress.FindStringSubmatch(a)
	n, _ := strconv.Atoi(m[2])
	return n + c.labels[m[1]] + int(c.r[whole(m[3])]) + int(c.r[strings.Trim(m[4], ",1")])
}

// whole names the register of 64 bits.
func whole(r string) string { return strings.TrimSuffix(strings.Replace(r, "%e", "%r", 1), "d") }

func vectorOf(a string) (number, words int) {
	if len(a) > 4 && a[2:4] == "mm" {
		number, _ = strconv.Atoi(a[4:])
		return number, map[byte]int{'x': 2, 'y': 4, 'z': 8}[a[1]]
	}
	return nothing, 0
}

// get reads n words of an operand.
func (c *textMachine) get(a string, n int) (x [8]uint64) {
	if r, _ := vectorOf(a); r != nothing {
		return c.v[r]
	} else if a[0] == '$' {
		i, _ := new(big.Int).SetString(a[1:], 0)
		x[0] = i.And(i, new(big.Int).SetUint64(1<<64-1)).Uint64()
	} else if a[0] == '%' {
		x[0] = c.r[whole(a)]
	} else {
		at := c.address(a)
		c.note(at)
		for i := range n {
			x[i] = binary.LittleEndian.Uint64(c.mem[at+8*i:])
		}
	}
	return x
}

func (c *textMachine) set(a string, x [8]uint64, n int) {
	if r, _ := vectorOf(a); r != nothing {
		clear(x[n:])
		c.v[r] = x
	} else if a[0] == '%' {
		c.r[whole(a)] = x[0]
	} else {
		at := c.address(a)
		c.note(at)
		for i := range n {
			binary.LittleEndian.PutUint64(c.mem[at+8*i:], x[i])
		}
	}
}

func (c *textMachine) call(label string) {
	back := []int{nothing}
	for at := c.labels[label]; at != nothing; {
		w := c.code[at]
		c.note(at)
		at++
		switch op := w[0]; {
		case op == "call": // where no general register tells of the scalar
			for _, r := range slices.Sorted(maps.Keys(c.r)) {
				c.note(int(c.r[r]) * oneIf(r[1] == 'r'))
			}
			c.r["%rsp"] -= 8
			back, at = append(back, at), c.labels[w[1]]
		case op == "ret":
			c.r["%rsp"] += 8
			at, back = back[len(back)-1], back[:len(back)-1]
		case op == "jmp" || op == "je" && c.zero || op == "jne" && !c.zero:
			at = c.labels[w[1]]
		case op[0] == 'j' || op == "lfence" || op == "nop" || op[:3] == "pre":
		case op == "movl" && strings.HasPrefix(w[1], "$(("): // counts lines of code
			c.r[whole(w[len(w)-1])] = 1
		case op[0] == 'v':
			c.vector(op, w[1:])
		default:
			c.scalar(op, w[1], w[len(w)-1])
		}
	}
}

func (c *textMachine) scalar(op, from, to string) {
	if op == "leaq" {
		c.r[to] = uint64(c.address(from))
		return
	} else if op == "pushq" {
		c.r["%rsp"] -= 8
		op, to = "movq", "(%rsp)"
	}
	a, b := c.get(from, 1)[0], uint64(0)
	if to[0] == '%' {
		b = c.r[whole(to)]
	}
	switch op {
	case "movq", "movl", "kmovq":
		c.set(to, [8]uint64{a}, 1)
		return
	case "kmovw":
		c.set(to, [8]uint64{a & 0xffff}, 1)
		return
	case "adcq":
		b, c.carry = bits.Add64(a, b, c.carry)
	case "addq":
		b += a
	case "subq":
		b -= a
	case "decl", "decq":
		b--
	case "andl", "andq":
		b, c.carry = a&b, 0
	case "shlq":
		b <<= a
	case "xorl":
		b, c.carry = a^b, 0
	case "kortestb":
		c.zero = (a|b)&255 == 0
		return
	case "testl":
		c.zero = a&b == 0
		return
	default:
		panic(op)
	}
	c.zero = b == 0
	c.set(to, [8]uint64{b}, 1)
}

func (c *textMachine) vector(op string, w []string) {
	mask, imm := uint64(1<<64-1), 0
	if last := w[len(w)-1]; last[0] == '{' {
		mask, w = c.r[strings.Trim(last, "{}")], w[:len(w)-1]
	}
	if w[0][0] == '$' {
		imm, w = int(c.get(w[0], 1)[0]), w[1:]
	}
	spread := len(w) > 1 && w[1][0] == '{' || op == "vpbroadcastq"
	w = slices.DeleteFunc(slices.Clone(w), func(s string) bool { return s[0] == '{' })
	to := w[len(w)-1]
	_, n := vectorOf(to)
	if n == 0 {
		_, n = vectorOf(w[len(w)-2])
	}
	read := map[string]int{"vmovq": 1, "vbroadcasti64x2": 2}[op]
	if spread {
		read = 1
	} else if read == 0 {
		read = n
	}
	if mask != 1<<64-1 && (w[0][0] != '%' || to[0] != '%') { // a mask that decides on memory
		c.note(int(mask))
	}
	a, b, old, x := c.get(w[0], read), [8]uint64{}, [8]uint64{}, [8]uint64{}
	if len(w) > 2 {
		b = c.get(w[1], n)
	}
	if r, _ := vectorOf(to); r != nothing {
		old = c.v[r]
	}
	for l := range n {
		if spread {
			a[l] = a[0]
		}
	}
	half := func(v [8]uint64, i uint64) uint64 { return v[i/2] >> (32 * (i % 2)) & (1<<32 - 1) }
	grain := 64 // of the mask
	for l := range n {
		i, pair := uint64(l), l&^1
		high, low := bits.Mul64(a[l]&mask52, b[l]&mask52)
		switch op {
		case "vmovq":
			c.set(to, a, 1)
			return
		case "vmovdqu", "vmovdqu64", "vmovdqa64", "vpbroadcastq", "vpblendmq":
			if x[l] = a[l]; op == "vpblendmq" {
				old[l] = b[l]
			}
		case "vmovdqa32":
			x[l], grain = a[l], 32
		case "vbroadcasti64x2":
			x[l] = a[l%2]
		case "vpaddq":
			x[l] = b[l] + a[l]
		case "vpsubq":
			x[l] = b[l] - a[l]
		case "vpandq":
			x[l] = b[l] & a[l]
		case "vpxorq":
			x[l] = b[l] ^ a[l]
		case "vpsllq":
			x[l] = a[l] << imm
		case "vpsrlq":
			x[l] = a[l] >> imm
		case "vpsraq":
			x[l] = uint64(int64(a[l]) >> imm)
		case "vpsllvq":
			x[l] = b[l] << a[l]
		case "vpsrlvq":
			x[l] = b[l] >> a[l]
		case "vpshrdq":
			x[l] = b[l]>>imm | a[l]<<(64-imm)
		case "vpmadd52luq":
			x[l] = old[l] + low&mask52
		case "vpmadd52huq":
			x[l] = old[l] + (high<<12 | low>>52)
		case "vpternlogq":
			for k := range 8 {
				pick := func(v uint64, bit int) uint64 { return v ^ (uint64(k>>bit&1) - 1) }
				x[l] |= pick(old[l], 2) & pick(b[l], 1) & pick(a[l], 0) & -uint64(imm>>k&1)
			}
		case "valignq":
			x[l] = slices.Concat(a[:n], b[:n])[l+imm]
		case "vpermq":
			x[l] = a[l&4+imm>>(2*(l%4))&3]
			if len(w) > 2 {
				x[l] = a[b[l]%uint64(n)]
			}
		case "vpermt2q":
			x[l] = slices.Concat(old[:n], a[:n])[b[l]%uint64(2*n)]
		case "vpermi2q":
			x[l] = slices.Concat(b[:n], a[:n])[old[l]%uint64(2*n)]
		case "vpermt2d":
			for h := range uint64(2) {
				k := half(b, 2*i+h) % uint64(4*n)
				x[l] |= half([][8]uint64{old, a}[k/uint64(2*n)], k%uint64(2*n)) << (32 * h)
			}
		case "vshufi64x2":
			x[l] = [][8]uint64{b, a}[2*l/n][2*(imm>>pair&3)+l%2]
		case "vpshufd":
			x[l] = half(a, uint64(2*pair+imm>>(4*(l%2))&3)) | half(a, uint64(2*pair+imm>>(4*(l%2)+2)&3))<<32
		case "vpshufb":
			grain = 8
			for k := range 8 {
				if from := int(a[l] >> (8 * k) & 255); from < 128 {
					x[l] |= b[pair+from>>3&1] >> (8 * (from % 8)) & 255 << (8 * k)
				}
			}
		case "vpunpckldq", "vpunpckhdq":
			k := uint64(2*pair+l%2) + uint64(2*oneIf(op[7] == 'h'))
			x[l] = half(b, k) | half(a, k)<<32
		case "vpunpcklqdq", "vpunpckhqdq":
			x[l] = [][8]uint64{b, a}[l%2][pair+oneIf(op[7] == 'h')]
		case "vpmovq2m":
			x[0] |= a[l] >> 63 << l
		case "vptestmq":
			x[0] |= uint64(oneIf(a[l]&b[l] != 0)) << l
		case "vptestnmq":
			x[0] |= uint64(oneIf(a[l]&b[l] == 0)) << l
		case "vptestmd":
			x[0] |= uint64(oneIf(half(a, 2*i)&half(b, 2*i) != 0)+2*oneIf(half(a, 2*i+1)&half(b, 2*i+1) != 0)) << (2 * l)
		default:
			panic(op)
		}
	}
	for bit := 0; bit < 64*n && mask != 1<<64-1; bit += grain {
		if ones := uint64(1<<grain-1) << (bit % 64); mask>>(bit/grain)&1 == 0 {
			x[bit/64] = x[bit/64]&^ones | old[bit/64]&ones
		}
	}
	c.set(to, x, n)
}

// base runs a routine for [k]G, or for [k]P with G at the scale 3, and says whether the point is right and all else is as
// the convention has it.
func (c *textMachine) base(r routine, k *big.Int, pace uint64) bool {
	curve, words, limb := elliptic.P384(), 6, uint(64)
	if r.bits == 521 {
		curve, words, limb = elliptic.P521(), 9, 58
	}
	const result, scalar = stackTop + 64, stackTop + 512
	for i := range stackTop + 1024 {
		c.mem[i] = 0xa5
	}
	copy(c.mem[scalar:], k.FillBytes(make([]byte, 8*words)))
	slices.Reverse(c.mem[scalar : scalar+8*words])
	for i, x := range []*big.Int{curve.Params().Gx, curve.Params().Gy, big.NewInt(1)} {
		x = new(big.Int).Mul(x, big.NewInt([]int64{9, 27, 3}[i]))
		x.Mod(x, curve.Params().P)
		for j := range words * oneIf(r.code == "TIMES") {
			binary.LittleEndian.PutUint64(c.mem[scalar+128+8*(words*i+j):], new(big.Int).Rsh(x, uint(j)*limb).Uint64()&(1<<limb-1))
		}
	}
	c.r = map[string]uint64{"%rsp": stackTop - 8, "%rdi": result, "%rsi": scalar, "%rdx": scalar + 128, "%k0": pace}
	saved := []string{"%rbx", "%rbp", "%r12", "%r13", "%r14", "%r15"}
	for i, s := range saved {
		c.r[s] = uint64(i)
	}
	c.trace = 0
	c.call("L" + r.symbol)
	ok := c.r["%rsp"] == stackTop
	for i, s := range saved {
		ok = ok && c.r[s] == uint64(i)
	}
	for i := range stackTop + 512 {
		ok = ok && (c.mem[i] == 0xa5 || stackTop-r.stack <= i && i < stackTop || result <= i && i < result+24*words)
	}
	var e [3]*big.Int
	for j := range e {
		e[j] = new(big.Int)
		for i := words - 1; i >= 0; i-- {
			e[j].Lsh(e[j], limb).Add(e[j], new(big.Int).SetUint64(binary.LittleEndian.Uint64(c.mem[result+8*(words*j+i):])))
		}
	}
	p := curve.Params().P
	x, y := curve.ScalarBaseMult(k.Bytes())
	if r.form == "JAC" {
		x.Mul(x, e[2])
		y.Mul(y, e[2]).Mul(y, e[2])
	}
	return ok && e[2].Mod(e[2], p).Sign() != 0 && x.Mul(x, e[2]).Sub(x, e[0]).Mod(x, p).Sign() == 0 && y.Mul(y, e[2]).Sub(y, e[1]).Mod(y, p).Sign() == 0
}

// The routines give [k]G for scalars that turn each sign, on one path through the same addresses; and changed texts do not.
func TestCombTexts(t *testing.T) {
	text, _ := os.ReadFile("asm/machine_x86_64.S")
	c := readText(string(text))
	for _, r := range slices.Concat(routines("X86", 384), routines("X86", 521)) {
		if !strings.Contains(r.symbol, "_comb") && r.symbol != "fastp384_times" && r.symbol != "fastp521_windows" {
			continue
		}
		n := map[int]*big.Int{384: lanes384.group, 521: lanes521.group}[r.bits]
		some := new(big.Int).Rand(noise, n)
		scalars := []*big.Int{big.NewInt(1), big.NewInt(2), new(big.Int).Sub(n, big.NewInt(1)), new(big.Int).Rsh(n, 1), some}
		for i := 0; i < r.bits-1; i += 29 {
			scalars = append(scalars, new(big.Int).Lsh(big.NewInt(1), uint(i)), new(big.Int).Rand(noise, n))
		}
		windows := r.symbol == "fastp521_windows" // some of its own products are by 1
		if windows {
			scalars = append(scalars[:11], new(big.Int).Sub(n, big.NewInt(2)), big.NewInt(3))
		} else if r.code == "TIMES" {
			scalars = append(scalars, special384, new(big.Int).Sub(n, special384))
		}
		traces := map[int]uint64{}
		for i, k := range scalars {
			if !c.base(r, k, uint64(i%2*(layout("PACED")|layout("RUNS")))) {
				t.Errorf("%s: not [%x]G", r.symbol, k)
			}
			if i < 2 {
				traces[i] = c.trace
			} else if traces[i%2] != c.trace {
				t.Error(r.symbol, ": the path or a general register depends on the scalar")
			}
		}
		start := c.labels["L"+r.symbol]
		size := slices.IndexFunc(c.code[start:], func(w []string) bool { return w[0] == "ret" })
		for i, left := 0, 6; left > 0; i += 41 { // controls
			at := start + i%size
			if w := c.code[at]; w[0] == "vpsrlvq" || w[0] == "call" && strings.Contains(w[1], "lanes") || w[0] == "vpmadd52luq" && !windows {
				c.code[at], left = []string{"nop"}, left-1
				if !slices.ContainsFunc(scalars[4:], func(k *big.Int) bool { return !c.base(r, k, 0) }) {
					t.Error(r.symbol, ": a changed text passes: ", w)
				}
				c.code[at] = w
			}
		}
		for at := start; at < start+size && r.code == "TIMES"; at++ { // a turn less
			if w := c.code[at]; w[0] == "movl" && (w[2] == "%ebx" || w[2] == "%ecx") && c.get(w[1], 1)[0] > 1 {
				c.code[at] = []string{w[0], "$" + strconv.Itoa(int(c.get(w[1], 1)[0])-1), w[2]}
				if c.base(r, some, 0) {
					t.Error(r.symbol, ": a changed count passes: ", w)
				}
				c.code[at] = w
			}
		}
	}
}
