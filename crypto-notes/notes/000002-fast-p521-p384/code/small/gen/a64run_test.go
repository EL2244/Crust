package main

import (
	"fmt"
	"maps"
	"math/big"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// A runner runs the text for AArch64 on forms. Registers and memory hold them modulo the width of their lanes, so
// sums may wrap. It stops where a lane is read as a signed number that might not fit, and where a branch or an address
// is not known. It does not see an overflow in a lane that is cut and not read with its sign; the value is wrong then.
type runner struct {
	lines    [][]string
	labels   map[string]int
	reg      map[string][]octet // x0, …, sp, v0, …
	data     map[string]int64   // addresses of labels
	memory   map[int64]octet
	pc       int
	nzcv     int      // −1 if not known
	carry    *form    // 0 or 1
	forgets  *big.Int // see forget
	loses    bool     // values may be lost, and are not checked then
	twoLanes bool     // p0
	writes   func(at int64) bool
	stored   func(at int64, n int)
	trace    []int64 // what run has passed: lines, and addresses of loads and stores
}

// An octet is byte i of x, with some bits flipped.
type octet struct {
	x    *form
	i    int
	flip int64
}

func octets(x *form, n int) (p []octet) {
	p = make([]octet, 0, n)
	for i := range n {
		p = append(p, octet{x: x, i: i})
	}
	return p
}

// joined is the number that the bytes make, modulo 2^(8·len(p)).
func joined(p []octet) *form {
	sum := zero
	for at, end := 0, 0; at < len(p); at = end {
		for end = at + 1; end < len(p) && p[at].flip == 0 && p[end] == (octet{p[at].x, p[at].i + end - at, 0}); end++ {
		}
		to := 8 * (p[at].i + end - at)
		if end == len(p) && p[at].flip == 0 {
			to = noEnd
		}
		if p[at].x == nil {
			panic("nothing is there")
		}
		x := p[at].x.bits(8*p[at].i, to)
		if p[at].flip != 0 && !x.known() {
			return lost
		} else if p[at].flip != 0 {
			x = small(x.lo.Int64() ^ p[at].flip)
		}
		if end-at == len(p) {
			return x
		}
		sum = sum.add(x.shl(8 * at))
	}
	return sum
}

// newRunner reads the text, once.
func newRunner(text string) *runner {
	if text != lastRead.text {
		lastRead.text, lastRead.lines, lastRead.labels = text, nil, map[string]int{}
		text = regexp.MustCompile("(?s)/\\*.*?\\*/").ReplaceAllString(text, "")
		for _, line := range strings.Split(text, "\n") {
			words := wordOfLine.FindAllString(line, -1)
			if len(words) == 0 || strings.Contains(".#", words[0][:1]) && words[0] != ".inst" {
				continue
			} else if strings.HasSuffix(words[0], ":") || words[0] == "function" {
				lastRead.labels[strings.TrimSuffix(words[len(words)-1], ":")] = len(lastRead.lines)
			} else {
				lastRead.lines = append(lastRead.lines, words)
			}
		}
	}
	return &runner{lines: lastRead.lines, labels: lastRead.labels,
		reg: map[string][]octet{}, data: map[string]int64{}, memory: map[int64]octet{}, nzcv: -1}
}

var wordOfLine = regexp.MustCompile(`[^\s,\[\]{}]+(\[\d+\])?|\]!?`)
var lastRead struct {
	text   string
	lines  [][]string
	labels map[string]int
}

func integer(s string) int {
	n, err := strconv.ParseInt(strings.TrimPrefix(s, "#"), 0, 64)
	if err != nil {
		panic(err)
	}
	return int(n)
}

func fixedValue(x *form) int64 {
	if !x.known() {
		panic("it is not known")
	}
	return x.signed(64).lo.Int64()
}

var (
	bytesOf = [256]int{'b': 1, 'h': 2, 's': 4, 'w': 4, 'd': 8, 'x': 8, 'q': 16}
	cleared = octets(zero, 16)
)

// place returns the bytes that an operand names, and the size of its lanes.
func (m *runner) place(s string) (p []octet, size int) {
	name, shape, _ := strings.Cut(s, ".")
	if s[0] == 'z' && shape != "d" {
		panic("not followed")
	} else if s[0] == 'z' {
		shape = "2d" // the others hold zeros
	}
	switch {
	case s[0] == '#':
		first, times, _ := strings.Cut(s[1:]+"*1", "*")
		c, _ := new(big.Int).SetString(first, 0)
		c.Mul(c, big.NewInt(int64(integer(strings.TrimSuffix(times, "*1")))))
		return octets(large(c), 8), 8
	case s[1:] == "zr":
		return cleared[:bytesOf[s[0]]:bytesOf[s[0]]], bytesOf[s[0]]
	case s[0] == 'x' || s[0] == 'w':
		name = "x" + s[1:]
	case s != "sp":
		name = "v" + name[1:]
	}
	if m.reg[name] == nil {
		m.reg[name] = make([]octet, 16)
	}
	if s == "sp" {
		return m.reg[name][:8], 8
	} else if shape == "" {
		return m.reg[name][:bytesOf[s[0]]], bytesOf[s[0]]
	} else if kind, i, ok := strings.Cut(shape, "["); ok {
		size = bytesOf[kind[0]]
		return m.reg[name][size*integer(i[:len(i)-1]):][:size], size
	}
	size = bytesOf[shape[len(shape)-1]]
	return m.reg[name][:size*integer(shape[:len(shape)-1])], size
}

func (m *runner) get(s string) *form { p, _ := m.place(s); return joined(p) }

// set writes bytes to an operand. The rest of the register is cleared, unless the operand is one lane.
func (m *runner) set(s string, p []octet) {
	to, _ := m.place(s)
	if p = slices.Clone(p); !m.loses && slices.ContainsFunc(p, func(b octet) bool { return b.x == lost }) {
		panic("the value is lost")
	}
	if s[1:] == "zr" {
		return
	} else if !strings.Contains(s, "[") {
		copy(to[:cap(to)], cleared)
	}
	copy(to, p)
}

// lanes sets each lane of the first operand from those of the operands, the first too. One lane stands for all.
func (m *runner) lanes(o []string, op func(width int, x []func() *form) *form) {
	to, size := m.place(o[0])
	var out []octet
	for at := 0; at < len(to); at += size {
		var x []func() *form
		for _, s := range o {
			p, n := m.place(s)
			if len(p) > n {
				p = p[len(p)-len(to)/size*n+at/size*n:][:n] // smull2 takes the upper half
			}
			x = append(x, func() *form { return joined(p) })
		}
		out = append(out, octets(centred(op(8*size, x)), size)...)
	}
	m.set(o[0], out)
}

// bytewise is orr or eor.
func (m *runner) bytewise(o []string, eor bool) {
	a, _ := m.place(o[1])
	b, _ := m.place(o[2])
	out := slices.Clone(a)
	for i := range a {
		x, y := joined(a[i:i+1]).bits(0, 8), joined(b[i:i+1]).bits(0, 8)
		switch {
		case y.known() && (eor || y.lo.Sign() == 0):
			out[i].flip ^= y.lo.Int64()
		case x.known() && x.lo.Sign() == 0:
			out[i] = b[i]
		case x.known() && y.known():
			out[i] = octet{x: small(x.lo.Int64() | y.lo.Int64())}
		default:
			out[i] = octet{x: lost}
		}
	}
	m.set(o[0], out)
}

// and takes the low bits of x, or computes on numbers.
func and(x, by *form) *form {
	mask := by.lo
	if !by.known() {
		panic("the mask is not known")
	} else if x.known() {
		return large(new(big.Int).And(x.lo, mask))
	} else if below(mask.BitLen()).hi.Cmp(mask) != 0 {
		panic("no mask of low bits")
	}
	return x.bits(0, mask.BitLen())
}

// If carried is a prime, carries of products become new unknowns, with their samples modulo it. Limbs of 64 bits that
// never leave the registers can then be multiplied again. It takes the place of forget.
var carried *big.Int

// shift moves a lane up, or down with its sign or without.
func shift(x *form, width, by int, signed bool) *form {
	if by >= width {
		return zero
	} else if by >= 0 {
		return x.shl(by)
	} else if signed && carried != nil {
		return anew(x.signed(width).bits(-by, noEnd))
	} else if signed {
		return x.signed(width).bits(-by, noEnd)
	}
	return x.bits(-by, width)
}

var origin = map[*form]*form{} // low gives the bits of a new unknown the samples of those of its origin

// anew is a new unknown in the place of x.
func anew(x *form) *form {
	if x == lost || x.known() {
		return x
	}
	y := anyIn(x.extent)
	samples[len(samples)-1], origin[y] = x.sample(carried), x
	return y
}

// centred renames a cut from which half of its range has been taken, so that extents of products see both signs.
func centred(x *form) *form {
	if carried != nil && x != lost && len(x.terms) == 2 && x.terms[[2]int{}] != nil && x.linear() && x.under == 0 && x.lo.CmpAbs(x.hi) > 0 && x.hi.Sign() > 0 {
		return anew(x)
	}
	return x
}

// sum returns x + y + carry, or x − y − 1 + carry, and sets the flags if asked.
func (m *runner) sum(width int, x, y *form, minus bool, carry *form, flags bool) *form {
	if flags {
		x, y = x.bits(0, width), y.bits(0, width)
	}
	if minus {
		y = large(below(width).hi).sub(y)
	}
	s := x.add(y).add(carry)
	if !flags && minus {
		return s.sub(large(power(width)))
	} else if !flags {
		return s
	}
	m.carry, m.nzcv = s.bits(width, noEnd), -1
	if r := s.bits(0, width); r.known() && x.known() && y.known() {
		top := func(z *form) int { return int(z.lo.Bit(width - 1)) }
		m.nzcv = top(r)<<3 | oneIf(r.lo.Sign() == 0)<<2 | int(fixedValue(m.carry))<<1 | (top(x)^top(r))&(top(y)^top(r))
	}
	return s.bits(0, width)
}

func (m *runner) holds(condition string) bool {
	n, z, c, v := m.nzcv&8 != 0, m.nzcv&4 != 0, m.nzcv&2 != 0, m.nzcv&1 != 0
	holds, ok := map[string]bool{"eq": z, "ne": !z, "hs": c, "lo": !c, "cc": !c, "cs": c,
		"mi": n, "pl": !n, "hi": c && !z, "ls": !c || z, "ge": n == v, "le": z || n != v}[condition]
	if !ok || m.nzcv < 0 {
		panic("the condition is not known")
	}
	return holds
}

// access is a load or a store.
func (m *runner) access(name string, o []string) {
	end := slices.IndexFunc(o, func(s string) bool { return s[0] == ']' })
	n := 1 + oneIf(name[2] == 'p')
	at := m.get(o[n])
	if end > n+2 {
		panic("not followed")
	} else if end > n+1 {
		at = at.add(m.get(o[n+1]))
	}
	if o[end] == "]!" {
		m.set(o[n], octets(at, 8))
	} else if end+1 < len(o) {
		defer m.set(o[n], octets(at.add(m.get(o[end+1])), 8))
	}
	address := fixedValue(at)
	m.trace = append(m.trace, address)
	for _, r := range o[:n] {
		p, _ := m.place(r)
		p = slices.Clone(p[:len(p)>>oneIf(strings.HasSuffix(name, "sw"))])
		for i := range p {
			if name[0] == 's' && !m.writes(address+int64(i)) {
				panic("it may not write there")
			} else if name[0] == 's' {
				m.memory[address+int64(i)] = p[i]
			}
			p[i] = m.memory[address+int64(i)]
		}
		if name[0] == 's' {
			m.forget(address, len(p))
			if m.stored != nil {
				m.stored(address, len(p))
			}
		} else if strings.HasSuffix(name, "sw") {
			defer m.set(r, octets(joined(p).signed(32), 8))
		} else {
			defer m.set(r, p)
		}
		address += int64(len(p))
	}
}

// forget takes limbs of 32 bits for new unknowns as they are stored, so that results can be multiplied again. Their
// samples modulo the prime are kept.
func (m *runner) forget(address int64, n int) {
	for at := address; carried == nil && at+4 <= address+int64(n); at += 4 {
		if p := m.memory[at]; p.x != nil && p.i == 0 && p.x != lost && m.memory[at+4].x != p.x && m.forgets != nil {
			x := m.read(at, 4)
			if x.lo == nil || x.of == x && (x.lo.BitLen() > 32 || x.hi.BitLen() > 32) { // the low half of a column, spilled before its cut
				continue
			}
			x = x.signed(32)
			m.write(at, anyIn(x.extent), 4)
			samples[len(samples)-1] = x.sample(m.forgets)
		}
	}
}

func (m *runner) write(at int64, x *form, size int) {
	for i, p := range octets(x, size) {
		m.memory[at+int64(i)] = p
	}
}

func (m *runner) read(at int64, size int) *form {
	p := make([]octet, size)
	for i := range p {
		p[i] = m.memory[at+int64(i)]
	}
	return joined(p)
}

// label is the line of a label.
func (m *runner) label(name string) int {
	at, ok := m.labels[name]
	if !ok {
		panic("no label " + name)
	}
	return at
}

// run goes on up to the label, and next up to an instruction that begins with these words.
func (m *runner) run(label string) {
	for first := true; first || m.pc != m.label(label); first = false {
		m.trace = append(m.trace, int64(m.pc))
		m.pc++
		m.step(m.lines[m.pc-1][0], m.lines[m.pc-1][1:])
	}
}

func (m *runner) next(words ...string) {
	for !slices.Equal(words, m.lines[m.pc][:min(len(words), len(m.lines[m.pc]))]) {
		m.pc++
		m.step(m.lines[m.pc-1][0], m.lines[m.pc-1][1:])
	}
}

// loop follows a loop on x3. It widens the ranges of the values that the memory holds at the head until a turn keeps
// them. A turn finds nothing else but the numbers in the memory and the addresses in registers, which it has to keep.
// It stops before the last turn, with the samples of the first.
func (m *runner) loop(head string) {
	m.run(head)
	type place struct {
		at   int64
		size int
	}
	state, memory, known := map[place]extent{}, maps.Clone(m.memory), map[string]*form{}
	first := map[int64]*big.Int{}
	for at, p := range memory {
		if size := 1; p.x != nil && !p.x.known() && memory[at-1].x != p.x {
			for memory[at+int64(size)].x == p.x {
				size++
			}
			x := m.read(at, size).signed(8 * size)
			state[place{at, size}], first[at] = x.extent, x.sample(m.forgets)
		}
	}
	for _, r := range append([]string{"x0", "x1", "x3"}, "x27", "x28", "x29", "sp") {
		known[r] = m.get(r)
	}
	for turn, wider := 0, true; ; turn++ {
		m.memory, m.reg = maps.Clone(memory), map[string][]octet{}
		for p, r := range state {
			m.write(p.at, anyIn(r), p.size)
			samples[len(samples)-1] = first[p.at]
		}
		for r, x := range known {
			m.set(r, octets(x, 8))
		}
		if !wider {
			return
		}
		m.set("x3", octets(small(2), 8))
		m.run(head)
		wider = false
		for r, x := range known {
			if r != "x3" {
				m.get(r).within(x.extent)
			}
		}
		for at, p := range memory {
			if p.x != nil && p.x.known() && m.memory[at] != p {
				panic("a constant has changed")
			}
		}
		for p, r := range state {
			if now := r.or(m.read(p.at, p.size).signed(8 * p.size).extent); now != r {
				state[p], wider = now, true
			}
		}
		if turn == 9 {
			panic("the ranges grow")
		}
	}
}

func (m *runner) step(name string, o []string) {
	defer func() {
		if e := recover(); e != nil {
			panic(fmt.Sprint(name, o, ": ", e))
		}
	}()
	type lane = []func() *form
	jump := func(taken bool) {
		if taken {
			m.pc = m.label(o[len(o)-1])
		}
	}
	last := o[max(len(o)-1, 0):]
	// second is the last operand of an instruction on general registers, with its shift.
	second := func(width int, x lane) *form {
		n := len(x) - 1
		if how := last[0]; how[0] != '#' && len(last) > 1 {
			by := integer(last[1])
			return shift(x[n](), width, map[bool]int{true: by, false: -by}[how == "lsl" || how == "uxtx"], how == "asr")
		}
		return x[n]()
	}
	among := func(names string) bool { return slices.Contains(strings.Fields(names), name) }
	if slices.ContainsFunc(o, func(s string) bool { return s[0] == 'z' }) && !among("adr mul mla sqrdmulh sqrdmlah") {
		panic("it may not work lane by lane")
	}
	if name == "adr" && o[0][0] == 'x' { // the address of code that is asked for ahead
		m.set(o[0], octets(small(int64(4*m.pc)), 8))
		return
	} else if name == "adr" {
		name, o = "add", o[:len(o)-1]
	}
	if n := len(o); n > 2 && slices.Contains([]string{"lsl", "uxtx", "lsr", "asr"}, o[n-2]) {
		if o, last = o[:n-2], o[n-2:]; !among("add adds sub subs bic cmp eor movi movk movz orr") {
			panic("the shift is not followed")
		}
	}
	if slices.Contains(o, "p0/m") && !m.twoLanes {
		panic("p0 is not set")
	}
	o = slices.DeleteFunc(slices.Clone(o), func(s string) bool { return s == "p0/m" })
	vector := len(o) > 0 && o[0][0] == 'v'
	a, b := func() []octet { p, _ := m.place(o[1]); return p }, func() []octet { p, _ := m.place(o[2]); return p }
	pick := func(lane func(i, n int) int) { // lane i of the result, from the 2n lanes of both operands
		both, out := slices.Concat(a(), b()), []octet{}
		_, size := m.place(o[0])
		if len(both) != 32 {
			panic("not followed")
		}
		for i := range 16 / size {
			out = append(out, both[size*lane(i, 16/size):][:size]...)
		}
		m.set(o[0], out)
	}
	upper := strings.HasSuffix(name, "2")
	narrow := func(x lane) *form { return x[1]().signed(32).mul(x[2]().signed(32)) }
	switch name = strings.TrimSuffix(name, "2"); name {
	case "saddw":
		m.lanes(o, func(_ int, x lane) *form { return x[1]().add(x[2]().signed(32)) })
	case "ssubw":
		m.lanes(o, func(_ int, x lane) *form { return x[1]().sub(x[2]().signed(32)) })
	case "shrn", "sli": // by whole bytes
		p, _ := m.place(o[0])
		if by := integer(o[2]); name == "sli" && by == 8 {
			m.set(o[0], slices.Concat(p[:1], a()[:3], p[4:5], a()[4:7], p[8:9], a()[8:11], p[12:13], a()[12:15]))
		} else if name == "sli" && by%8 == 0 && strings.HasSuffix(o[0], ".2d") {
			m.set(o[0], slices.Concat(p[:by/8], a()[:8-by/8], p[8:8+by/8], a()[8:16-by/8]))
		} else if name == "shrn" && by == 16 {
			m.set(o[0], slices.Concat(p[:8*oneIf(upper)], a()[2:6], a()[10:14]))
		} else if name == "shrn" && by == 24 && a()[0].x != a()[7].x { // of words put together
			m.set(o[0], slices.Concat(p[:8*oneIf(upper)], a()[3:7], a()[11:15]))
		} else if name == "shrn" { // the low 32 bits of two words moved down, to one half
			old, _ := m.place(o[0][:strings.Index(o[0], ".")] + ".16b")
			var half []octet
			for i := range 2 {
				half = append(half, octets(shift(joined(a()[8*i:][:8]), 64, -integer(o[2]), true), 8)[:4]...)
			}
			if upper {
				m.set(o[0], slices.Concat(slices.Clone(old[:8]), half))
			} else {
				m.set(o[0], half)
			}
		} else {
			panic("not followed")
		}
	case "address":
		m.set(o[0], octets(small(m.data[o[1]]), 8))
	case "hint", "dsb", "isb":
	case "prfm":
		require(o[2][0] == ']' || o[2][0] == '#', "a request by an index")
		m.trace = append(m.trace, fixedValue(m.get(o[1])))
	case "ptrue":
		m.twoLanes = o[0] == "p0.d" && o[1] == "vl2"
	case "ld1r":
		m.trace = append(m.trace, fixedValue(m.get(o[1])))
		m.set(o[0], slices.Repeat([]octet{m.memory[fixedValue(m.get(o[1]))]}, 16))
	case "b":
		jump(true)
	case "bl":
		m.set("x30", octets(small(int64(m.pc)), 8))
		jump(true)
	case "ret":
		m.pc = int(fixedValue(m.get("x30")))
	case "b.eq", "b.ne", "b.hi", "b.ls", "b.mi", "b.lo", "b.hs":
		jump(m.holds(name[2:]))
	case "cbz", "cbnz":
		_, size := m.place(o[0])
		jump((fixedValue(m.get(o[0]).bits(0, 8*size)) == 0) == (name == "cbz"))
	case "tbz", "tbnz":
		jump((fixedValue(m.get(o[0]))>>integer(o[1])&1 == 0) == (name == "tbz"))
	case "ldr", "ldur", "ldp", "ldrsw", "ldpsw", "str", "stur", "stp":
		m.access(name, o)
	case "mov", "umov", "ins":
		m.set(o[0], a())
	case "movk":
		p, _ := m.place(o[0])
		p = slices.Clone(p)
		copy(p[integer(last[1])/8:], a()[:2])
		m.set(o[0], p)
	case "movz":
		m.set(o[0], octets(m.get(o[1]).shl(integer(last[1])), 8))
	case "dup", "movi":
		m.lanes(o, second)
	case "add", "sub", "adds", "subs", "adc", "sbc", "adcs", "sbcs":
		carry := small(int64(oneIf(name[0] == 's')))
		if name[2] == 'c' {
			carry = m.carry
		}
		m.lanes(o, func(w int, x lane) *form {
			return m.sum(w, x[1](), second(w, x), name[0] == 's', carry, len(name) == 4)
		})
	case "cmp", "ccmp":
		_, size := m.place(o[0])
		if name == "cmp" || m.nzcv >= 0 && m.holds(o[3]) {
			m.sum(8*size, m.get(o[0]), second(8*size, lane{func() *form { return m.get(o[1]) }}), true, small(1), true)
		} else if m.carry = nil; m.nzcv >= 0 {
			m.nzcv = integer(o[2])
		}
	case "tst", "ands":
		to := o[0]
		o = o[len(o)-2:]
		if m.nzcv, m.carry = -1, nil; m.get(o[0]).known() {
			both := fixedValue(m.get(o[0])) & fixedValue(m.get(o[1]))
			if m.nzcv = oneIf(both == 0) << 2; name == "ands" { // no mask here reaches bit 31
				m.set(to, octets(small(both), 8))
			}
		}
	case "csel", "csinc", "csinv", "csneg":
		m.lanes(o[:3], func(_ int, x lane) *form {
			if m.nzcv < 0 {
				return lost
			} else if m.holds(o[3]) {
				return x[1]()
			}
			return map[string]*form{"csel": x[2](), "csinc": x[2]().add(small(1)), "csinv": small(-1).sub(x[2]()), "csneg": zero.sub(x[2]())}[name]
		})
	case "and":
		if mask := joined(b()[:8]).bits(0, 64).lo; vector && mask.Cmp(below(48).hi) == 0 && !joined(a()[8:]).known() { // whole bytes
			joined(b()[:8]).or(joined(b()[8:]).extent).within(extent{mask, mask})
			m.set(o[0], slices.Concat(a()[:6], octets(zero, 2), a()[8:14], octets(zero, 2)))
			return
		} else if p, z := a(), cleared[:1]; vector && mask.Uint64() == 0xffffff00ffffff && (p[2].x != p[3].x || p[10].x != p[11].x) { // of words put together
			joined(b()[8:]).within(extent{mask, mask})
			m.set(o[0], slices.Concat(p[:3], z, p[4:7], z, p[8:11], z, p[12:15], z))
			return
		} else if vector && below(mask.BitLen()).hi.Cmp(mask) != 0 {
			o = strings.Fields(strings.ReplaceAll(strings.Join(o, " "), "16b", "4s"))
		} else if vector {
			o = strings.Fields(strings.ReplaceAll(strings.Join(o, " "), "16b", "2d"))
		}
		m.lanes(o, func(w int, x lane) *form { return and(x[1](), x[2]().bits(0, w)) })
	case "bic":
		if p, _ := m.place(o[0]); vector && o[1] == "#0xff" && last[1] == "#24" { // whole bytes
			z := octets(zero, 1)
			m.set(o[0], slices.Concat(p[:3], z, p[4:7], z, p[8:11], z, p[12:15], z))
			return
		}
		m.lanes(o, func(w int, x lane) *form { return and(x[len(x)-2](), large(below(w).hi).sub(second(w, x).bits(0, w))) })
	case "bif":
		o = strings.Fields(strings.ReplaceAll(strings.Join(o, " "), "16b", "2d"))
		m.lanes(o, func(_ int, x lane) *form {
			return and(x[0](), x[2]()).add(small(fixedValue(x[1]()) &^ fixedValue(x[2]())))
		})
	case "bit": // under a known mask of whole bytes
		p, _ := m.place(o[0])
		p = slices.Clone(p)
		for i := range p {
			if fixedValue(joined(b()[i:i+1]).bits(0, 8)) == 255 {
				p[i] = a()[i]
			}
		}
		m.set(o[0], p)
	case "orr", "eor":
		if vector {
			m.bytewise(o, name == "eor")
			return
		}
		_, size := m.place(o[0])
		x, y := m.get(o[1]), second(8*size, lane{func() *form { return m.get(o[2]) }})
		zeros := y.up
		if y.known() {
			zeros = int(y.lo.TrailingZeroBits())
		}
		if name == "orr" && x != lost && y != lost && x.lo.Sign() >= 0 && x.hi.BitLen() <= zeros && zeros%8 != 0 {
			m.set(o[0], octets(x.add(y.bits(0, 8*size)), size))
			return
		}
		m.set("x99", octets(y.bits(0, 64), 8))
		m.bytewise([]string{o[0], o[1], "x99"}, name == "eor")
	case "shl", "lsl", "ushr", "lsr", "sshr", "asr":
		if o[2][0] == 'x' {
			o[2] = fmt.Sprint(fixedValue(m.get(o[2])) & 63)
		}
		if p, n := a(), integer(o[2])/8; name == "ushr" && strings.HasSuffix(o[0], ".2d") && integer(o[2])%8 == 0 && p[0].x != p[7].x { // whole bytes
			m.set(o[0], slices.Concat(p[n:8], octets(zero, n), p[8+n:], octets(zero, n)))
			return
		}
		by := integer(o[2]) * map[bool]int{true: 1, false: -1}[strings.HasSuffix(name, "l")]
		m.lanes(o, func(w int, x lane) *form { return shift(x[1](), w, by, name == "sshr" || name == "asr") })
	case "ushl", "sshl":
		m.lanes(o, func(w int, x lane) *form { return shift(x[1](), w, int(int8(fixedValue(x[2]()))), name == "sshl") })
	case "ssra":
		m.lanes(o, func(w int, x lane) *form { return x[0]().add(shift(x[1](), w, -integer(o[2]), true)) })
	case "usra":
		m.lanes(o, func(w int, x lane) *form { return x[0]().add(shift(x[1](), w, -integer(o[2]), false)) })
	case "ubfx":
		m.set(o[0], octets(m.get(o[1]).bits(integer(o[2]), integer(o[2])+integer(o[3])), 8))
	case "sbfx":
		from, n := integer(o[2]), integer(o[3])
		m.set(o[0], octets(centred(m.get(o[1]).add(large(power(from+n-1))).bits(from, from+n).sub(large(power(n-1)))), 8))
	case "extr":
		by, hi, lo := integer(o[3]), m.get(o[1]), m.get(o[2])
		if hi.of == lo.of && hi.from == lo.to && lo.to-lo.from == 64 && hi.up+lo.up == 0 { // two words of one number
			m.set(o[0], octets(lo.of.bits(lo.from+by, hi.to), 8))
		} else {
			m.set(o[0], octets(lo.bits(by, 64).add(hi.shl(64-by)), 8))
		}
	case "mul":
		m.lanes(o, func(_ int, x lane) *form { return x[1]().mul(x[2]()) })
	case "mla":
		m.lanes(o, func(_ int, x lane) *form { return x[0]().add(x[1]().mul(x[2]())) })
	case "madd":
		m.lanes(o, func(_ int, x lane) *form { return x[3]().add(x[1]().mul(x[2]())) })
	case "msub":
		m.lanes(o, func(_ int, x lane) *form { return x[3]().sub(x[1]().mul(x[2]())) })
	case "smulh":
		m.lanes(o, func(_ int, x lane) *form { return x[1]().signed(64).mul(x[2]().signed(64)).bits(64, noEnd) })
	case "umulh":
		m.lanes(o, func(_ int, x lane) *form { return x[1]().bits(0, 64).mul(x[2]().bits(0, 64)).bits(64, noEnd) })
	case "sqrdmulh", "sqrdmlah": // these saturate
		m.lanes(o, func(_ int, x lane) *form {
			high := x[1]().signed(64).mul(x[2]().signed(64)).shl(1).add(large(power(63))).bits(64, noEnd)
			if name == "sqrdmlah" {
				high = high.add(x[0]().signed(64))
			}
			high.fits()
			return high
		})
	case "addp":
		x, y := a(), b()
		m.set(o[0], slices.Concat(octets(joined(x[:8]).add(joined(x[8:])), 8), octets(joined(y[:8]).add(joined(y[8:])), 8)))
	case "not":
		m.lanes(o, func(_ int, x lane) *form { return small(255).sub(x[1]().bits(0, 8)) })
	case "cmtst":
		m.lanes(o, func(_ int, x lane) *form { return small(-int64(oneIf(fixedValue(x[1]())&fixedValue(x[2]())&255 != 0))) })
	case "neg":
		m.lanes(o, func(_ int, x lane) *form { return zero.sub(x[1]()) })
	case "cset":
		m.set(o[0], octets(small(int64(oneIf(m.holds(o[1])))), 8))
	case "ubfiz":
		m.set(o[0], octets(m.get(o[1]).bits(0, integer(o[3])).shl(integer(o[2])), 8))
	case "trn1":
		pick(func(i, n int) int { return i&^1 + i%2*n })
	case "smull":
		m.lanes(o, func(_ int, x lane) *form { return narrow(x) })
	case "smlal", "smaddl":
		m.lanes(o, func(_ int, x lane) *form { return x[len(o)%3*3]().add(narrow(x)) })
	case "smlsl", "smsubl":
		m.lanes(o, func(_ int, x lane) *form { return x[len(o)%3*3]().sub(narrow(x)) })
	case "ext":
		m.set(o[0], slices.Concat(a(), b())[integer(o[3]):][:16])
	case "rev64":
		p, size := m.place(o[1])
		if size != 4 || len(p) != 16 {
			panic("not followed")
		}
		m.set(o[0], slices.Concat(p[4:8], p[:4], p[12:], p[8:12]))
	case "uzp1", "uzp": // the 2 is gone
		pick(func(i, _ int) int { return 2*i + oneIf(name == "uzp") })
	case "zip1", "zip":
		pick(func(i, n int) int { return i/2 + i%2*n + oneIf(name == "zip")*n/2 })
	case "tbl":
		table, index, out := slices.Concat(a(), b()[:16*(len(o)-3)], octets(zero, 256)), m.reg[strings.TrimSuffix(last[0], ".16b")], []octet{}
		for i := range 16 {
			out = append(out, table[fixedValue(joined(index[i:i+1]).bits(0, 8))])
		}
		m.set(o[0], out)
	default:
		panic("not followed")
	}
}
