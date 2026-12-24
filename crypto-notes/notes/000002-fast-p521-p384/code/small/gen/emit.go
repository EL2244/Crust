package main

import (
	"fmt"
	"slices"
	"strings"

	"github.com/mmcloughlin/avo/build"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A maskSet lists the sets of lanes that a unit keeps in K1 and up.
type maskSet []int

// Three masks are more than sets of lanes, and are told apart by higher bits. byteMask stands for the upper four bytes of
// each word. ifSub and ifAdd have all lanes or none, as the unit sets them.
const byteMask, ifSub, ifAdd = 1 << 8, 2<<8 | allLanes, 3<<8 | allLanes

// secret(i) names a mask that the text makes from secrets. It may not decide on a load, so its operands are in registers.
const bySecret = 1 << 16

func secret(i int) int { return bySecret | i<<8 | allLanes }

func (m *maskSet) register(mask int) Register {
	if !slices.Contains(*m, mask) {
		*m = append(*m, mask)
	}
	if len(*m) > 7 {
		panic("too many masks")
	}
	return kreg(1 + slices.Index(*m, mask))
}

func (m maskSet) set(f *file) {
	for _, mask := range m {
		if mask == byteMask {
			f.MOVQ(U64(0xf0f0f0f0f0f0f0f0), RAX)
			f.KMOVQ(RAX, m.register(mask))
			f.remark("the upper four bytes of each word")
		} else {
			f.MOVL(imm32(mask), EAX)
			f.KMOVW(EAX, m.register(mask))
			f.remark("lanes %s", listed(slices.DeleteFunc([]int{0, 1, 2, 3}, func(l int) bool { return !has(mask, l) })))
		}
	}
}

// remark names the result, and the factors of a product, the lanes of a permutation or an operand read from memory.
func (v *value) remark(fromMemory *value) string {
	factor := func(x *value) string {
		if strings.ContainsAny(x.name, "+−") && !strings.HasSuffix(x.name, ")") {
			return "(" + x.name + ")"
		}
		return x.name
	}
	more := ""
	switch {
	case strings.HasPrefix(v.op, "VPMADD") && v.name != "":
		return v.name + " += " + factor(v.in[1]) + "·" + factor(v.in[2])
	case v.op == "VPERMQ":
		more = fmt.Sprint("from lanes ", v.imm&3, v.imm>>2&3, v.imm>>4&3, v.imm>>6)
	case v.op == "VPERMT2Q":
		more = "from lanes " + listed(v.in[1].words) + ", 4 to 7 of " + v.in[2].name
	case v.op == "VPTERNLOGQ" && v.imm == 0xea:
		more = "the low bits, under the raise"
	case fromMemory != nil && fromMemory.name != "":
		more = "reads " + fromMemory.name
	}
	if v.name != "" && more != "" {
		return v.name + ", " + more
	}
	return v.name + more
}

// An allocator hands out the 32 vector registers to the values of a graph, in one pass. When none is free, the value that
// is needed last gives way: to the scratch, unless it can be loaded again.
type allocator struct {
	f       *file
	in      [32]*value
	busy    [32]bool // holds a value that has been left for the code behind
	wanted  [32]int  // the first instruction whose result is to end in the register, perhaps through results in place; or 0
	now     int      // uses before this instruction are past
	spilled int      // vectors of the scratch handed out so far
	free    []Mem
}

const never = 1 << 30

// next returns the instruction that reads x next.
func (a *allocator) next(x *value) int {
	if i, _ := slices.BinarySearch(x.uses, a.now); i < len(x.uses) {
		return x.uses[i]
	}
	return never
}

// move copies a vector between memory and register r.
func move(f *file, r int, from, to Op) {
	if r < 16 && lanes <= 4 {
		f.VMOVDQU(from, to) // shorter
	} else {
		f.VMOVDQU64(from, to)
	}
}

// forms has avo's calls for the instructions of a graph: the plain form, and the one that spreads a word from memory.
var forms = map[string][2]func(*build.Context, ...Op){
	"VBROADCASTI64X2": {(*build.Context).VBROADCASTI64X2},
	"VALIGNQ":         {(*build.Context).VALIGNQ, (*build.Context).VALIGNQ_BCST},
	"VINSERTI64X4":    {(*build.Context).VINSERTI64X4},
	"VSHUFI64X2":      {(*build.Context).VSHUFI64X2},
	"VPSRLDQ":         {func(c *build.Context, x ...Op) { c.VPSRLDQ(x[0], x[1], x[2]) }},
	"VPSHUFD":         {(*build.Context).VPSHUFD},
	"VPUNPCKLDQ":      {(*build.Context).VPUNPCKLDQ},
	"VPUNPCKHDQ":      {(*build.Context).VPUNPCKHDQ},
	"VPERMT2D":        {(*build.Context).VPERMT2D},
	"VMOVDQA32":       {(*build.Context).VMOVDQA32},
	"VPUNPCKLQDQ":     {(*build.Context).VPUNPCKLQDQ},
	"VPUNPCKHQDQ":     {(*build.Context).VPUNPCKHQDQ},
	"VPERMQ by":       {(*build.Context).VPERMQ},
	"VPSRLVQ":         {(*build.Context).VPSRLVQ},
	"VPADDQ":          {(*build.Context).VPADDQ, (*build.Context).VPADDQ_BCST},
	"VPANDQ":          {(*build.Context).VPANDQ, (*build.Context).VPANDQ_BCST},
	"VPBLENDMQ":       {(*build.Context).VPBLENDMQ, (*build.Context).VPBLENDMQ_BCST},
	"VPBROADCASTQ":    {(*build.Context).VPBROADCASTQ},
	"VPERMQ":          {(*build.Context).VPERMQ},
	"VMOVDQA64":       {(*build.Context).VMOVDQA64},
	"VPERMI2Q":        {(*build.Context).VPERMI2Q},
	"VPERMT2Q":        {(*build.Context).VPERMT2Q},
	"VPMADD52HUQ":     {(*build.Context).VPMADD52HUQ, (*build.Context).VPMADD52HUQ_BCST},
	"VPMADD52LUQ":     {(*build.Context).VPMADD52LUQ, (*build.Context).VPMADD52LUQ_BCST},
	"VPSHRDQ":         {(*build.Context).VPSHRDQ, (*build.Context).VPSHRDQ_BCST},
	"VPSHUFB":         {(*build.Context).VPSHUFB},
	"VPSLLQ":          {(*build.Context).VPSLLQ, (*build.Context).VPSLLQ_BCST},
	"VPSLLVQ":         {(*build.Context).VPSLLVQ},
	"VPSRAQ":          {(*build.Context).VPSRAQ},
	"VPSRLQ":          {(*build.Context).VPSRLQ},
	"VPSUBQ":          {(*build.Context).VPSUBQ, (*build.Context).VPSUBQ_BCST},
	"VPTERNLOGQ":      {(*build.Context).VPTERNLOGQ, (*build.Context).VPTERNLOGQ_BCST},
}

// inMemory says whether x can be read at its address.
func (x *value) inMemory() bool { return x.address.Base != nil }

// take finds a register for v, other than those of keep.
func (a *allocator) take(v *value, keep []*value) {
	best, far := nothing, nothing
	for r, x := range a.in {
		distance := 2 * never
		if x != nil {
			distance = a.next(x)
		} else if a.wanted[r] > a.now { // free, but the sooner it is wanted the worse
			distance = never + a.wanted[r]
		}
		if distance > far && !a.busy[r] && !slices.Contains(keep, x) {
			best, far = r, distance
		}
	}
	if v.want != nothing && a.in[v.want] == nil && !a.busy[v.want] {
		best = v.want
	}
	if x := a.in[best]; x != nil {
		x.reg = nothing
		if !x.inMemory() && a.next(x) != never {
			x.address = a.slot()
			move(a.f, best, z(best), x.address)
			a.f.remark("%s", strings.TrimSpace("spills "+x.name))
		}
	}
	a.in[best], v.reg = v, best
}

// spillRoom is the scratch, in bytes; routines in lanes have their own.
var spillRoom = fieldAt - scratchAt

func (a *allocator) slot() Mem {
	if len(a.free) == 0 {
		a.free = append(a.free, byteAt(scratchAt+8*lanes*a.spilled, R14))
		a.spilled++
	}
	if 8*lanes*a.spilled > spillRoom {
		panic("the scratch is too small")
	}
	s := a.free[len(a.free)-1]
	a.free = a.free[:len(a.free)-1]
	return s
}

// copyTo writes x to register r, from its register or from memory.
func (a *allocator) copyTo(r int, x *value) {
	switch {
	case x.reg != nothing:
		a.f.VMOVDQA64(z(x.reg), z(r))
	case x.op == "half":
		a.f.VMOVDQU64(x.address, y(r))
	case x.loaded() && x.op != "VMOVDQU64":
		forms[x.op][0](a.f.Context, x.address, z(r))
	default:
		move(a.f, r, x.address, z(r))
	}
	a.f.remark("%s", x.name)
}

func (a *allocator) inRegister(x *value, keep []*value) {
	if x.reg == nothing {
		to := value{want: x.want}
		a.take(&to, keep)
		a.copyTo(to.reg, x)
		a.in[to.reg], x.reg = x, to.reg
	}
}

// freeRegisters and freeSlots take back what operands hold that are not read again.
func (a *allocator) freeRegisters(operands []*value) {
	for _, x := range operands {
		if a.next(x) == never && x.reg != nothing && a.in[x.reg] == x {
			a.in[x.reg] = nil
		}
	}
}
func (a *allocator) freeSlots(operands []*value) {
	for _, x := range operands {
		if a.next(x) == never && !x.loaded() && x.inMemory() {
			a.free = append(a.free, x.address)
			x.address = Mem{}
		}
	}
}

func (a *allocator) leave(x *value, r int) {
	if r == nothing {
		a.inRegister(x, nil)
		r = x.reg
	}
	if a.busy[r] {
		panic("two values are left in one register")
	}
	if y := a.in[r]; y != nil && y != x && a.next(y) != never { // y moves out of the way
		a.busy[r] = true
		a.take(y, []*value{x})
		a.f.VMOVDQA64(z(r), z(y.reg))
		a.f.remark("%s", y.name)
	}
	if x.reg != r {
		a.copyTo(r, x)
		a.in[r] = nil
	}
	a.busy[r] = true
}

// compute writes an instruction that makes a value.
func (a *allocator) compute(v *value, m *maskSet) {
	operands := slices.Clone(v.in)
	sources := operands
	if v.onto {
		sources = operands[1:]
	}
	commutes := v.op == "VPADDQ" || v.op == "VPANDQ" || strings.HasPrefix(v.op, "VPMADD")
	if commutes && sources[0].reg == nothing && sources[1].reg != nothing {
		sources[0], sources[1] = sources[1], sources[0]
	}
	last := sources[len(sources)-1]
	for _, x := range sources[:len(sources)-1] {
		a.inRegister(x, operands)
	}
	inserts := v.op == "VINSERTI64X4" // which reads its four words from memory
	wants := last.op == "VBROADCASTI64X2" || last.op == "half" || v.mask&bySecret != 0
	require(!inserts || v.mask&bySecret == 0, "a load under a secret mask")
	if !inserts && (last.uses[len(last.uses)-1] > a.now || wants) { // read again, or not an operand in memory
		a.inRegister(last, operands)
	}
	write, list, remark := forms[v.op][0], []Op{}, v.remark(nil)
	if v.imm != nothing {
		list = append(list, imm8(v.imm))
	}
	if last.reg != nothing && !inserts {
		list = append(list, z(last.reg))
	} else if list = append(list, last.address); last.op == "VPBROADCASTQ" {
		write = forms[v.op][1]
	}
	if last.reg == nothing {
		remark = v.remark(last)
	}
	if len(sources) == 2 {
		list = append(list, z(sources[0].reg))
	}
	require(lanes <= 4 || v.graph.halved || v.op != "VPERMT2Q" && (v.mask == allLanes || v.mask > allLanes), "for four lanes only: "+v.op)
	if v.mask != allLanes {
		list = append(list, a.mask(v, m))
	}
	if write == nil {
		panic("forms lacks " + v.op)
	}
	a.now++
	old := operands[0]
	switch {
	case !v.onto: // the result may take the place of an operand that is done with
		a.freeRegisters(operands)
		a.take(v, operands)
	case old.reg != nothing && !a.busy[old.reg] && (a.next(old) == never || old.inMemory()):
		v.reg, old.reg = old.reg, nothing
		a.in[v.reg] = v
	default:
		a.take(v, operands)
		a.copyTo(v.reg, old)
	}
	write(a.f.Context, append(list, z(v.reg))...)
	a.f.remark("%s", remark)
}

// mask is the register of v's mask. In halves a loop needs more than seven: one that is missing is loaded, in place of
// the one needed last.
func (a *allocator) mask(v *value, m *maskSet) Register {
	if !v.graph.halved || slices.Contains(*m, v.mask) {
		return m.register(v.mask)
	}
	k, far := len(*m), nothing
	if k < 7 {
		*m = append(*m, 0)
	} else {
		for i, mask := range *m {
			next := slices.IndexFunc(v.graph.values[a.now:], func(x *value) bool { return x.mask == mask })
			if next < 0 {
				next = never
			}
			if next > far {
				k, far = i, next
			}
		}
	}
	(*m)[k] = v.mask
	loadMask(a.f, k, v.mask)
	return kreg(1 + k)
}

// loadMask sets a mask register, by way of AX (put in avo.go).
func loadMask(f *file, k, mask int) {
	switch mask {
	case byteMask:
		f.KMOVQ(maskOf(0xf0f0f0f0f0f0f0f0), kreg(1+k))
	case wrapMask:
		f.KMOVQ(maskOf(0x3f033f033f033f03), kreg(1+k))
	case zMask:
		f.KMOVQ(maskOf(0x0030003000300030), kreg(1+k))
	case lowHalf:
		f.KMOVW(maskOf([]uint64{allLanes, 0x55}[oneIf(paired)]), kreg(1+k))
	default:
		bits := 17 * mask
		if paired {
			bits = 3 * (mask&1 | mask&2<<1 | mask&4<<2 | mask&8<<3)
		}
		f.KMOVW(maskOf(uint64(bits)), kreg(1+k))
	}
	f.remark("a mask")
}

// emit writes the graph in the order of its text, and empties it.
func (g *graph) emit(f *file, m *maskSet) {
	a := &allocator{f: f}
	for i, v := range g.values {
		for _, x := range v.in {
			if x.written || x.graph != g {
				panic("a value of another graph, or of one that has been written")
			}
			x.uses = append(x.uses, i)
			if x.op == "arrives" {
				if a.in[x.reg] != nil && a.in[x.reg] != x {
					panic("two values arrive in one register")
				}
				a.in[x.reg] = x
			}
			if len(x.words) == 1 {
				x.address = word(x.words[0])
			} else if x.words != nil {
				x.address = wideWords(x.words)
			}
		}
	}
	for i, v := range slices.Backward(g.values) {
		if v.onto && v.in[0].want == nothing {
			v.in[0].want = v.want
		}
		if v.want != nothing {
			a.wanted[v.want] = i
		}
	}
	for i, v := range g.values {
		if v.note != "" {
			f.note("%s", v.note)
		}
		switch v.op {
		case "store":
			a.inRegister(v.in[0], nil)
			f.VMOVDQU64(z(v.in[0].reg), v.address)
			f.remark("%s", v.name)
		case "leave":
			a.leave(v.in[0], v.to)
		case "VPXORQ":
			a.take(v, nil)
			f.VPXORQ(xmm(v.reg), xmm(v.reg), xmm(v.reg))
			f.remark("%s", v.name)
		default:
			a.compute(v, m)
		}
		if len(v.uses) == 0 && v.op[0] == 'V' {
			panic("never used: " + v.op)
		}
		a.now = i + 1
		a.freeRegisters(v.in)
		a.freeSlots(v.in)
	}
	for _, v := range slices.Concat(g.values, g.given) {
		v.written = true
	}
	*g = *newGraph()
}

var wideConstants []uint64

// wideWords is the address of a multiple of four words, on a border of 32 bytes.
func wideWords(w []uint64) Mem {
	require(len(w)%4 == 0, "not a multiple of four words")
	for i := 0; ; i += lanes {
		if i >= len(wideConstants) {
			wideConstants = append(append(wideConstants, make([]uint64, i-len(wideConstants))...), w...)
		}
		if i+len(w) <= len(wideConstants) && slices.Equal(wideConstants[i:i+len(w)], w) {
			return NewDataAddr(NewStaticSymbol("Lwide"), 8*i)
		}
	}
}
