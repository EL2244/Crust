package main

import (
	"fmt"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/build"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A maskSet lists the sets of lanes that a unit keeps in K1 and up.
type maskSet []int

// byteMask stands for the upper four bytes of each word. ifSub and ifAdd have all lanes or none, as the unit sets them.
const byteMask, ifSub, ifAdd = 1 << 8, 2<<8 | allLanes, 3<<8 | allLanes

func (m maskSet) register(lanes int) Register {
	if !slices.Contains(m, lanes) {
		fail("no mask for the lanes %04b", lanes)
	}
	return []Register{K1, K2, K3, K4, K5, K6, K7}[slices.Index(m, lanes)]
}

// set writes the masks, through AX.
func (m maskSet) set() {
	var list []string
	for _, lanes := range m {
		if lanes == byteMask {
			list = append(list, m.register(lanes).Asm()+" the upper four bytes of each word")
		} else {
			list = append(list, fmt.Sprintf("%s %04b", m.register(lanes).Asm(), lanes))
		}
	}
	if len(m) > 0 {
		Comment("Masks, with lane 0 on the right: " + strings.Join(list, ", "))
	}
	for _, lanes := range m {
		if lanes == byteMask {
			MOVQ(U64(0xf0f0f0f0f0f0f0f0), RAX)
			KMOVQ(RAX, m.register(lanes))
		} else {
			MOVL(U32(lanes), EAX)
			KMOVW(EAX, m.register(lanes))
		}
	}
}

// An allocator hands out the 32 vector registers to the values of a graph, in one pass. When none is free, the value that
// is needed last gives way: to the scratch, unless it can be loaded again. No check here follows the allocation; the
// tests and proofs of the units do.
type allocator struct {
	in      [32]*value
	busy    [32]bool // holds a value that has been left for the code behind
	wanted  [32]int  // the instruction whose result has to end in the register, or 0
	now     int      // uses before this instruction are past
	spilled int      // vectors of the scratch in use
	free    []Mem
}

const never = 1 << 30

var nowhere Mem

// next returns the instruction that reads x next.
func (a *allocator) next(x *value) int {
	if i, _ := slices.BinarySearch(x.uses, a.now); i < len(x.uses) {
		return x.uses[i]
	}
	return never
}

// move copies between memory and register r.
func move(r int, from, to Op) {
	if r < 16 && width == 4 {
		VMOVDQU(from, to) // shorter
	} else {
		VMOVDQU64(from, to)
	}
}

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
		if x.address == nowhere && a.next(x) != never {
			x.address = a.slot()
			move(best, z(best), x.address)
		}
	}
	a.in[best], v.reg = v, best
}

func (a *allocator) slot() Mem {
	if len(a.free) == 0 {
		a.free = append(a.free, word(scratch, width*a.spilled))
		a.spilled++
	}
	if width*a.spilled > spills {
		fail("the scratch is too small")
	}
	s := a.free[len(a.free)-1]
	a.free = a.free[:len(a.free)-1]
	return s
}

// copyTo writes x to register r, from its register or from memory.
func (a *allocator) copyTo(r int, x *value) {
	switch {
	case x.reg != nothing:
		VMOVDQA64(z(x.reg), z(r))
	case x.loaded() && x.op != vmovdqu:
		x.op.plain(x.address, z(r))
	default:
		move(r, x.address, z(r))
	}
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
		if a.next(x) == never && !x.loaded() && x.address != nowhere {
			a.free = append(a.free, x.address)
			x.address = nowhere
		}
	}
}

// leave puts x in register r, which is then busy. If that is a copy, x stays where it was for its other uses.
func (a *allocator) leave(x *value, r int) {
	if r == nothing {
		a.inRegister(x, nil)
		r = x.reg
	}
	if y := a.in[r]; y != nil && y != x && a.next(y) != never { // y moves out of the way
		a.busy[r] = true
		a.take(y, []*value{x})
		VMOVDQA64(z(r), z(y.reg))
	}
	if x.reg != r {
		a.copyTo(r, x)
		a.in[r] = nil
	}
	a.busy[r] = true
}

// compute writes an instruction that makes a value.
func (a *allocator) compute(v *value, m maskSet) {
	operands := slices.Clone(v.in)
	sources := operands
	if v.onto {
		sources = operands[1:]
	}
	if v.op.commutes && sources[0].reg == nothing && sources[1].reg != nothing {
		sources[0], sources[1] = sources[1], sources[0]
	}
	last := sources[len(sources)-1]
	for _, x := range sources[:len(sources)-1] {
		a.inRegister(x, operands)
	}
	if last.uses[len(last.uses)-1] > a.now || last.op == vbroadcasti64x2 { // read again, or not an operand in memory
		a.inRegister(last, operands)
	}
	write, text := v.op.plain, []Op{last.address}
	if last.reg != nothing {
		text[0] = z(last.reg)
	} else if last.op == vpbroadcastq {
		write = v.op.spread
	}
	if len(sources) == 2 {
		text = append(text, z(sources[0].reg))
	}
	if v.imm != nothing {
		text = slices.Insert[[]Op, Op](text, 0, U8(v.imm))
	}
	if v.lanes != allLanes {
		if width == 8 && v.lanes != byteMask {
			fail("a set of lanes in 512 bits")
		}
		text = append(text, m.register(v.lanes))
	}
	a.now++
	old := operands[0]
	switch {
	case !v.onto: // the result may take the place of an operand that is done with
		a.freeRegisters(operands)
		a.take(v, operands)
	case old.reg != nothing && !a.busy[old.reg] && (a.next(old) == never || old.address != nowhere):
		// in place: old is done with, or can be read from memory again
		v.reg, old.reg = old.reg, nothing
		a.in[v.reg] = v
	default:
		a.take(v, operands)
		a.copyTo(v.reg, old)
	}
	write(append(text, z(v.reg))...)
}

// emit writes the graph in the order of its text, and empties it.
func (g *graph) emit(m maskSet) {
	a := new(allocator)
	for i, v := range g.values {
		for _, x := range v.in {
			x.uses = append(x.uses, i)
			if x.op == arrives {
				a.in[x.reg] = x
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
	written := map[string]int{}
	for i, v := range g.values {
		for _, x := range v.in {
			if x.loaded() && x.version != written[x.place] {
				fail("read after it was overwritten: %s", x.address.Asm())
			}
		}
		a.now = i
		switch v.op {
		case stores:
			a.inRegister(v.in[0], nil)
			move(v.in[0].reg, z(v.in[0].reg), v.address)
			written[v.place]++
		case notes:
			Comment(v.place)
		case leaves:
			a.leave(v.in[0], v.imm)
		case vpxorq:
			a.take(v, nil)
			acc(VPXORQ, Y[v.reg].AsX(), Y[v.reg].AsX())
		default:
			a.compute(v, m)
		}
		if len(v.uses) == 0 && v.op.plain != nil {
			fail("a value is never used")
		}
		a.now = i + 1
		a.freeRegisters(v.in)
		a.freeSlots(v.in)
	}
	*g = *newGraph()
}
