package main

import (
	"fmt"
	"maps"
	"reflect"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A block is straight code for AVX2 and general registers, written without registers: end hands them out in the order of
// the text, and never spills. Each datum carries the extent of its words.
type block struct {
	f        *file
	acts     []*act
	given    []*datum
	free     []Physical // least recently used first
	number   int
	pointers []Physical // see shorten
	pieces   map[string]int
}

// A datum is four words of a vector or one of a general register, in a register or at an address.
type datum struct {
	r          []extent
	at         *Mem
	reg, want  Physical
	born, last int
	in         int // the number of its block
}

// An act is an instruction, or a few that belong together. The first onto results take the places of the first operands.
type act struct {
	in, out []*datum
	onto    int
	usesAX  bool
	write   func()
}

// low stands for the low 128 bits of a vector or 32 of a general register.
type low struct{ *datum }

func (x *datum) general() bool { return len(x.r) == 1 }

func (x *datum) op() Op {
	if x.at != nil {
		return *x.at
	}
	return x.reg
}

func (x low) op() Op {
	if x.at != nil {
		return *x.at
	} else if x.general() {
		return x.reg.(GPPhysical).As32()
	}
	return x.reg.(VecPhysical).AsX()
}

func datumAt(at Mem, r ...extent) *datum { return &datum{r: r, at: &at} }

// unfollowed is the extent of n words that hold more than one number.
func unfollowed(n int) []extent { return make([]extent, n) }

// begin opens a block that may change the general registers in use, AX and DX.
func (b *block) begin(use ...Physical) {
	b.number++
	b.acts, b.given, b.pointers, b.free = nil, nil, nil, slices.Clone(use)
	for i := range 16 {
		b.free = append(b.free, y(i))
	}
}

func (b *block) arrives(r Physical, e []extent) *datum {
	x := &datum{r: e, reg: r, last: nothing, in: b.number}
	b.given = append(b.given, x)
	return x
}
func (b *block) leave(x *datum, r Physical) {
	require(x.in == b.number, "a datum of another block")
	x.want, x.last = r, never
}

func (b *block) act(a *act) {
	for _, x := range a.in {
		require(x.in == b.number, "a datum of another block")
		x.last = max(x.last, len(b.acts))
	}
	for _, x := range a.out {
		x.born, x.last, x.in = len(b.acts), len(b.acts), b.number
	}
	b.acts = append(b.acts, a)
}

// instruction takes avo's name and operands: data, their low halves, and others.
func (b *block) instruction(name string, onto int, out *datum, operands ...any) *datum {
	a := &act{onto: onto}
	for _, x := range operands {
		if l, ok := x.(low); ok {
			x = l.datum
		}
		if x, ok := x.(*datum); ok && x != out && x.at == nil {
			a.in = append(a.in, x)
		}
	}
	if out != nil {
		a.out = []*datum{out}
	}
	a.write = func() {
		var list []reflect.Value
		for _, x := range slices.Concat(operands[onto:], operands[:onto]) {
			if p, ok := x.(interface{ op() Op }); ok {
				x = p.op()
			}
			list = append(list, reflect.ValueOf(x))
		}
		if onto == 1 {
			list[len(list)-1] = reflect.ValueOf(out.op())
		}
		reflect.ValueOf(b.f.Context).MethodByName(name).Call(list)
	}
	b.act(a)
	return out
}

// do makes a datum with the extents r. After the name, "low" says that the low half is written, which clears the other.
func (b *block) do(name string, r []extent, operands ...any) *datum {
	out := &datum{r: r}
	if name, narrow := strings.CutSuffix(name, " low"); narrow {
		return b.instruction(name, 0, out, append(operands, low{out})...)
	}
	return b.instruction(name, 0, out, append(operands, out)...)
}

// change is for the instructions that overwrite x.
func (b *block) change(name string, r []extent, x *datum, other any) *datum {
	return b.instruction(name, 1, &datum{r: r}, x, other)
}

func (b *block) store(name string, x any, to Mem) { b.instruction(name, 0, nil, x, to) }

func (b *block) zero() *datum {
	out := &datum{r: naught(4)}
	return b.instruction("VPXOR", 0, out, low{out}, low{out}, low{out})
}

// lea is x + times·y; x may be nil.
func (b *block) lea(r []extent, x *datum, times uint8, y *datum) *datum {
	out, in := &datum{r: r}, []*datum{y}
	if x != nil {
		in = append(in, x)
	}
	b.act(&act{in: in, out: []*datum{out}, write: func() {
		m := Mem{Index: y.reg, Scale: times}
		if x != nil {
			m.Base = x.reg
		}
		b.f.Instruction(leaq(m, out.reg))
	}})
	return out
}

func (b *block) move(from, to Physical) {
	if from.Kind() == KindVector {
		b.f.VMOVDQA(from, to)
	} else {
		b.f.MOVQ(from, to)
	}
}

// end writes the block, as a piece of gen/order.go unless it is short.
const timedFrom = 20

func (b *block) end() {
	var left []*datum
	needed, lastAX := map[Physical]int{}, nothing // from when on a register has to hold what is left in it
	for i, a := range slices.Backward(b.acts) {
		for k, x := range a.out {
			if x.last == never {
				left = append(left, x)
			}
			if x.want != nil {
				needed[x.want] = i
			}
			if k < a.onto && a.in[k].last == i && a.in[k].want == nil {
				a.in[k].want = x.want
			}
		}
		if a.usesAX {
			lastAX = max(lastAX, i)
		}
	}
	freed := false  // the operands that end here have been released
	var inAX *datum // AX is for what arrives or is left there, and for signed products
	take := func(x *datum) {
		i := slices.Index(b.free, x.want)
		if x.want == RAX && x.born > lastAX && (inAX == nil || inAX.last < x.born || inAX.last == x.born && freed) {
			x.reg, inAX = RAX, x
			return
		} else if i < 0 {
			i = slices.IndexFunc(b.free, func(r Physical) bool {
				from, found := needed[r]
				return (r.Kind() == KindGP) == x.general() && !(found && x.born < from && from < x.last)
			})
		}
		require(i >= 0, "no register is free in "+b.f.unit)
		x.reg = b.free[i]
		b.free = slices.Delete(b.free, i, i+1)
	}
	b.free = slices.DeleteFunc(b.free, func(r Physical) bool { return slices.Contains(b.pointers, r) })
	release := func(list []*datum, now int) {
		for _, x := range list {
			if x.last == now && x.reg != RAX && !slices.Contains(b.free, x.reg) {
				b.free = append(b.free, x.reg)
			}
		}
	}
	remain := []int{}
	if len(b.acts) >= timedFrom {
		b.f.open()
	}
	for _, x := range b.given {
		b.free = slices.DeleteFunc(b.free, func(r Physical) bool { return r == x.reg })
		if x.last == never {
			left = append(left, x)
		}
		if x.reg == RAX {
			inAX = x
		}
	}
	release(b.given, nothing)
	for i, a := range b.acts {
		freed = false
		for k := range a.onto {
			if x := a.in[k]; x.last == i {
				if a.out[k].reg, x.last = x.reg, nothing; x == inAX {
					inAX = a.out[k]
				}
			} else {
				take(a.out[k])
				b.move(x.reg, a.out[k].reg)
			}
		}
		require(!a.usesAX || inAX == nil || inAX.last < i, "AX is in use")
		release(a.in, i)
		freed = true
		for _, x := range a.out[a.onto:] {
			take(x)
		}
		a.write()
		release(a.out, i)
	}
	for _, x := range left {
		if x.reg != x.want {
			require(!slices.ContainsFunc(left, func(y *datum) bool { return y.reg == x.want }), "two data are left in one register")
			b.move(x.reg, x.want)
			x.reg = x.want
		}
		if !x.general() {
			remain = append(remain, index(x.want))
		}
	}
	if len(b.acts) >= timedFrom {
		b.shorten()
		b.f.close(fmt.Sprint(b.f.unit, b.pieces[b.f.unit]), remain)
		b.pieces[b.f.unit]++
	}
	b.acts = nil
}

// shorten points registers to the stretches of 256 bytes behind DI that are used most, since offsets of a byte make
// shorter code. No access crosses a border, so gen/order.go still sees which meet.
func (b *block) shorten() {
	p, count := b.f.piece, map[int]int{}
	b.f.flush()
	stretch := func(x Op) int {
		if m, ok := x.(Mem); ok && m.Base == RDI {
			return m.Disp / 256
		}
		return nothing
	}
	for _, h := range p.list {
		for _, x := range h.Operands {
			if m, ok := x.(Mem); ok {
				require(stretch(x) == stretch(m.Offset(8*touched(h.Instruction)-1)), "an access crosses a border")
			}
			count[stretch(x)]++
		}
	}
	delete(count, nothing)
	for _, r := range b.pointers {
		most := slices.MaxFunc(slices.Sorted(maps.Keys(count)), func(i, j int) int { return count[i] - count[j] })
		delete(count, most)
		for _, h := range p.list {
			for _, list := range [][]Op{h.Operands, h.Inputs, h.Outputs} {
				for i, x := range list {
					if stretch(x) == most {
						list[i] = byteAt(x.(Mem).Disp-256*most-128, r)
					}
				}
			}
		}
		b.f.piece = nil
		b.f.LEAQ(byteAt(256*most+128, RDI), r)
		b.f.flush()
		b.f.piece = p
	}
}
