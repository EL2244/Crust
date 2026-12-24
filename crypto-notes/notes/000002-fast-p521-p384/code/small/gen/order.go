package main

import (
	"fmt"
	"os"
	"slices"
	"strings"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// Some straight pieces of x86 code run in an order that was found by timing (tools/order, chapter 12). A line of
// gen/orders.txt names a piece and lists its instructions by their numbers in the generator's order. timed refuses a
// list in which an instruction stands before one that it needs, so the list bears on speed alone. With PLAIN=1 the
// order stays that of the generator, which is the text to read first. −1 is the place of a pause, which only
// times384plane may have, since it branches on BP, and −n that of n moves without effect.
var orders = func() map[string][]int {
	found := map[string][]int{}
	text, err := os.ReadFile("gen/orders.txt")
	require(err == nil, "gen/orders.txt is missing")
	for _, line := range strings.Split(strings.TrimSpace(string(text)), "\n") {
		words := strings.Fields(line)
		for _, w := range words[1:] {
			n := 0
			fmt.Sscan(w, &n)
			found[words[0]] = append(found[words[0]], n)
		}
	}
	return found
}()

// A held instruction waits for its place. Where registers are chosen again, values has a number for the content of each
// vector register among its operands, and fresh says that the last begins here.
type held struct {
	*ir.Instruction
	remark string
	notes  []string
	needs  []int
	values []int
	fresh  bool
}

// A piece is the code between begin and end of timed. arrive and remain map values to the registers in which they come
// and have to stay.
type piece struct {
	list           []*held
	notes          []string
	arrive, remain map[int]int
	sixteen        bool // without AVX-512 there are no more vector registers
}

// timed writes a piece in its order. If remain is not nil, vector registers are chosen again, and it lists those that
// are read behind the piece.
func (f *file) timed(name string, remain []int, write func()) {
	f.open()
	write()
	f.close(name, remain)
}

func (f *file) open() {
	f.flush()
	f.piece = &piece{arrive: map[int]int{}, remain: map[int]int{}, sixteen: !f.forIFMA}
}

func (f *file) close(name string, remain []int) {
	f.flush()
	p := f.piece
	f.piece = nil
	if remain != nil {
		p.number(remain)
	}
	p.link(remain != nil)
	order := orders[name]
	if dir := os.Getenv("PIECES"); dir != "" {
		p.describe(dir, name)
		f.line("L%s_begin:", name)
		defer f.line("L%s_end:", name)
	}
	if order == nil || os.Getenv("PLAIN") != "" {
		for _, h := range p.list {
			for _, note := range h.notes {
				f.note("%s", note)
			}
			f.put(h.Instruction, h.remark)
		}
		return
	}
	all := order
	order = slices.DeleteFunc(slices.Clone(order), func(n int) bool { return n < 0 })
	require(len(order) == len(p.list), "the order of "+name+" is for other code")
	done := make([]bool, len(order))
	for _, n := range order {
		require(!done[n] && !slices.ContainsFunc(p.list[n].needs, func(k int) bool { return !done[k] }), "the order of "+name+" is wrong")
		done[n] = true
	}
	if remain != nil {
		p.registers(order)
	}
	f.note("in the order %s of gen/orders.txt; PLAIN=1 writes that of the generator", name)
	for place, n := range all {
		if n == -1 {
			require(!slices.ContainsFunc(p.list, func(h *held) bool { return h.Opcode[0] != 'V' }), "a fence among flags")
			require(name == "times384plane", "a pause where BP may hold a secret")
			pause(f, place+1)
			continue
		}
		if n < 0 { // moves without effect, which keep the core from taking in work ahead of time
			require(!p.sixteen, "a move of 512 bits without AVX-512")
			f.line("\t.rept %d\n\tvmovdqa64 %%zmm0, %%zmm0\n\t.endr", -n)
			continue
		}
		f.put(p.list[n].Instruction, p.list[n].remark)
	}
}

func inLanes(x Op) bool {
	r, ok := x.(Register)
	return ok && r.Kind() == KindVector
}

func index(x Op) int { return int(x.(Physical).PhysicalIndex()) }

// zeroes says whether the instruction clears a register, whatever it held.
func zeroes(i *ir.Instruction) bool {
	return strings.Contains(i.Opcode, "XOR") && len(slices.Compact(slices.Clone(i.Operands))) == 1
}

// number follows the vector registers. A result in place, as of a sum of products or under a mask, keeps its number.
func (p *piece) number(remain []int) {
	now, count := map[int]int{}, 0
	for _, h := range p.list {
		last := h.Operands[len(h.Operands)-1]
		h.fresh = inLanes(last) && (zeroes(h.Instruction) || slices.Contains(h.Outputs, last) && !inPlace(h.Instruction))
		for k, x := range h.Operands {
			if !inLanes(x) {
				continue
			}
			_, known := now[index(x)]
			if begins := h.fresh && (k == len(h.Operands)-1) != zeroes(h.Instruction) && (k == 0 || !zeroes(h.Instruction)); begins || !known {
				if now[index(x)], count = count, count+1; !begins {
					p.arrive[count-1] = index(x)
				}
			}
			h.values = append(h.values, now[index(x)])
		}
	}
	for _, r := range remain {
		_, touched := now[r]
		require(touched, "a register that remains is not in the piece")
		p.remain[now[r]] = r
	}
}

// inPlace says whether the result depends on what its register held. avo lists such a register among the inputs once
// more than it stands among the sources.
func inPlace(i *ir.Instruction) bool {
	last, more := i.Operands[len(i.Operands)-1], 0
	for _, x := range i.Inputs {
		more += oneIf(x == last)
	}
	for _, x := range i.Operands[:len(i.Operands)-1] {
		more -= oneIf(x == last)
	}
	return more > 0
}

// Flags count as two words, the carry and the others. keepFlags lists the instructions on general registers that leave
// both alone. Flags do not outlive a piece.
const carryFlag, otherFlags = 0, 1

var carryReaders = strings.Fields("ADCQ ADCXQ CMOVQCC CMOVQCS SBBQ")
var keepFlags = strings.Fields("CALL LEAL LEAQ MOVBQSX MOVL MOVQ MULXQ PREFETCHW RORXQ SARXQ")

func readsFlags(i *ir.Instruction, word int) bool {
	if word == carryFlag {
		return slices.Contains(carryReaders, i.Opcode)
	}
	return i.Opcode == "ADOXQ" || strings.HasPrefix(i.Opcode, "CMOV") && !readsFlags(i, carryFlag)
}
func writesFlags(i *ir.Instruction, word int) bool {
	require(!strings.Contains(i.Opcode, "PTEST") && !strings.Contains(i.Opcode, "RTEST") || IsK(i.Operands[len(i.Operands)-1]) && i.Opcode[0] == 'V', "a test of lanes")
	kept := [][]string{carryFlag: {"ADOXQ", "DECL", "DECQ"}, otherFlags: {"ADCXQ"}}[word]
	return !strings.ContainsRune("VK", rune(i.Opcode[0])) && !strings.HasPrefix(i.Opcode, "CMOV") &&
		!slices.Contains(keepFlags, i.Opcode) && !slices.Contains(kept, i.Opcode)
}

// link finds what each instruction needs: it stays behind the writers of what it reads, and behind the readers and
// writers of what it writes. Two things are free. Products that are added to one sum, with no other use of the sum
// between them, may trade places, since sums wrap. And flags that nothing reads only have to stay out of the way of those
// that are read. Addresses with different bases are taken not to overlap (see store in graph.go); one with an index may
// be any word behind its base. Nothing passes a call.
func (p *piece) link(byValue bool) {
	writers, readers, before := map[any][]int{}, map[any][]int{}, map[any][]int{}
	moving := map[Register]bool{} // bases that have an index somewhere
	for _, h := range p.list {
		for _, x := range h.Operands {
			if m, ok := x.(Mem); ok && m.Index != nil && !strings.HasPrefix(h.Opcode, "LEA") {
				moving[m.Base] = true
			}
		}
	}
	for n, h := range p.list {
		var reads, writes []any
		name := func(r Register) any {
			if !byValue || !inLanes(r) {
				return r.ID()
			}
			vectors := slices.DeleteFunc(slices.Clone(h.Operands), func(x Op) bool { return !inLanes(x) })
			return h.values[slices.IndexFunc(vectors, func(x Op) bool { return index(x) == index(r) })]
		}
		for _, r := range h.InputRegisters() {
			if r != StaticBase && !zeroes(h.Instruction) {
				reads = append(reads, name(r))
			}
		}
		for _, r := range h.OutputRegisters() {
			if writes = append(writes, name(r)); byValue && inLanes(r) {
				writes[len(writes)-1] = h.values[len(h.values)-1]
			}
		}
		for _, x := range h.Operands {
			if m, ok := x.(Mem); ok && m.Symbol.Name == "" && !slices.Contains([]string{"LEAL", "LEAQ", "PREFETCHW"}, h.Opcode) {
				if stores := slices.Contains(h.Outputs, x); stores && moving[m.Base] {
					writes = append(writes, Mem{Base: m.Base, Scale: 1})
				} else if moving[m.Base] {
					reads = append(reads, Mem{Base: m.Base, Scale: 1})
				}
				for word := range touched(h.Instruction) + oneIf(m.Disp&7 != 0) {
					at := Mem{Base: m.Base, Disp: m.Disp&^7 + 8*word}
					if slices.Contains(h.Outputs, x) {
						writes = append(writes, at)
					} else {
						reads = append(reads, at)
					}
				}
			}
		}
		adds := strings.HasPrefix(h.Opcode, "VPMADD") && !slices.Contains(h.Operands[:2], h.Operands[2])
		for _, x := range reads {
			if !adds || x != writes[0] {
				h.needs, readers[x], before[x] = append(h.needs, writers[x]...), append(readers[x], n), nil
			}
		}
		for _, x := range writes {
			if adds && before[x] != nil {
				h.needs, writers[x] = append(h.needs, before[x]...), append(writers[x], n)
				continue
			}
			earlier := slices.DeleteFunc(slices.Concat(writers[x], readers[x]), func(k int) bool { return k == n })
			h.needs, writers[x], readers[x], before[x] = append(h.needs, earlier...), []int{n}, nil, nil
			if adds {
				before[x] = append([]int{}, earlier...)
			}
		}
	}
	setter := [2]int{nothing, nothing}
	for n, h := range p.list {
		for k, other := range p.list {
			call := h.Opcode == "CALL" && k != n
			// Prefetches stay where they are spread.
			fixed := call || h.Opcode == "PREFETCHW" && max(k-n, n-k) > 40 && other.Opcode == "BZHIQ"
			// The setter of flags that h reads comes last of the writers before h, and later writers wait for h.
			for word, first := range setter {
				if flags := readsFlags(h.Instruction, word) && writesFlags(other.Instruction, word) && k != n; flags && k < first {
					p.list[first].needs = append(p.list[first].needs, k)
				} else {
					fixed = fixed || flags
				}
			}
			if fixed && k < n {
				h.needs = append(h.needs, k)
			} else if fixed {
				other.needs = append(other.needs, n)
			}
		}
		for word := range setter {
			if writesFlags(h.Instruction, word) {
				setter[word] = n
			}
		}
	}
}

// touched is how many words of eight bytes an instruction may touch at its address.
func touched(i *ir.Instruction) int {
	if i.Opcode[0] != 'V' || i.Opcode == "VPBROADCASTQ" || slices.Contains(i.Suffixes, "BCST") {
		return 1
	}
	return int(slices.MaxFunc(i.Registers(), func(a, b Register) int { return int(a.Size()) - int(b.Size()) }).Size() / 8)
}

// short says whether the instruction has a shorter form on the first sixteen registers.
func short(i *ir.Instruction) bool {
	plain := len(i.Suffixes) == 0 && !slices.ContainsFunc(i.Operands, func(x Op) bool { return IsK(x) || IsZMM(x) })
	if (i.Opcode == "VPSLLQ" || i.Opcode == "VPSRLQ") && IsMem(i.Operands[1]) {
		return false
	}
	return plain && slices.Contains(strings.Fields("VMOVDQU VMOVDQU64 VPADDQ VPBROADCASTQ VPERMQ VPSLLQ VPSLLVQ VPSRLQ VPSUBQ"), i.Opcode)
}

// registers gives each value the lowest register that is free, one of the upper sixteen first if most of its
// instructions have no short form, and none that a value has to remain in before this one ends.
func (p *piece) registers(order []int) {
	last, begins, gain, at := map[int]int{}, map[int]int{}, map[int]int{}, map[int]int{}
	for place, n := range order {
		for _, v := range p.list[n].values {
			last[v], gain[v] = place, gain[v]+2*oneIf(short(p.list[n].Instruction))-1
		}
		if h := p.list[n]; h.fresh {
			begins[h.values[len(h.values)-1]] = place
		}
	}
	var taken [32]bool
	for r := 16; r < 32; r++ {
		taken[r] = p.sixteen
	}
	for v, r := range p.arrive {
		at[v], taken[r] = r, true
	}
	for v := range p.remain {
		last[v] = never
	}
	for place, n := range order {
		h := p.list[n]
		for _, v := range h.values {
			if r, has := at[v]; has && last[v] == place {
				taken[r] = false
			}
		}
		if h.fresh {
			v, barred := h.values[len(h.values)-1], taken
			for w, r := range p.remain {
				barred[r] = barred[r] || place < begins[w] && begins[w] < last[v]
			}
			r, fixed := p.remain[v]
			if !fixed {
				if r = slices.Index(barred[:], false); gain[v] < 0 && slices.Contains(barred[16:], false) {
					r = 16 + slices.Index(barred[16:], false)
				}
			}
			require(r >= 0 && !taken[r], "no register is free")
			at[v], taken[r] = r, true
		}
		h.rename(at)
	}
}

// rename puts the registers in, and picks the form of a move that fits them.
func (h *held) rename(at map[int]int) {
	k := 0
	for j, x := range h.Operands {
		if inLanes(x) {
			h.Operands[j] = Vector.Lookup(Index(at[h.values[k]]), map[uint]Spec{16: S128, 32: S256, 64: S512}[x.(Register).Size()])
			k++
		}
	}
	if strings.HasPrefix(h.Opcode, "VMOVDQU") && short(h.Instruction) {
		h.Opcode, h.ISA = "VMOVDQU64", []string{"AVX512F", "AVX512VL"}
		if at[h.values[0]] < 16 {
			h.Opcode, h.ISA = "VMOVDQU", []string{"AVX"}
		}
	}
}

// describe writes what tools/order needs: the text, values and needs of each instruction.
func (p *piece) describe(dir, name string) {
	var text strings.Builder
	pairs := func(m map[int]int) (list []int) {
		for v, r := range m {
			list = append(list, v, r)
		}
		return list
	}
	fmt.Fprintf(&text, "%d\n%s\n%s\n", oneIf(p.sixteen), listed(pairs(p.arrive)), listed(pairs(p.remain)))
	for _, h := range p.list {
		fmt.Fprintf(&text, "%s;%d %d;%s;%s\n", strings.Join(viaAX(h.Instruction), "|"), oneIf(h.fresh), oneIf(short(h.Instruction)), listed(h.values), listed(h.needs))
	}
	require(os.WriteFile(dir+"/"+name, []byte(text.String()), 0o644) == nil, "cannot write to "+dir)
}
