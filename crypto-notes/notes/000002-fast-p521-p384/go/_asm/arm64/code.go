package main

import (
	"cmp"
	"fmt"
	"math/big"
	"regexp"
	"slices"
	"strings"
)

// A stream is straight code on one file of registers: the general ones, which hold a word, or the vector ones, which hold
// a word of each of two elements. It is written on values, and lines gives these registers.
type stream struct {
	pair  bool
	neon  bool // for cores without SVE2
	steps []step
	next  string // a comment for the next step
}

// note has a comment written beside the next instruction.
func (s *stream) note(format string, args ...any) { s.next = ": " + fmt.Sprintf(format, args...) }

// A value lives in a register, at an address, or in both.
type value struct {
	name string // in comments and in the listing
	reg  int    // −1 if none
	at   string // where it can be loaded, or empty
	kept bool   // at is a place for spills
	uses []int
	form form // see ranges.go
	top  form // of the high halves, if it is cut in halves
}

func (x *value) is(f form) *value {
	x.form = f
	return x
}

// A step is an instruction. In its text %[1]d is the number of the result's register and %[2]d and on are those of in.
type step struct {
	text  string
	out   *value
	in    []*value
	inout bool   // the result takes the place of in[0]
	note  string // follows the name of the result
}

// emit adds a step, in the text for words or in that for pairs. The result of step n is named wn or pn. inout counts on
// pairs only, where the instructions that accumulate have no third operand.
func (s *stream) emit(word, pair string, inout bool, in ...*value) *value {
	out := &value{name: fmt.Sprint("w", len(s.steps)), reg: -1}
	if s.pair {
		word, out.name = pair, fmt.Sprint("p", len(s.steps))
	}
	s.steps, s.next = append(s.steps, step{word, out, in, inout && s.pair, s.next}), ""
	return out
}

// load is the word, or the two, at an address, or a constant. It is no step: lines loads it when it is needed, and again
// if it has lost its register. Nothing may be stored there before its last use.
func (s *stream) load(name, format string, args ...any) *value {
	return &value{name: name, reg: -1, at: fmt.Sprintf(format, args...)}
}

// store writes limbs to the planes, at bytes behind the address in to, or behind R0 if that is nil.
func (s *stream) store(limbs []*value, to *value, at int) {
	for k, x := range limbs {
		if to == nil {
			s.steps = append(s.steps, step{text: fmt.Sprintf("FMOVQ F%%[2]d, %d(R0) // limb %d of the pair", at+stride*k, k), in: []*value{x}})
		} else {
			s.steps = append(s.steps, step{text: fmt.Sprintf("MOVD R%%[2]d, %d(R%%[3]d) // limb %d of product %d", at+stride*k, k, 2+at/8), in: []*value{x, to}})
		}
	}
}

// keep has the values in registers at the end.
func (s *stream) keep(x []*value) { s.steps = append(s.steps, step{in: x}) }

func (s *stream) constant(x uint64) *value {
	if !s.pair {
		return s.load("", "$%#x", x).is(form{{}: big.NewRat(int64(x), 1)})
	}
	return s.emit("", fmt.Sprintf("VMOVQ $%#x, $%#[1]x, V%%[1]d", x), false).is(form{{}: big.NewRat(int64(x), 1)})
}

// add returns x + y. A nil y is zero.
func (s *stream) add(x, y *value) *value {
	if y == nil {
		return x
	}
	return s.emit("ADD R%[3]d, R%[2]d, R%[1]d", "VADD V%[3]d.D2, V%[2]d.D2, V%[1]d.D2", false, x, y).is(x.form.plus(power(0), y.form))
}

func (s *stream) sub(x, y *value) *value {
	return s.emit("SUB R%[3]d, R%[2]d, R%[1]d", "VSUB V%[3]d.D2, V%[2]d.D2, V%[1]d.D2", false, x, y).is(x.form.plus(big.NewRat(-1, 1), y.form))
}

// and takes a mask y.
func (s *stream) and(x, y *value) *value {
	out := s.emit("AND R%[3]d, R%[2]d, R%[1]d", "VAND V%[3]d.B16, V%[2]d.B16, V%[1]d.B16", false, x, y)
	return out.is(x.form.cut(func() span { return span{new(big.Rat), y.form.fits(64, "mask").hi} }))
}

func (s *stream) xor(x, y *value) *value {
	return s.emit("EOR R%[3]d, R%[2]d, R%[1]d", "VEOR V%[3]d.B16, V%[2]d.B16, V%[1]d.B16", false, x, y)
}

func (s *stream) shl(x *value, n int) *value {
	return s.emit(fmt.Sprintf("LSL $%d, R%%[2]d, R%%[1]d", n), fmt.Sprintf("VSHL $%d, V%%[2]d.D2, V%%[1]d.D2", n), false, x).is(form{}.plus(power(n), x.form))
}

// addShl returns x + y·2^n. On pairs ADR of SVE, made for addresses, does it in one instruction.
func (s *stream) addShl(x, y *value, n int) *value {
	if s.pair && n > 3 {
		panic("ADR shifts by three at most")
	}
	return s.emit(fmt.Sprintf("ADD R%%[3]d<<%d, R%%[2]d, R%%[1]d", n), fmt.Sprintf("ZADR(%d, %%[3]d, %%[2]d, %%[1]d)", n), false, x, y).is(x.form.plus(power(n), y.form))
}

// subShl returns x − y·2^n.
func (s *stream) subShl(x, y *value, n int) *value {
	if s.pair {
		return s.sub(x, s.shl(y, n))
	}
	return s.emit(fmt.Sprintf("SUB R%%[3]d<<%d, R%%[2]d, R%%[1]d", n), "", false, x, y).is(x.form.plus(new(big.Rat).Neg(power(n)), y.form))
}

// addSar returns x + ⌊y/2^n⌋.
func (s *stream) addSar(x, y *value, n int) *value {
	out := s.emit(fmt.Sprintf("ADD R%%[3]d->%d, R%%[2]d, R%%[1]d", n), fmt.Sprintf("SSRA(%d, %%[3]d, %%[1]d)", n), true, x, y)
	return out.is(x.form.plus(power(0), y.form.cut(func() span { return y.form.fits(64, "carry").over(n) })))
}

// join32 returns the low halves of x and y, that of y on top.
func (s *stream) join32(x, y *value) *value {
	out := s.emit("BFI $32, R%[3]d, $32, R%[1]d", "VTRN1 V%[3]d.S4, V%[2]d.S4, V%[1]d.S4", false, x, y)
	s.steps[len(s.steps)-1].inout = !s.pair // BFI writes into x
	return out.is(x.form.cut(func() span { return between(-1<<63, 1<<63-1) }))
}

// mulLow returns sum + x·y modulo 2^64. A nil sum is zero.
func (s *stream) mulLow(sum, x, y *value) *value {
	if sum == nil {
		return s.emit("MUL R%[3]d, R%[2]d, R%[1]d", "ZMUL(%[3]d, %[2]d, %[1]d)", false, x, y).is(form{}.add(power(0), x.form, y.form))
	}
	return s.emit("MADD R%[4]d, R%[2]d, R%[3]d, R%[1]d", "ZMLA(%[4]d, %[3]d, %[1]d)", true, sum, x, y).is(sum.form.plus(power(0), form{}.add(power(0), x.form, y.form)))
}

// mulHigh returns sum + x·y/2^64 rounded down on words, and sum + x·y/2^63 rounded to the nearest on pairs. There
// SQRDMLAH is the one instruction that adds a high product to a sum. It saturates, which the check of ranges excludes.
func (s *stream) mulHigh(sum, x, y *value) *value {
	x.form.fits(64, "factor")
	y.form.fits(64, "factor")
	high := form{}.add(power(-64), x.form, y.form).plus(power(0), number(between(-1, 0)))
	if s.pair {
		high = form{}.add(power(-63), x.form, y.form).plus(power(-1), number(between(-1, 1)))
		high.fits(64, "high product")
	}
	if sum == nil {
		return s.emit("SMULH R%[3]d, R%[2]d, R%[1]d", "ZSQRDMULH(%[3]d, %[2]d, %[1]d)", false, x, y).is(high)
	}
	if !s.pair {
		return s.add(sum, s.mulHigh(nil, x, y))
	}
	sum.form.fits(64, "high sum") // which saturates
	high = sum.form.plus(power(0), high)
	high.fits(64, "high sum")
	return s.emit("", "ZSQRDMLAH(%[4]d, %[3]d, %[1]d)", true, sum, x, y).is(high)
}

// product says whether st multiplies pairs.
func (st step) product() bool {
	name, _, _ := strings.Cut(st.text, "(")
	return slices.Contains(strings.Fields("ZMUL ZMLA ZSQRDMULH ZSQRDMLAH SMULL SMULL2 SMLAL SMLAL2"), name)
}

// The general registers that streams may use. R0 to R3 hold addresses, R18 and R28 to R30 are not ours, and R26 is not
// used. The assembler overwrites R27, and a linker R16 and R17 in calls and jumps between functions, which streams do
// not have.
var wordRegisters = []int{4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25}

const never = 1 << 30

// after returns the first step from the given one on that reads x.
func (x *value) after(from int) int {
	if i, _ := slices.BinarySearch(x.uses, from); i < len(x.uses) {
		return x.uses[i]
	}
	return never
}

// A file hands out registers and writes the loads and stores that this takes.
type file struct {
	registers         []int
	move, load, store string
	places            []string // for spills and free
	reused            int      // the first so many have served before: they are taken first, the oldest first
	holds             map[int]*value
	text              []string
}

func (f *file) write(format string, args ...any) {
	f.text = append(f.text, fmt.Sprintf(format, args...))
}

// take gives v a register. If none is free, the value that is needed last, from step now on, gives up its own and is
// stored, unless it can be loaded again: then it counts as twice as far.
func (f *file) take(v *value, now int, busy []*value) {
	best, far := -1, -1
	for _, r := range f.registers {
		d := 2 * never
		if x := f.holds[r]; slices.Contains(busy, x) {
			continue
		} else if x != nil {
			if d = x.after(now) - now; x.at != "" {
				d *= 2
			}
		}
		if d > far {
			best, far = r, d
		}
	}
	if x := f.holds[best]; x != nil {
		if x.reg = -1; x.at == "" {
			if len(f.places) == 0 {
				panic(fmt.Sprint("more than ", spills, " values to spill at step ", now))
			}
			x.at, x.kept, f.places, f.reused = f.places[0], true, f.places[1:], max(f.reused-1, 0)
			f.write(f.store+" // spill %s", best, x.at, x.name)
		}
	}
	f.holds[best], v.reg = v, best
}

func (f *file) fetch(x *value, now int, busy []*value) {
	f.take(x, now, busy)
	if f.write(f.load, x.at, x.reg); x.name != "" {
		f.text[len(f.text)-1] += " // " + x.name
	}
}

// release frees the register and the place of x if no step from the given one on reads it.
func (f *file) release(x *value, from int) {
	if x.after(from) == never && f.holds[x.reg] == x {
		if delete(f.holds, x.reg); x.kept {
			f.places = slices.Insert(f.places, f.reused, x.at)
			f.reused++
		}
	}
}

// listing returns the steps as they were written, before the schedule, with names in place of registers.
func (s *stream) listing() (text []string) {
	for _, st := range s.steps {
		operands := []any{""}
		if st.out != nil {
			operands[0] = st.out.name
		}
		for _, x := range st.in {
			operands = append(operands, cmp.Or(x.name, x.at))
		}
		if st.text == "" {
			text = append(text, strings.TrimSpace(fmt.Sprintln(append([]any{"// keeps"}, operands[1:]...)...)))
			continue
		}
		format := regexp.MustCompile(`[RVF]?(%\[\d\])d`).ReplaceAllString(st.text, "${1}s")
		if st.inout {
			format += " // onto %[2]s" + st.note
		} else if st.note != "" {
			format += " //" + st.note[1:]
		}
		text = append(text, fmt.Sprintf(format, operands...))
	}
	return text
}

// lines returns the instructions with registers, each with the name of the value that it makes, loads or spills, but
// for constants on words. Only pairs are scheduled. TestReplay checks the text against the listing.
func (s *stream) lines() []string {
	f := &file{registers: wordRegisters, move: "MOVD R%d, R%d", load: "MOVD %s, R%d", store: "MOVD R%d, %s", holds: map[int]*value{}}
	spill, size := wordSpill, 8
	if s.pair {
		f.registers, f.move, f.load, f.store = nil, "VMOV V%d.B16, V%d.B16", "FMOVQ %s, F%d", "FMOVQ F%d, %s"
		spill, size = pairSpill, 16
		for r := range 32 {
			f.registers = append(f.registers, r)
		}
		s.schedule()
	}
	for i := range spills {
		f.places = append(f.places, fmt.Sprintf("%d(R3)", spill+size*i))
	}
	for i, st := range s.steps {
		for _, x := range st.in {
			x.uses = append(x.uses, i)
		}
	}
	for i, st := range s.steps {
		for _, later := range s.steps[i:min(i+8, len(s.steps))] { // loads come up to 8 steps early while registers are free
			for _, x := range later.in {
				if x.reg < 0 && x.at != "" && len(f.holds) < len(f.registers)-1 {
					f.fetch(x, i, nil)
				}
			}
		}
		numbers := []any{0}
		for _, x := range st.in {
			if x.reg < 0 {
				f.fetch(x, i, st.in)
			}
			numbers = append(numbers, x.reg)
		}
		if st.inout && st.in[0].after(i+1) != never { // in[0] is needed later, which no unit has at present
			f.take(st.out, i, st.in)
			f.write(f.move+" // copy %s", st.in[0].reg, st.out.reg, st.in[0].name)
		}
		for _, x := range st.in {
			f.release(x, i+1)
		}
		if st.inout && st.out.reg < 0 {
			st.out.reg, f.holds[st.in[0].reg] = st.in[0].reg, st.out
		} else if st.out != nil && st.out.reg < 0 {
			f.take(st.out, i+1, st.in)
		}
		if st.out != nil {
			numbers[0] = st.out.reg
			st.text += " // " + st.out.name + st.note
		}
		if st.text != "" {
			f.write(st.text, numbers...)
		}
	}
	return f.text
}

// weave spreads two lists of instructions over each other, so that the vector and the general multipliers work at once.
// Each keeps its order. They share R0 to R3, which they only read, and write to places of their own. The second ends
// when 87% of the first are written, a share chosen by timing steps on Neoverse V2.
func weave(a, b []string) (text []string) {
	for i, j := 0, 0; i < len(a) || j < len(b); {
		if j == len(b) || i < len(a) && 115*i*len(b) <= 100*j*len(a) {
			text, i = append(text, a[i]), i+1
		} else {
			text, j = append(text, b[j]), j+1
		}
	}
	return text
}

// schedule orders the steps of pairs for a core that starts so many products and other instructions a cycle. Each cycle
// takes the first steps whose operands are ready among the first `window` steps left. Stores keep their places behind all before
// them. The numbers, with latencies of five cycles for products and three for the rest, were chosen by timing
// (BenchmarkTrios) and bear on speed alone. The schedule gains most on cores with two vector pipes and in NEON.
func (s *stream) schedule() {
	window, products, others, early := 16, 1, 2, 0
	if s.neon {
		window, products, others, early = 40, 2, 1, 3 // a sum of products is handed on three cycles early
	}
	left, ready, made := s.steps, map[*value]int{}, map[*value]bool{}
	for _, st := range left {
		made[st.out] = true
	}
	s.steps = nil
	for cycle := 0; len(left) > 0; cycle++ {
		products, others := products, others
		for i := 0; i < min(window, len(left)); i++ {
			st, room, latency := left[i], &others, 3
			if st.product() {
				room, latency = &products, 5
			}
			ok := *room > 0 && (st.out != nil || i == 0)
			for _, x := range st.in {
				at, done := ready[x]
				if st.product() && st.inout && x == st.in[0] {
					at -= early
				}
				ok = ok && (!made[x] || done && at <= cycle)
			}
			if st.inout { // after the others that read what it overwrites
				ok = ok && !slices.ContainsFunc(left[:i], func(t step) bool { return slices.Contains(t.in, st.in[0]) })
			}
			if ok {
				*room--
				ready[st.out] = cycle + latency
				s.steps, left, i = append(s.steps, st), slices.Delete(left, i, i+1), i-1
			}
		}
	}
}
