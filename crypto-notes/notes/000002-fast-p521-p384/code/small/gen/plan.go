package main

import (
	"cmp"
	"fmt"
	"maps"
	"os"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// A plan is straight code for AArch64, written on values in place of registers. write orders the instructions for
// Neoverse V2, whose queues are short, and then gives each value a register. With PLAIN=1 in the environment the order
// stays that of the generator, part after part, which is the text to read first (make check-plain tests it).
//
// replay checks the new order against what link found, and assign each register and slot where it is read. Nothing here
// checks link itself, or the places given to load and store. Numbers of cycles, ports and passes bear on speed alone.
type plan struct {
	pace    pace
	held    map[any]stored // what was last stored at a place
	list    []*instr
	neon    bool   // without SVE2 (pairs384.go)
	scratch int    // bytes of the scratch that are handed out
	order   string // its name; see ordered
	small   bool   // ordered for Neoverse N1

	pointers map[string]*planned // addresses that text names as registers
	behind   string              // the one place of all that lies behind them

	outside    map[int]*planned // see lent
	busy, idle []int            // general registers that the text names, and those of the unit that it may take
	forward    int              // cycles from a store to its load, for speed alone
	jobs       [][]*instr       // see spread
	aligned    int              // if mem is moved by four bytes: where sp finds a whole word within the slot at 0
	apart      []gap            // for speed alone
	from, to   int              // the ends of the scratch, if it is not that of the machine
	wait       int              // cycles that instructions on vectors may wait in the queues
	parts
}

// A gap keeps an instruction so many cycles behind another.
type gap struct {
	first, then *instr
	cycles      int
}

// A planned value is set by one instruction. Its extent holds it, or each of its lanes, as a signed integer.
type planned struct {
	extent
	vector  bool
	address bool     // never spilled
	ends    bool     // lent until its last use
	home    *planned // the first of the values that share its register
	name    string   // for remarks
	by      *instr
}

// An instr has an @ in its text for the number of a register: those of out, then those of in. If inPlace, the result
// takes the register of in[0], and the two have one @.
type instr struct {
	text          string
	pipe          pipe
	out, in       []*planned
	inPlace       bool
	places        []any          // in memory, of a load or a store
	after, before map[*instr]int // cycles between the starts
	start         int
	finds         map[any]*instr // the last stores to its places, in the order of the text
	part          *part
	remark        string
}

// A pipe is a kind of instruction: how many start in a cycle, the cycles to the result, and the ports that it takes.
type pipe struct {
	name           string
	width, latency int
	chained        int // the latency to one of the same kind that adds to the result
	ports          string
}

var (
	pipeProduct  = pipe{"product", 1, 5, 3, "vector ports"} // of 64 bits, in SVE2
	pipeLimbs    = pipe{"limbs", 2, 4, 4, "vector ports"}   // products of 32 bits, in NEON
	pipeShift    = pipe{"shift", 2, 2, 2, "vector ports"}
	pipeShiftAdd = pipe{"shift", 2, 4, 4, "vector ports"}
	pipeVector   = pipe{"vector", 4, 2, 2, "vector ports"}
	pipeMul      = pipe{"mul", 2, 3, 3, "mul ports"} // also sums with a long shift
	pipeMadd     = pipe{"madd", 1, 2, 2, "mul ports"}
	pipeWord     = pipe{"word", 4, 1, 1, "word ports"}
	pipeLoad     = pipe{"load", 3, 6, 6, "load ports"}
	pipeStore    = pipe{"store", 2, 1, 1, "store ports"}
	armPorts     = map[string]int{"vector ports": 4, "mul ports": 2, "word ports": 4, "load ports": 3, "store ports": 2}
)

// Neoverse N1 has one pipe for products in lanes, which hands sums on at once, and another for shifts.
var (
	smallPorts  = map[string]int{"vector ports": 2, "mul ports": 1, "word ports": 2, "load ports": 2, "store ports": 1}
	smallWidths = map[string]int{"limbs": 1, "shift": 1}
)

// A cell is a place in the scratch that is stored to once. It gets its offset, for the $ in the text, when the order is
// known, and is handed on after its last load.
type cell struct{ at, loads int }

// room hands out bytes of the scratch, and returns their offset in the memory.
func (p *plan) room(bytes int) int {
	p.scratch += bytes
	from, to := p.ends()
	if from+p.scratch > to {
		panic("the scratch is full")
	}
	return from + p.scratch - bytes
}

func (p *plan) ends() (from, to int) {
	if p.to == 0 {
		return scratchAt, fieldAt
	}
	return p.from, p.to
}

func (p *plan) add(s *instr) {
	s.part, p.list = p.now, append(p.list, s)
	for _, x := range s.out {
		x.by = s
	}
}

// called names a value for the remarks, and says so beside the instruction that makes it.
func (x *planned) called(format string, args ...any) *planned {
	switch {
	case x.name != "":
		x.by.remark += " = "
	case x.by.remark != "":
		x.by.remark += " → "
	}
	x.name = fmt.Sprintf(format, args...)
	x.by.remark += x.name
	return x
}

// after names a value by its operands, and says is a remark alone. Both keep silent if spelled has no text.
func (x *planned) after(text string, operands ...*planned) *planned {
	if name := spelled(text, operands...); name != "" {
		x.called("%s", name)
	}
	return x
}

func (x *planned) says(text string, operands ...*planned) *planned {
	x.by.remark = spelled(text, operands...)
	return x
}

var aSum = regexp.MustCompile(`^([^()]|\([^()]*\))*[+−]`) // with a sign outside parentheses

// spelled puts the names of the operands for the @ in text, sums in parentheses but before +. It is empty if a name is
// missing.
func spelled(text string, operands ...*planned) string {
	pieces := strings.Split(text, "@")
	text = pieces[0]
	for i, y := range operands {
		name := y.name
		if name == "" {
			return ""
		} else if aSum.MatchString(name) && (text != "" || !strings.HasPrefix(pieces[i+1], "+")) {
			name = "(" + name + ")"
		}
		text += name + pieces[i+1]
	}
	return text
}

// described is the name, or in brackets the remark of the instruction that made x.
func (x *planned) described() string {
	if x.name == "" && x.by != nil && x.by.remark != "" {
		return "[" + x.by.remark + "]"
	}
	return cmp.Or(x.name, "a value")
}

// numbered names limbs.
func numbered(name string, x []*planned) []*planned {
	for k, limb := range x {
		limb.called("%s%d", name, k)
	}
	return x
}

// lent is a vector register that holds its value before and after the plan.
func (p *plan) lent(r int) *planned {
	if p.outside[r] == nil {
		p.outside[r] = &planned{vector: true, address: true}
		p.outside[r].home = p.outside[r]
	}
	return p.outside[r]
}

// into leaves x in the lent register r. The instruction that makes x writes there, unless another reads x.
func (p *plan) into(r int, x *planned) {
	p.lent(r)
	s := x.by
	if s == nil || s.pipe == pipeLoad || s.inPlace || slices.ContainsFunc(p.list, func(t *instr) bool { return slices.Contains(t.in, x) }) {
		s = &instr{text: "mov v@.16b, v@.16b", pipe: pipeVector, in: []*planned{x}}
		p.add(s)
	}
	s.text, s.out = strings.Replace(s.text, "@", fmt.Sprint(r), 1), nil
}

// pointer is the address of an offset in the memory, for twice521.go.
func (p *plan) pointer(at int) *planned {
	x := p.op(pipeWord, false, extent{}, fmt.Sprintf("add x@, {mem}, #%d", at))
	x.address = true
	return x
}

// op appends an instruction with one result, and returns that.
func (p *plan) op(kind pipe, vector bool, r extent, text string, in ...*planned) *planned {
	x := &planned{extent: r, vector: vector}
	p.add(&instr{text: text, pipe: kind, out: []*planned{x}, in: in})
	return x
}

// change is op for an instruction on vector registers that changes in[0].
func (p *plan) change(kind pipe, r extent, text string, in ...*planned) *planned {
	x := p.op(kind, true, r, text, in...)
	p.list[len(p.list)-1].inPlace = true
	return x
}

// stored is what a store has left: values of this extent, one or two to a word.
type stored struct {
	extent
	halves bool
}

// inHalves tells the loads and stores of 32-bit limbs, which only twice521.go has.
func inHalves(text string) bool {
	return strings.Contains(text, " w@") || strings.HasPrefix(text, "ldpsw")
}

// load and store name the places that they touch. Those of one place stay in the order of the text, and a load has to
// expect what this plan stored there, but for what text stored.
func (p *plan) load(text string, out []*planned, places []any, address ...*planned) {
	for _, place := range places {
		for _, x := range out {
			if r, ok := p.held[place]; ok && (place == operands[0] || r.halves != inHalves(text)) {
				panic("a load of other pieces, or of an element after a store: " + text)
			} else if ok && x.lo != nil {
				r.within(x.extent)
			}
		}
	}
	p.add(&instr{text: text, pipe: pipeLoad, out: out, in: address, places: places})
}

func (p *plan) store(text string, places []any, in ...*planned) {
	if p.held == nil {
		p.held = map[any]stored{}
	}
	r, remark := in[0].extent, "stores "+in[0].described()
	for _, x := range in[1:] {
		if !x.address {
			r, remark = r.or(x.extent), remark+"; "+x.described()
		}
	}
	for _, place := range places {
		p.held[place] = stored{r, inHalves(text)}
	}
	p.add(&instr{text: text, pipe: pipeStore, in: in, places: places, remark: remark})
}

var vectorRegister = regexp.MustCompile(`\b([vqd])\d+`)

// text, for twice521.go, takes instructions in NEON that are written on registers, as weave does, and reads the registers as names of
// values. Addresses are x1, which points to the scratch, or sp, where constants lie.
func (p *plan) text(f *file, body func(*file)) {
	now := map[string]*planned{}
	collect(&file{parts: &p.parts, print: func(_ *file, op string) string {
		op, remark, _ := strings.Cut(op, " // ")
		out, in := effects(op)
		name := strings.Fields(op)[0]
		s := &instr{text: vectorRegister.ReplaceAllString(op, "$1@"), pipe: pipeVector, remark: remark}
		s.inPlace = accumulates(name)
		switch {
		case name[:2] == "ld" || name[:2] == "st":
			s.pipe = map[string]pipe{"ld": pipeLoad, "st": pipeStore}[name[:2]]
			size := map[byte]int{'q': 16, 'd': 8}[op[4]] * (1 + strings.Count(name, "p"))
			if _, base, _ := strings.Cut(op, "["); p.pointers[base[:2]] != nil {
				s.text, s.places = strings.Replace(s.text, "["+base[:2], "[x@", 1), []any{p.behind}
				defer func() { s.in = append(s.in, p.pointers[base[:2]]) }()
			} else if _, offset, ok := strings.Cut(op, "[x1, #"); ok && size > 0 {
				at, err := strconv.Atoi(strings.TrimSuffix(offset, "]"))
				if err != nil || at%8 != 0 {
					panic("text does not follow " + op)
				}
				for k := 0; k < size; k += 8 {
					s.places = append(s.places, scratchAt+at+k)
					if s.pipe == pipeStore {
						delete(p.held, scratchAt+at+k)
					}
				}
			} else if _, offset, ok := strings.Cut(op, "[x0, #"); ok && size > 0 {
				at, _ := strconv.Atoi(strings.TrimSuffix(offset, "]"))
				for k := 0; k < size; k += 8 {
					s.places = append(s.places, [2]any{"x0", at + k})
					delete(p.held, [2]any{"x0", at + k})
				}
			} else if s.pipe == pipeStore || !strings.Contains(op, "[sp, #") {
				panic("text does not follow " + op)
			}
		case strings.ContainsAny(op, "{") || strings.Contains(op, " x") || strings.Contains(op, " w") || name == "mov":
			panic("text does not follow " + op)
		case name[:2] == "sm":
			s.pipe = pipeLimbs
		case name == "ssra":
			s.pipe = pipeShiftAdd
		case strings.Contains(name, "sh"):
			s.pipe = pipeShift
		}
		for _, r := range in {
			if now[r] != nil {
				s.in = append(s.in, now[r])
			} else if vectorRegister.MatchString(r) {
				panic("nothing in " + r + ": " + op)
			}
		}
		for _, r := range out {
			if vectorRegister.MatchString(r) {
				now[r] = &planned{vector: true}
				s.out = append(s.out, now[r])
			}
		}
		p.add(s)
		return ""
	}}, body)
}

// link drops what nothing reads, copies a value that is changed in place and read later, and finds what each
// instruction has to wait for.
func (p *plan) link() {
	var kept []*instr
	read := map[*planned]bool{}
	for _, s := range slices.Backward(p.list) {
		if len(s.out) > 0 && !slices.ContainsFunc(s.out, func(x *planned) bool { return read[x] }) {
			continue
		}
		if c := s.cell(); c != nil && s.pipe == pipeLoad {
			c.loads++
		} else if c != nil && c.loads == 0 {
			continue
		}
		kept = append(kept, s)
		if x := s.in; s.inPlace && read[x[0]] {
			twin := []*planned{{vector: true, name: x[0].name}}
			twin[0].by = &instr{text: "mov v@.16b, v@.16b", pipe: pipeVector, out: twin, in: x[:1], part: s.part, remark: twin[0].name}
			kept = append(kept, twin[0].by)
			s.in = slices.Concat(twin, x[1:])
		}
		for _, x := range s.in {
			read[x] = true
		}
	}
	slices.Reverse(kept)
	p.list = kept

	writer, readers := map[any]*instr{}, map[any][]*instr{} // of values and of places
	for _, s := range p.list {
		s.after, s.before, s.finds = map[*instr]int{}, map[*instr]int{}, map[any]*instr{}
		wait := func(t *instr, cycles int) {
			if t != nil && t != s {
				s.after[t] = max(s.after[t], cycles)
				t.before[s] = s.after[t]
			}
		}
		reads := func(x any) {
			if t := writer[x]; t != nil && s.inPlace && x == s.in[0] && s.pipe == t.pipe {
				wait(t, t.pipe.chained-oneIf(p.small && t.pipe.name == "limbs")*(t.pipe.chained-1))
			} else if t != nil && p.small && s.pipe == pipeMadd && t.pipe == pipeMadd {
				wait(t, 1)
			} else if t != nil {
				wait(t, t.pipe.latency+p.forward*oneIf(t.pipe == pipeStore))
			}
			readers[x] = append(readers[x], s)
		}
		overwrites := func(x any) {
			for _, t := range append(readers[x], writer[x]) {
				wait(t, 0)
			}
		}
		for _, x := range s.in {
			reads(x)
		}
		for _, x := range s.out {
			writer[x], x.home = s, x
		}
		if s.inPlace {
			overwrites(s.in[0])
			s.out[0].home = s.in[0].home
		}
		for _, place := range s.places {
			s.finds[place] = writer[place]
			if s.pipe == pipeLoad {
				reads(place)
			} else {
				overwrites(place)
				writer[place], readers[place] = s, nil
			}
		}
	}
	for _, g := range p.apart {
		g.then.after[g.first] = max(g.then.after[g.first], g.cycles)
		g.first.before[g.then] = g.then.after[g.first]
	}
}

// homes lists the registers that s touches, each once.
func (s *instr) homes() (list []*planned) {
	for _, x := range slices.Concat(s.out, s.in) {
		if !slices.Contains(list, x.home) {
			list = append(list, x.home)
		}
	}
	return list
}

func (s *instr) cell() *cell {
	if len(s.places) == 0 {
		return nil
	}
	c, _ := s.places[0].(*cell)
	return c
}

func (s *instr) vector() bool { return s.homes()[0].vector }

// schedule fills cycle after cycle, from the start or from the end, with the first instructions of the list that are
// ready. One that would take more registers than there are waits, unless it is the first of its kind.
func schedule(list []*instr, backward, small bool, by pace, busy, wait int) (order []*instr) {
	lookahead, issue := map[bool]int{true: by.lanes, false: by.words}, by.issue
	registers := map[bool]int{true: 30 + oneIf(small), false: 23 - busy} // by vector; a little less than there are
	width, ports := func(p pipe) int { return p.width }, maps.Clone(armPorts)
	ports["vector ports"] = by.ports
	if small {
		width, ports = func(p pipe) int { return cmp.Or(smallWidths[p.name], p.width) }, smallPorts
	}
	left, live, open := map[*planned]int{}, map[bool]int{}, map[*planned]bool{}
	inside := map[*instr]bool{}
	for _, s := range list {
		s.start, inside[s] = -1, true
		for _, x := range s.homes() {
			left[x]++
		}
	}
	type slot struct {
		name  string
		cycle int
	}
	taken := map[slot]int{}
	// soonest is the cycle in which s can start. Scalar instructions may wait a few cycles in the core's queues.
	soonest := func(s *instr, cycle int) int {
		start, waits, slack := cycle, s.after, by.slack
		if backward {
			waits = s.before
		}
		if s.vector() {
			slack = wait
		}
		for t, w := range waits {
			if !inside[t] {
				continue
			} else if t.start < 0 {
				return -1
			}
			start = max(start, t.start+w)
		}
		for ; start <= cycle+slack; start++ {
			if taken[slot{s.pipe.name, start}] < width(s.pipe) && taken[slot{s.pipe.ports, start}] < ports[s.pipe.ports] {
				return start
			}
		}
		return -1
	}
	list = slices.Clone(list)
	for cycle := 0; len(list) > 0; cycle++ {
		seen, room, first := map[bool]int{}, issue, small // products first, where they have one pipe
		for i := 0; i <= len(list) && room > 0; i++ {
			if i == len(list) || seen[true] > lookahead[true] && seen[false] > lookahead[false] {
				if !first {
					break
				}
				i, seen, first = -1, map[bool]int{}, false
				continue
			}
			s := list[i]
			kind := s.vector()
			if seen[kind]++; seen[kind] > lookahead[kind] || first && s.pipe.name != "limbs" {
				continue
			}
			more := map[bool]int{}
			for _, x := range s.homes() {
				if !open[x] {
					more[x.vector]++
				}
				if left[x] == 1 {
					more[x.vector]--
				}
			}
			full := func(vector bool) bool { return more[vector] > 0 && live[vector]+more[vector] > registers[vector] }
			if start := soonest(s, cycle); start >= 0 && (seen[kind] == 1 || !full(true) && !full(false)) {
				s.start, order, list = start, append(order, s), slices.Delete(list, i, i+1)
				taken[slot{s.pipe.name, start}]++
				taken[slot{s.pipe.ports, start}]++
				live[true], live[false] = live[true]+more[true], live[false]+more[false]
				for _, x := range s.homes() {
					left[x], open[x] = left[x]-1, true
				}
				i, seen, room = -1, map[bool]int{}, room-1
			}
		}
	}
	return order
}

// spread keeps the order of the instructions on words, and puts the jobs on vectors among them. A job has a schedule of
// its own, and begins when the job before has made its products and its inputs are due. Words that need a result are
// taken to wait for it. The numbers bear on speed alone.
func (p *plan) spread(list []*instr) []*instr {
	if len(p.jobs) == 0 || os.Getenv("PLAIN") != "" {
		return list
	}
	const rate, stretch, lag = 2.8, 1.1, 20 // words a cycle; of a job's schedule; from a store of words to a job
	job, place, cycle, time := map[*instr]int{}, map[*instr]float64{}, map[*instr]float64{}, map[*instr]float64{}
	list = slices.Clone(list)
	for n, j := range p.jobs {
		if j, p.jobs[n] = slices.DeleteFunc(j, func(s *instr) bool { return s.after == nil }), nil; len(j) == 0 {
			continue
		}
		j = list[slices.Index(list, j[0]) : slices.Index(list, j[len(j)-1])+1] // with the copies that link has made
		for pass := range 4 {
			copy(j, schedule(j, pass%2 == 1, false, pace{4, 4, 48, 24, 1, 4}, 0, 2))
			slices.Reverse(j)
		}
		for _, s := range j {
			job[s], cycle[s] = n+1, stretch*float64(j[0].start-s.start)
		}
		p.jobs[n] = j
	}
	words := slices.DeleteFunc(slices.Clone(list), func(s *instr) bool { return job[s] != 0 })
	for range len(p.jobs) + 1 {
		now, free := 0.0, 0.0
		for _, s := range words {
			now += 1 / rate
			for t, w := range s.after {
				if job[t] != 0 && w > 0 {
					now = max(now, time[t]+8)
				}
			}
			time[s] = now
		}
		for _, j := range p.jobs {
			start := free
			for _, s := range j {
				for t, w := range s.after {
					if job[t] != job[s] && w > 0 {
						start = max(start, time[t]+[]float64{lag, 6}[oneIf(job[t] != 0)]-cycle[s])
					}
				}
			}
			free = start + float64(len(j))/4
			for _, s := range j {
				if time[s] = start + cycle[s]; s.pipe == pipePieces {
					free = max(free, time[s])
				}
			}
		}
	}
	// An instruction of a job goes where the words are at its time, but behind what it needs and before what needs it.
	latest := map[*instr]float64{}
	for k, s := range words {
		place[s], latest[s] = float64(k), float64(k)
	}
	for _, s := range slices.Backward(list) {
		if job[s] != 0 {
			latest[s] = float64(len(words))
			for u := range s.before {
				latest[s] = min(latest[s], latest[u])
			}
		}
	}
	for _, s := range list {
		if job[s] != 0 {
			k, _ := slices.BinarySearchFunc(words, time[s], func(w *instr, t float64) int { return cmp.Compare(time[w], t) })
			place[s] = float64(k) - .5
			for t := range s.after {
				place[s] = max(place[s], place[t]+.5*float64(oneIf(job[t] == 0)))
			}
			place[s] = min(place[s], latest[s]-.5)
		}
	}
	slices.SortStableFunc(list, func(a, b *instr) int { return cmp.Compare(place[a], place[b]) })
	return list
}

// A pace has the numbers by which schedule goes: instructions a cycle, those of them on vectors, how far it looks
// ahead among instructions on vectors and on words, the cycles that the latter may wait, and the passes. They bear on
// speed alone. Those of the long units were picked by timing on Neoverse V2 and N3 together.
type pace struct{ issue, ports, lanes, words, slack, passes int }

var usual = pace{6, 4, 24, 24, 3, 4}

// write orders the plan and writes it. Each schedule starts from the other end of the one before, which closes its gaps.
func (p *plan) write(f *file) {
	p.link()
	list, by := p.list, p.pace
	if p.small {
		by = pace{4, 2, 72, 72, 3, 6}
	} else if by == (pace{}) {
		by = usual
	}
	for pass := 0; pass < by.passes && os.Getenv("PLAIN") == ""; pass++ { // the last runs backward; PLAIN as in weave
		list = schedule(list, pass%2 == 1, p.small, by, len(p.busy)-len(p.idle), p.wait)
		slices.Reverse(list)
	}
	list = p.ordered(p.spread(list))
	replay(list)
	if p.dump(f, list) {
		f.line("\t.globl plan%d_start\nplan%[1]d_start:", plans)
		defer f.line("\t.globl plan%d_end\nplan%[1]d_end:", plans)
	}
	p.assign(f, list)
	plans++
}

var plans int // that have been written

// searched are the plans that have an order.
var searched = strings.Fields("double384 double521 seam384 step521 three384-0 three384-1 three521-0 three521-1 twice384")

// ordered takes the order that a timed search has left in gen/orders: the places in the text, one after the other.
// replay checks it like any other.
func (p *plan) ordered(list []*instr) []*instr {
	if !slices.Contains(searched, p.order) || os.Getenv("PLAIN") != "" {
		return list
	}
	text, err := os.ReadFile("gen/orders/" + p.order + ".txt")
	require(err == nil, "no order for "+p.order)
	var order []*instr
	seen := map[int]bool{}
	for _, word := range strings.Fields(string(text)) {
		i, err := strconv.Atoi(word)
		require(err == nil && 0 <= i && i < len(p.list) && !seen[i], "an order names no instruction, or one twice")
		seen[i], order = true, append(order, p.list[i])
	}
	require(len(order) == len(p.list), "an order is for another plan")
	return order
}

// replay stops the generator unless each instruction finds the values and the stores that it found in the text.
func replay(list []*instr) {
	holds, stored := map[*planned]*planned{}, map[any]*instr{} // by home, and by place
	for _, s := range list {
		for _, x := range s.in {
			if holds[x.home] != x && x.by != nil {
				panic("an operand is not there: " + s.text)
			}
		}
		for _, x := range s.out {
			holds[x.home] = x
		}
		for _, place := range s.places {
			if stored[place] != s.finds[place] {
				panic("it has passed a store: " + s.text)
			}
			if s.pipe != pipeLoad {
				stored[place] = s
			}
		}
	}
}

// assign gives registers. The unit keeps x0 (d), x1, x3 (n), x27 to x29 and sp, which the text may name; b, op, code and
// x30 are lost. When none is free, the value that is needed last goes to the scratch. That may be an operand of the
// instruction that wants a register for its result, which then follows the store.
func (p *plan) assign(f *file, list []*instr) {
	free := map[bool][]int{false: {2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 30}}
	free[false] = append(slices.DeleteFunc(free[false], func(r int) bool { return slices.Contains(p.busy, r) }), p.idle...)
	for r := range 32 {
		if p.outside[r] == nil {
			free[true] = append(free[true], r)
		}
	}
	uses := map[*planned][]int{} // by home: the instructions that are still to touch it
	for i, s := range list {
		for _, x := range s.homes() {
			uses[x] = append(uses[x], i)
		}
	}
	at, spilled, slots, spills := map[*planned]int{}, map[*planned]int{}, []int{}, 0
	// holds has what was last put into a register or a slot, and expect checks it where it is read.
	holds, last := map[[2]any]any{}, map[*planned]*planned{} // last: by home, the value that it has now
	expect := func(kind any, place int, x any) {
		if holds[[2]any{kind, place}] != x {
			panic("overwritten before it is read")
		}
	}
	for r, x := range p.outside {
		at[x], holds[[2]any{true, r}], uses[x] = r, x, append(uses[x], []int{never}[:oneIf(!x.ends)]...)
	}
	move := func(how string, x *planned) {
		text := fmt.Sprintf("%s %s%d, [{mem}, #%d]", how, map[bool]string{true: "q", false: "x"}[x.vector], at[x], spilled[x])
		if p.aligned != 0 && !x.vector {
			text = fmt.Sprintf("%s x%d, [sp, #%d]", how, at[x], p.aligned+spilled[x])
		}
		remark := map[string]string{"str": "spills ", "ldr": "reloads "}[how] + last[x].described()
		f.remarked(text, last[x].by.part.tagged(f, remark))
		spills++
	}
	slot := func() (at int) {
		if len(slots) == 0 {
			return p.room(16)
		}
		at, slots = slots[0], slots[1:]
		return at
	}
	take := func(x *planned, now int, avoid ...any) {
		if len(free[x.vector]) == 0 {
			var latest *planned
			for y := range at {
				if y.vector != x.vector || y.address || uses[y][0] <= now {
					continue
				}
				if latest == nil || uses[y][0] > uses[latest][0] || uses[y][0] == uses[latest][0] && at[y] < at[latest] {
					latest = y
				}
			}
			if latest == nil {
				panic("no register to spill")
			}
			spilled[latest] = slot()
			holds[[2]any{"slot", spilled[latest]}] = latest
			move("str", latest)
			free[x.vector] = append(free[x.vector], at[latest])
			delete(at, latest)
		}
		k := slices.IndexFunc(free[x.vector], func(r int) bool { return !slices.Contains(avoid, any(r)) })
		at[x] = free[x.vector][k]
		free[x.vector] = slices.Delete(free[x.vector], k, k+1)
		holds[[2]any{x.vector, at[x]}] = x
	}
	release := func(x *planned) {
		if uses[x] = uses[x][1:]; len(uses[x]) == 0 {
			free[x.vector] = append(free[x.vector], at[x])
			delete(at, x)
		}
	}
	for i, s := range list {
		var numbers []any
		for _, x := range s.in {
			if slot, ok := spilled[x.home]; ok {
				take(x.home, i)
				expect("slot", slot, x.home)
				move("ldr", x.home)
				slots = append(slots, slot)
				delete(spilled, x.home)
			}
			numbers = append(numbers, at[x.home])
		}
		for _, x := range s.in {
			expect(x.vector, at[x.home], x.home)
		}
		homes, fresh := s.homes(), s.out
		if s.inPlace {
			fresh = nil
		}
		for _, x := range homes[len(fresh):] { // a result may take the register of an operand that is done with
			release(x)
		}
		for k, x := range fresh {
			if s.pipe == pipeCarry && k == 0 { // the second instruction has yet to read its operands
				take(x, i, numbers[2:]...)
			} else {
				take(x, i)
			}
			numbers = slices.Insert(numbers, k, any(at[x]))
		}
		for _, x := range fresh {
			release(x)
		}
		text := fmt.Sprintf(strings.ReplaceAll(s.text, "@", "%d"), numbers...)
		if c := s.cell(); c != nil {
			if s.pipe == pipeStore {
				c.at = slot()
				holds[[2]any{"slot", c.at}] = c
			} else if c.loads--; c.loads == 0 {
				slots = append(slots, c.at)
			}
			expect("slot", c.at, c)
			text = strings.Replace(text, "$", fmt.Sprint(c.at), 1)
		}
		f.remarked(text, s.part.tagged(f, s.remark)+marksOf(s, numbers))
		for _, x := range s.out {
			last[x.home] = x
		}
	}
	f.note("%d instructions in %d cycles by the plan, and %d more to spill", len(list), list[0].start, spills)
}
