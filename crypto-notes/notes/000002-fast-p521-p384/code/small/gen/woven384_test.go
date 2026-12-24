package main

import (
	"fmt"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// A flow runs straight text on terms: each word is the number of the instruction's form and operands that made it, so
// two texts give the same numbers just if they compute the same expressions, in any order and registers. Numbers below
// zero are addresses.
type flow struct {
	reg    map[string][2]int
	memory map[int]int
	carry  int
}

var madeBefore = map[string]int{}
var veiled = map[int]int{}
var partOfRegister = regexp.MustCompile(`^[bhswdq]\d|\[|\.8b`)

func madeBy(parts ...any) int {
	key := fmt.Sprint(parts...)
	if madeBefore[key] == 0 {
		madeBefore[key] = len(madeBefore) + 1
	}
	return madeBefore[key]
}

func newFlow(at map[string]int) *flow {
	m := &flow{reg: map[string][2]int{"xzr": {madeBy("zero")}}, memory: map[int]int{}}
	for r, address := range at {
		m.reg[r] = [2]int{-address}
	}
	return m
}

func (m *flow) load(at int) int {
	if m.memory[at] == 0 {
		m.memory[at] = madeBy("at ", at)
	}
	return m.memory[at]
}

func (m *flow) store(at, x int) {
	for i := at - 7; i < at+8; i++ {
		m.memory[i] = madeBy("overwritten ", i)
	}
	m.memory[at] = x
}

func (m *flow) words(at, step, n int) (w []int) {
	for i := range n {
		w = append(w, m.load(at+step*i))
	}
	return w
}

func (m *flow) put(at, step int, w []int) {
	for i, x := range w {
		m.store(at+step*i, x)
	}
}

// run follows the lines from one place up to another, through calls.
func (m *flow) run(text *runner, pc, end int) {
	among := func(name, names string) bool { return slices.Contains(strings.Fields(names), name) }
	register := func(s string) string {
		s, _, _ = strings.Cut(s, ".")
		return strings.Replace(s, "q", "v", 1)
	}
	for back := 0; pc != end; pc++ {
		name, o := text.lines[pc][0], text.lines[pc][1:]
		if name == "bl" {
			back, pc = pc, text.label(o[0])-1
			continue
		} else if name == "ret" {
			pc = back
			continue
		} else if among(name, "ldr ldp str stp") {
			n := 1 + oneIf(name[2] == 'p')
			require(m.reg[o[n]][0] < 0 && o[len(o)-1] == "]" && strings.Contains("xq", o[0][:1]), "not followed")
			at := -m.reg[o[n]][0]
			if len(o) > n+2 {
				at += integer(o[n+1])
			}
			for _, r := range o[:n] {
				if size := 1 + oneIf(r[0] == 'q'); name[0] == 's' {
					x := m.reg[register(r)]
					m.put(at, 8, x[:size])
				} else {
					m.reg[register(r)] = [2]int(append(m.words(at, 8, size), 0)[:2])
				}
				at += 8 << oneIf(r[0] == 'q')
			}
			continue
		}
		require(!among(name, "cmp cmn ccmp tst ands") && !slices.ContainsFunc(o, partOfRegister.MatchString), "not followed")
		shape, in := strings.TrimSuffix(name, "s"), [][2]int{} // the flags are apart
		for i, s := range o {
			if _, lanes, _ := strings.Cut(s, "."); s[0] != 'x' && s[0] != 'v' && s != "sp" {
				shape += " " + s
			} else if shape += " ." + lanes; i > 0 || among(name, "ssra usra sli smlal smlal2 shrn2 movk") {
				require(m.reg[register(s)][0] != 0, "nothing is there")
				in = append(in, m.reg[register(s)])
			}
		}
		var out [2]int
		switch wide := strings.HasSuffix(o[0], ".2d") && (len(in) == 0 || strings.HasSuffix(o[1], ".2d")); {
		case len(in) == 1 && in[0][0] < 0 && among(name, "add sub"):
			by := integer(o[2]) << (12 * oneIf(len(o) > 3))
			out[0] = in[0][0] - by*(1-2*oneIf(name == "sub"))
		case name == "mov" && len(in) == 1:
			out = in[0]
		case name == "eor" && o[2] == strings.Fields(veil384)[3]:
			if out[0] = veiled[in[0][0]]; out[0] == 0 {
				out[0] = madeBy(shape, in)
				veiled[out[0]] = in[0][0]
			}
		case wide && among(name, "zip1 zip2"):
			out = [2]int{in[0][oneIf(name == "zip2")], in[1][oneIf(name == "zip2")]}
		case name == "ext" && o[3] == "#8":
			out = [2]int{in[0][1], in[1][0]}
		case wide || name == "and": // lane by lane
			for i := range 1 + oneIf(o[0][0] == 'v') {
				out[i] = madeBy(shape)
				for _, x := range in {
					out[i] = madeBy(out[i], " ", x[i])
				}
			}
		default:
			if among(name, "adc adcs sbc sbcs csel csinv") {
				in = append(in, [2]int{m.carry})
			}
			if out[0] = madeBy(shape, in); o[0][0] == 'v' {
				out[1] = madeBy("upper ", out[0])
			}
			if among(name, "adds adcs subs sbcs") {
				m.carry = madeBy("carry ", out[0])
			}
		}
		if o[0] != "xzr" {
			m.reg[register(o[0])] = out
		}
	}
}

// wordsAlone gives the words that a line in general registers leaves, written by itself.
func wordsAlone(r record384, value map[string][]int) []int {
	_, write := alone(r)
	text, m := newRunner(write()+"\tret\n"), newFlow(map[string]int{"x0": 1 << 12, "x1": 2 << 12, "sp": 3 << 12})
	for i, name := range r.names {
		m.put(1<<12+96*i, 8, value[name])
	}
	m.run(text, 0, len(text.lines)-1)
	return m.words(2<<12, 8, 6+6*oneIf(r.kind == wide))
}

// lanesAlone does so for a line in lanes, as followLanes writes it: limbs under the name with @, and settled words.
func lanesAlone(r record384, value map[string][]int) {
	const words, room = 1 << 12, 2 << 12
	code, kept := aloneInLanes(r)
	text, m := newRunner(code+"\tret\n"), newFlow(map[string]int{"x0": words, "x28": room, "sp": 4 << 12})
	for i, name := range r.names {
		m.put(words+48*i, 8, value[name])
	}
	for name, x := range r.pairs {
		m.put(room+x.pair.at+8*x.lane, 16, value["@"+name])
	}
	m.run(text, 0, len(text.lines)-1)
	for lane, name := range formulas(r.Line)[0].names {
		value["@"+name], value[name] = m.words(room+kept.at+8*lane, 16, 8), m.words(words+48*(len(r.names)+lane), 8, 6)
	}
}

// foundAt is where a line finds a name.
func foundAt(r record384, name string) site {
	read := strings.Fields(r.Reads[slices.IndexFunc(r.Reads, func(s string) bool { return strings.HasPrefix(s, name+" ") })])
	return site{read[2][1:], integer(strings.TrimSuffix(read[3], "}"))}
}

// wovenAsAlone ties the woven text to followLines, since numbers miss rare carries, corrections and signs: what a
// piece keeps is made by the same instructions on the same operands as by its lines, written alone one after the other.
func wovenAsAlone(text string) {
	for prefix, routine := range map[string]func(*file){"Ltimes384_": times384A64, "L": base384A64} {
		records384 = nil
		routine(&file{print: printA64})
		records := slices.Clone(records384)
		for from, to := 0, 0; from < len(records); from = to {
			piece := records[from].Piece
			for to = from; to < len(records) && records[to].Piece == piece; to++ {
			}
			at := map[string]int{"sp": 8 << 16, "x28": 9<<16 + 4}
			for i, r := range xs(0, 6) {
				at[r] = (i + 1) << 16
			}
			m, value, last := newFlow(at), map[string][]int{}, map[string]record384{}
			at["{row}"], at[""] = at["x1"], 1<<20
			if prefix != "L" {
				m.store(at["sp"]+rowAt384, -at[""])
			}
			for _, r := range records[from:to] {
				for i, name := range r.names {
					if value[name] == nil {
						from := foundAt(r, name)
						value[name] = m.words(at[from.base]+from.at, 8, 6+6*oneIf(r.kinds[i] == wide))
					}
				}
				if r.pairs != nil {
					lanesAlone(r, value)
					continue
				}
				name := strings.Fields(r.Line)[0]
				value[name], last[name] = wordsAlone(r, value), r
			}
			woven := newRunner(text)
			m.run(woven, woven.label(prefix+piece), woven.label(prefix+piece+"_end"))
			for name, r := range last {
				require(!r.kept || slices.Equal(m.words(at[r.to.base]+r.to.at, 8, len(value[name])), value[name]), piece+": "+name+" is made otherwise")
			}
		}
	}
}

func TestWoven384(t *testing.T) {
	text := written()
	wovenAsAlone(text)
	stops(t, map[string]func(){
		"carry":      func() { wovenAsAlone(replaced(text, "Ltimes384_add", "subs", "sub")) },
		"correction": func() { wovenAsAlone(replaced(text, "Lcomb384_begin", "csel", "csinv")) },
		"settled":    func() { wovenAsAlone(replaced(text, "Lcomb384_column", "asr #63", "asr #62")) },
		"sign":       func() { wovenAsAlone(replaced(text, "Lcomb384_column", "ssra", "usra")) },
		"operand":    func() { wovenAsAlone(replaced(text, "Ltimes384_add", ", xzr ", ", x0 ")) },
	})
}
