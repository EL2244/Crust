package main

import (
	"fmt"
	"slices"
	"strings"
	"unicode"
)

// A round makes three or four products, side by side, and names them. Factors and addends are sums of names, each times
// 1, 2 or 4. A sum marked by ^ is carried on P-521, to make it light. Product i is heavy[i]·light[i] + addend[i].
type round struct{ out, heavy, light, addend string }

// doubling is frame.double, on the state (s, eta, t, H) for (σ, η, t, H).
var doubling = []round{
	{"G tt ww ee", "H-s-t t H-s ^H-s-t", "s t H-s ^H-s-t", ""},
	{"s eta t H", "G G-ww G-ww G-ww", "ee eta G-ww tt", ""},
}

// stepping is a turn of frame.steps for the column (x, y), by the formulas at frame.join, with b = x·z and hh = h² from
// the turn before, so that h = b − X, and v the x of the next column. No factor is a sum or a difference of entries,
// which would be zero for equal digits (secrets.go). A name keeps its place, so a round that makes it anew reads the
// old value and later rounds the new one.
var stepping = []round{
	{"hK hY m", "b+2X b-X y", "hh Y e", "0 0 -Y"},  // (h + 3X)·h², h·Y = d/2, m
	{"q vz E", "2hY v m", "hh z m", "0 0 -4hK"},    // d·h², v·z, E
	{"k eE EE", "m e E", "E E E", "2q 0 0"},        // k, e·E, E²
	{"D e jY", "k eE k+2q", "hY EE Y", "0 0 0"},    // k·d/2, e', j·Y
	{"X b w", "b vz 2jY+EE", "EE EE k", "4D 0 0"},  // X', v·z', k·(2j·Y + E²)
	{"Y z hh", "-y z ^b-X", "e EE ^b-X", "2w 0 0"}, // Y', z', h'²
}

// The registers of double and steps between calls, and where they are parked during these.
var chained = []any{"s", "R4", "x", "R5", "y", "R6", "turns", "R7", "sx", parked, "yturns", parked + 16, "left", parked + 24}

func (c curve) double() {
	at, heavy, light := []int{8, 4}, 0, 12
	caller("double"+c.name, "w *trioSpace, s, n int", "n doublings, as in frame.double.", places(doubling, at, heavy, light))
	asm(`
		LDP  w+0(FP), ({w}, {s})
		MOVD n+16(FP), {turns}
		ADD  {s}<<3, {w}, {s}
		ADD  ${planes}, {s}
		MOVD {s}, {sx}({w})
		turn:
		MOVD {turns}, {left}({w})`, chained...)
	c.rounds(doubling, at, heavy, light)
	asm(`
		MOVD {left}({w}), {turns}
		SUB  $1, {turns}
		CBNZ {turns}, turn
		RET`, chained...)
}

func (c curve) steps() {
	at, heavy, light := []int{0, 3, 6, 9, 12, 15}, 18, 21
	caller("steps"+c.name, "w *trioSpace, s, x, y, n int",
		"n steps, as in frame.steps, from the last column down. y is that of the column and v the x of the next.",
		places(stepping, at, heavy, light))
	asm(`
		LDP  w+0(FP), ({w}, {s})
		LDP  x+16(FP), ({x}, {y})
		MOVD n+32(FP), {turns}
		ADD  {turns}, {x}
		ADD  {turns}, {y}
		ADD  ${planes}, {w}, R8
		ADD  {s}<<3, R8, {s}
		ADD  {x}<<3, R8, {x}
		ADD  {y}<<3, R8, {y}
		turn:
		SUB  $8, {x}
		SUB  $8, {y}
		STP  ({s}, {x}), {sx}({w})
		STP  ({y}, {turns}), {yturns}({w})`, chained...)
	c.rounds(stepping, at, heavy, light)
	asm(`
		LDP  {sx}({w}), ({s}, {x})
		LDP  {yturns}({w}), ({y}, {turns})
		SUB  $1, {turns}
		CBNZ {turns}, turn`, chained...)
	if !strings.HasSuffix(stepping[len(stepping)-1].addend, " 0 0") {
		panic("steps clears one word of the addend")
	}
	line("// The addend is zero between calls. The last round has left only its first word set.")
	for k := range c.limbs {
		line("MOVD ZR, %d(R3)", addend+32*k)
	}
	line("RET")
}

// places says where the elements lie.
func places(list []round, at []int, heavy, light int) string {
	text := fmt.Sprintf("Elements from s, in R4: heavy factors at %d, light ones at %d", heavy, light)
	for i, r := range list {
		text += fmt.Sprintf(", %s at %d", r.out, at[i])
	}
	return text + "."
}

// rounds writes, for each round, a loop over the limbs that lays out the factors and the addend, and a call. Elements are
// counted from R4: the results of round i lie from at[i] on, the factors from heavy and light on. R5 and R6 point at the
// column's x and y and R7 at the addend, none of which double uses. R4 to R6 are parked in this order.
func (c curve) rounds(list []round, at []int, heavy, light int) {
	var names [24]string
	for i, r := range list {
		copy(names[at[i]:], strings.Fields(r.out))
	}
	for i, r := range list {
		c.check(r)
		reads := strings.FieldsFunc(r.heavy+" "+r.light+" "+r.addend, func(c rune) bool { return !unicode.IsLetter(c) && c != '0' })
		if r.addend == "" {
			line("// (%s) = (%s)·(%s)", r.out, r.heavy, r.light)
		} else {
			line("// (%s) = (%s)·(%s) + (%s)", r.out, r.heavy, r.light, r.addend)
		}
		asm(`
			LDP  {sx}({w}), ({s}, {x})
			MOVD {yturns}({w}), {y}
			ADD  ${addend}, {w}, R7
			ADD  ${out}, {s}, {d}
			ADD  ${heavy}, {s}, {a}
			ADD  ${light}, {s}, {b}
			ADD  $16, {d}, R8
			MOVD R8, {wordTo}({w})`, append(chained, "out", 8*at[i], "heavy", 8*heavy, "light", 8*light)...)
		_, marked, _ := strings.Cut(r.heavy, "^")
		if strings.Contains(marked, " ") {
			panic("only the last heavy factor is carried")
		}
		carried := marked != "" && c.limbs == 9
		carrying := []any{"s", "R4", "limb", "R22", "up", "R23", "half", "R24", "carry", "R25", "top", 8 * stride}
		if carried {
			asm(`
				MOVD $0x200000000000000, {half} // 2^57, to round
				ADD  ${top}, {s} // the carry out of the last limb comes first`, carrying...)
			asm(`
				ADD {half}, {sum}, {carry}
				ASR $58, {carry}
				LSL $1, {carry} // into the first limb, since 2^522 ≡ 2
				SUB ${top}, {s}`, append(carrying, "sum", newSums(names).of(marked))...)
		}
		moving := []string{"R4"}
		if slices.Contains(reads, "v") {
			moving = append(moving, "R5")
		}
		if slices.Contains(reads, "y") {
			moving = append(moving, "R6")
		}
		if r.addend != "" {
			moving = append(moving, "R7")
		}
		c.overLimbs(fmt.Sprint("round", i), moving, func() {
			s := newSums(names)
			for e := 0; e < len(names)-1; e++ { // neighbours are loaded together
				if slices.Contains(reads, names[e]) && slices.Contains(reads, names[e+1]) {
					line("LDP %d(R4), (%s, %s) // %s, %s", 8*e, s.take(names[e]), s.take(names[e+1]), names[e], names[e+1])
					e++
				}
			}
			if carried {
				asm(`
					ADD  {half}, {sum}, {up}
					SBFX $0, {sum}, $58, {limb}
					ADD  {carry}, {limb} // ^{marked}
					ASR  $58, {up}, {carry}`, append(carrying, "sum", s.of(marked), "marked", marked)...)
				s.held["^"+marked] = "R22"
			} else if marked != "" {
				s.held["^"+marked] = s.of(marked)
			}
			s.store(r.heavy, 8*heavy, "R4")
			s.store(r.light, 8*light, "R4")
			s.store(r.addend, 0, "R7")
		})
		if len(strings.Fields(r.out)) == 3 {
			line("CALL three%s<>(SB)", c.name)
		} else {
			line("CALL four%s<>(SB)", c.name)
		}
	}
}

// sums has the registers that hold one limb of names and of sums, from R9 on.
type sums struct {
	names [24]string
	held  map[string]string
	free  []int
}

func newSums(names [24]string) *sums {
	return &sums{names, map[string]string{"0": "ZR"}, []int{9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21}}
}

func (s *sums) take(text string) string {
	s.held[text], s.free = fmt.Sprint("R", s.free[0]), s.free[1:]
	return s.held[text]
}

// of returns the register of a sum, which it makes if need be.
func (s *sums) of(text string) string {
	if s.held[text] != "" {
		return s.held[text]
	}
	sign := max(strings.LastIndexAny(text, "+-"), 0)
	rest, term := text[:sign], strings.TrimLeft(text[sign:], "+-")
	name := strings.TrimLeft(term, "24")
	if name == text {
		at := map[string]string{"v": "-8(R5)", "y": "(R6)"}[name]
		if at == "" {
			at = fmt.Sprintf("%d(R4)", 8*place(s.names[:], name))
		}
		line("MOVD %s, %s // %s", at, s.take(text), text)
		return s.held[text]
	}
	op, shift := "ADD", map[byte]int{'2': 1, '4': 2}[term[0]]
	if text[sign] == '-' {
		op = "SUB"
	}
	if rest == "" {
		rest = "0"
	}
	line("%s %s<<%d, %s, %s // %s", op, s.of(name), shift, s.of(rest), s.take(text), text)
	return s.held[text]
}

// place returns the index of a name, which has to be there.
func place(names []string, name string) int {
	i := slices.Index(names, name)
	if i < 0 {
		panic("no element is named " + name)
	}
	return i
}

// store writes sums one after the other.
func (s *sums) store(text string, at int, base string) {
	for pair := range slices.Chunk(strings.Fields(text), 2) {
		if len(pair) == 2 {
			line("STP (%s, %s), %d(%s)", s.of(pair[0]), s.of(pair[1]), at, base)
		} else {
			line("MOVD %s, %d(%s)", s.of(pair[0]), at, base)
		}
		at += 16
	}
}
