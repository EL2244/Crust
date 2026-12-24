package main

import (
	"os"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// together writes instructions that weave keeps in a row. Only these may use the flags, which they set first, and
// their memory is the frame.
func together(f *file, ops ...string) { f.op("%s", strings.Join(ops, "\n\t")) }

var a64Register = regexp.MustCompile(`\b[vqdxw]\d+`)

// effects returns the registers and the memory that op writes and reads. Places in the frame are told apart by their
// offsets, and weave checks their bytes afterwards; all other memory is one place, and no register but sp leads to
// the frame. A group (together) counts as reading and writing all its registers, and only that check covers its places.
// What effects does not know stops the generator.
func effects(op string) (out, in []string) {
	if notFollowed.MatchString(op) || strings.Count(op, "sp") != len(frameAccess.FindAllString(op, -1)) {
		panic("weave does not follow a lane, such a register or such a place: " + op)
	}
	name, regs := strings.Fields(op)[0], a64Register.FindAllString(op, -1)
	for k, r := range regs {
		regs[k] = strings.NewReplacer("q", "v", "d", "v", "w", "x").Replace(r)
	}
	memory := "memory"
	if _, at, ok := strings.Cut(op, "[sp"); ok {
		memory = at
	}
	among := func(names string) bool { return slices.Contains(strings.Fields(names), name) }
	switch {
	case strings.Contains(op, "\n"):
		flags := false
		for _, line := range strings.Split(op, "\n\t") {
			name = strings.Fields(line)[0]
			flags = flags || name == "adds"
			if !among("mul smulh adds") && (name != "adc" || !flags) && !frameAccess.MatchString(line) {
				panic("weave does not follow, in a group: " + line)
			}
		}
		return regs, regs
	case strings.Contains(op, "]!") || strings.Contains(op, "],"):
		panic("weave does not follow addresses that move: " + op)
	case among("ldp ldpsw"):
		return regs[:2], append(regs[2:], memory)
	case among("ldr ldur"):
		return regs[:1], append(regs[1:], memory)
	case among("stp str stur"):
		return []string{memory}, regs
	case accumulates(name):
		return regs[:1], regs
	case among("add sub and mov movi ext extr rev64 ushl sshl smull smull2 uzp1 uzp2 zip1 zip2 shl ushr sshr smaddl smsubl tbl orr neg saddw saddw2 ssubw ssubw2"):
		return regs[:1], regs[1:]
	}
	panic("weave does not know " + op)
}

// notFollowed matches, in this order: a result in one lane; registers s, h, b and z; x29 and aliases of registers; the
// zero register as a result; orr with a constant, which reads its result.
var (
	frameAccess = regexp.MustCompile(`(?m)^\t?(ld|st)(u?r|p|psw) ([qdxw])\w+(?:, \w+)?, \[sp(?:, #(\d+))?\]$`)
	notFollowed = regexp.MustCompile(`(?m)^\t?\w+ v\d+\.\w\[|\b[shbz]\d|\b([xw]29|fp|lr|ip[01])\b|^\t?([^s]\w+|s[^t]\w*|ld\w+ \w+,) [xw]zr\b|^\t?orr v.*#`)
)

// clash says whether two instructions touch a byte of the frame, and one of them stores.
func clash(a, b string) bool {
	bytes := func(m []string) (from, to int) {
		from, _ = strconv.Atoi(m[4])
		size := map[string]int{"q": 16, "d": 8, "x": 8, "w": 4}[m[3]]
		if m[2] == "p" {
			size *= 2
		}
		return from, from + size
	}
	for _, x := range frameAccess.FindAllStringSubmatch(a, -1) {
		for _, y := range frameAccess.FindAllStringSubmatch(b, -1) {
			xFrom, xTo := bytes(x)
			yFrom, yTo := bytes(y)
			if xFrom < yTo && yFrom < xTo && (x[1] == "st" || y[1] == "st") {
				return true
			}
		}
	}
	return false
}

// accumulates says whether an instruction reads its result too.
func accumulates(name string) bool {
	return slices.Contains(strings.Fields("smlal smlal2 smlsl smlsl2 ssra bif bic"), name)
}

// collect runs body on a file whose print keeps the instructions. Anything else would be lost.
func collect(f *file, body func(f *file)) {
	body(f)
	if text := strings.TrimSpace(f.String()); text != "" {
		panic("a schedule would drop " + text)
	}
}

// weave writes the instructions of body, which has no labels, in another order with the same results. The cores look
// only a few instructions ahead for work, so multiplications have to alternate with the rest in the text. Each cycle
// takes two of each kind that are ready, in vector and in general registers, those with the longest way to the end first.
// The cycles are rough and bear on speed alone. TestRanges follows the text in the new order. Notes name parts.
// PLAIN=1 go run ./gen DIR keeps the order of body, for reading and for make check-plain.
func weave(f *file, body func(f *file)) {
	if os.Getenv("PLAIN") != "" {
		body(f)
		return
	}
	var ops []string
	var remarks []string
	var of []*part
	rest := &file{parts: new(parts), print: func(rest *file, op string) string {
		op, remark, _ := strings.Cut(op, " // ")
		ops, remarks, of = append(ops, f.print(f, op)), append(remarks, remark), append(of, rest.parts.now)
		return ""
	}}
	collect(rest, body)
	multiplies := func(i int) bool {
		return strings.Contains(ops[i], "ml") || strings.Contains(ops[i], "mul") || strings.Contains(ops[i], "madd") || strings.Contains(ops[i], "msub")
	}
	vector := func(i int) bool { return strings.Contains(ops[i], " v") }

	// wait[i][j] is the number of cycles that instruction i has to wait after j.
	wait := make([]map[int]int, len(ops))
	written, read := map[string]int{}, map[string][]int{}
	for i, op := range ops {
		out, in := effects(op)
		wait[i] = map[int]int{}
		for _, r := range in {
			if j, ok := written[r]; ok {
				switch {
				case r[0] != 'v':
					wait[i][j] = 1
				case multiplies(j) && r != out[0] || ops[j][:2] == "ld": // sums of products are handed on sooner
					wait[i][j] = 5
				default:
					wait[i][j] = 2
				}
			}
			read[r] = append(read[r], i)
		}
		for _, r := range out { // after the last write and all reads since
			if j, ok := written[r]; ok {
				read[r] = append(read[r], j)
			}
			for _, j := range read[r] {
				if j != i {
					wait[i][j] = max(wait[i][j], 0)
				}
			}
			written[r], read[r] = i, nil
		}
	}

	way, done := make([]int, len(ops)), slices.Repeat([]int{-1}, len(ops))
	for i := len(ops) - 1; i >= 0; i-- {
		for j, w := range wait[i] {
			way[j] = max(way[j], way[i]+w+1)
		}
	}
	var inFrame []int // in the new order
	for cycle, left := 0, len(ops); left > 0; cycle++ {
		for slot := range 8 {
			best := -1
			for i := range ops {
				ready := done[i] < 0 && multiplies(i) == (slot%2 == 0) && vector(i) == (slot/2%2 == 1)
				for j, w := range wait[i] {
					ready = ready && done[j] >= 0 && done[j]+w <= cycle
				}
				if ready && (best < 0 || way[i] > way[best]) {
					best = i
				}
			}
			if best >= 0 {
				if strings.Contains(ops[best], "[sp") {
					if slices.ContainsFunc(inFrame, func(j int) bool { return j > best && clash(ops[j], ops[best]) }) {
						panic("out of order in the frame: " + ops[best])
					}
					inFrame = append(inFrame, best)
				}
				f.remarked(ops[best], of[best].tagged(f, remarks[best]))
				done[best], left = cycle, left-1
			}
		}
	}
}
