package main

import (
	"fmt"
	"regexp"
	"slices"
	"strings"
	"testing"
)

var (
	named  = regexp.MustCompile(`\b([pw]\d+|to|(a|b|addend)\d\[\d\])|\$0x[0-9a-f]+`)
	moved  = regexp.MustCompile(`^(MOVD|FMOVD|FMOVQ|VMOV) (\S+), (\S+)$`)
	inFile = regexp.MustCompile(`^([RVF])(\d+)`)
)

// replay follows the names in the comments of a unit through registers and memory. Each step of the listing has to come
// once and find its operands, and each load the value that it names. No factor may be read after a result has been
// stored at its place. Only the registers of streams may be written, and spills go to the places of their stream.
func replay(listing, text []string) error {
	steps := map[string]string{} // by the name of the result, or by the comment of a store
	var kept []string
	for _, l := range listing {
		code, comment, _ := strings.Cut(l, " // ")
		if names, ok := strings.CutPrefix(l, "// keeps "); ok {
			kept = strings.Fields(names)
		} else if names := named.FindAllString(code, -1); strings.HasPrefix(comment, "limb ") {
			steps[comment] = l
		} else {
			steps[names[len(names)-1]] = l
		}
	}
	holds, stored := map[string]string{}, map[int]bool{}
	register := func(operand string) string { // F and V are the same
		if m := inFile.FindStringSubmatch(operand); m != nil {
			return strings.Replace(m[1], "F", "V", 1) + m[2]
		}
		return ""
	}
	set := func(register, value string) {
		var r int
		if n, _ := fmt.Sscanf(register, "R%d", &r); n == 1 && !slices.Contains(wordRegisters, r) {
			steps[register] = "streams do not write " + register
		}
		holds[register] = value
	}
	for _, l := range text {
		code, comment, _ := strings.Cut(l, " // ")
		name, _, _ := strings.Cut(comment, ":")
		m := moved.FindStringSubmatch(code)
		at, base := 0, 0
		switch kind, value, _ := strings.Cut(comment, " "); {
		case kind == "spill" && m != nil && holds[register(m[2])] == value:
			from, size := wordSpill, 8
			if m[1] == "FMOVQ" {
				from, size = pairSpill, 16
			}
			if _, _ = fmt.Sscanf(m[3], "%d(R%d)", &at, &base); base != 3 || at < from || at >= from+size*spills || (at-from)%size != 0 {
				return fmt.Errorf("%s: is no place for it", l)
			}
			holds[m[3]] = value
		case kind == "copy" && m != nil && holds[register(m[2])] == value:
			set(register(m[3]), value)
		case comment == "" && m != nil && strings.HasSuffix(m[3], "(R0)"): // of what is kept
			if _, _ = fmt.Sscanf(m[3], "%d", &at); at%stride != 0 || holds[register(m[2])] != kept[at/stride] {
				return fmt.Errorf("%s: stores %q", l, holds[register(m[2])])
			}
		case m != nil && register(m[2]) == "":
			want := holds[m[2]]
			if n, _ := fmt.Sscanf(m[2], "%d(R%d)", &at, &base); n < 2 {
				want, name = m[2], m[2] // a constant
			} else if at%8 != 0 {
				want = "nothing"
			} else if base < 3 && !stored[at] {
				want = fmt.Sprintf("%c%d[%d]", "dab"[base], at%stride/8, at/stride)
			} else if base == 3 && at < pairSpill {
				want = fmt.Sprintf("addend%d[%d]", at%32/8, at/32)
			} else if base == 3 && at == wordTo {
				want = "to"
			}
			if name != want {
				return fmt.Errorf("%s: loads %q", l, want)
			}
			set(register(m[3]), name)
		case steps[name] != "":
			step, onto, _ := strings.Cut(steps[name], " // ")
			delete(steps, name)
			file := map[bool]string{true: "V", false: "R"}[name[0] == 'p' || strings.HasSuffix(name, "pair")]
			var operands []string
			pattern := named.ReplaceAllStringFunc(step, func(x string) string {
				if x[0] == '$' && file == "V" {
					return x
				}
				operands = append(operands, x)
				return "@"
			})
			numbers := regexp.MustCompile("^" + strings.ReplaceAll(regexp.QuoteMeta(pattern), "@", `[RVF]?(\d+)`) + "$").FindStringSubmatch(code)
			if numbers == nil {
				return fmt.Errorf("%s: is not %s", l, step)
			}
			for i, x := range operands {
				if x == name { // the result, which may be added to what its register holds
					if x, _, _ = strings.Cut(onto, ":"); !strings.HasPrefix(x, "onto ") {
						continue
					}
					x = x[len("onto "):]
				}
				if holds[file+numbers[i+1]] != x {
					return fmt.Errorf("%s: finds %q for %s", l, holds[file+numbers[i+1]], x)
				}
			}
			var k, product int
			if n, _ := fmt.Sscanf(name, "limb %d of product %d", &k, &product); n > 0 {
				stored[stride*k+8*product] = true
			} else {
				set(file+numbers[len(numbers)-1], name)
			}
		default:
			return fmt.Errorf("%s: is no step", l)
		}
	}
	for _, l := range steps {
		return fmt.Errorf("%s: does not hold or is left out", l)
	}
	return nil
}

func TestReplay(t *testing.T) {
	for _, c := range []curve{p384, p521} {
		out.Reset()
		listed.Reset()
		c.subroutines()
		c.sum()
		for _, unit := range strings.Split(out.String(), "\nTEXT ")[1:] {
			name, stores := regexp.MustCompile(`\w+`).FindString(unit), 0
			body, _, _ := strings.Cut(unit, "\n\tRET")
			text := strings.Split(body, "\n\t")[1:]
			if i := slices.Index(text, "PTRUE(0)"); i >= 0 {
				text = text[i+1:]
			}
			if _, loop, ok := strings.Cut(unit, "turn:\n\t"); ok { // a sum: its body, and the stores of pairs and of halves
				body, rest, _ := strings.Cut(loop, "\n\tCMP")
				text = append(strings.Split(body, "\n\t"), regexp.MustCompile(`FMOV.*`).FindAllString(rest, -1)...)
				stores = 2 * c.limbs
			}
			var listing []string
			for _, part := range strings.Split(listed.String(), "\n\n") {
				if part = strings.TrimSpace(part); strings.HasPrefix(part, name+", ") {
					listing = append(listing, strings.Split(part, "\n\t")[1:]...)
				}
			}
			if err := replay(listing, text); err != nil || len(listing) < 40 {
				t.Fatal(name, ": ", err, len(listing))
			}
			for i := 0; i < len(text)-stores; i += 37 { // controls: without every 37th line, in turn
				if replay(listing, slices.Delete(slices.Clone(text), i, i+1)) == nil {
					t.Error(name, ": does without ", text[i])
				}
			}
			for _, change := range [][2]string{{"R25", "R1"}, {"1056(R3)", "1440(R3)"}, {"0(R1)", "1(R1)"}, {"F0, 0(R0)", "F31, 0(R0)"}} {
				all := strings.Join(text, "\n")
				if other := strings.ReplaceAll(all, change[0], change[1]); other != all && replay(listing, strings.Split(other, "\n")) == nil {
					t.Error(name, ": takes ", change)
				}
			}
		}
	}
}

// A sum that is needed again is copied before an instruction adds to it, which no unit needs at present.
func TestCopy(t *testing.T) {
	s := &stream{pair: true}
	a, b := s.load("a0[0]", "0(R1)"), s.load("b0[0]", "0(R2)")
	product := s.mulLow(nil, a, b)
	s.store([]*value{s.add(s.mulLow(product, a, b), product)}, nil, 0)
	listing := s.listing()
	if text := s.lines(); replay(listing, text) != nil || !strings.Contains(strings.Join(text, "\n"), "copy p0") {
		t.Error(replay(listing, text), text)
	}
}
