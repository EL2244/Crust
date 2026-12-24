package main

import (
	"encoding/hex"
	"fmt"
	"os"
	"strconv"
	"strings"
	"sync"
)

// Refusal is one line of refusals.txt: RUN CASE = STEP MACHINE CHANGE ANSWER [approved M'].
type Refusal struct {
	line, run, change, want string
	step, machine           int
	approved                []byte
	first                   func(req []byte) // hands a request for the first time
}

var refusal *Refusal
var stopped sync.Map // place -> the test that it failed last
var ended sync.Map   // place -> the run in which the party ended with no failure

func readRefusal(line string) (form, world, only string) {
	k, v, _ := strings.Cut(line, " = ")
	f := strings.Fields(v)
	r := &Refusal{line: k, change: f[2], want: f[3]}
	r.step, _ = strconv.Atoi(f[0])
	r.machine, _ = strconv.Atoi(f[1])
	if len(f) > 4 {
		r.approved, _ = hex.DecodeString(f[4])
	}
	form = "plain"
	if s, ok := strings.CutPrefix(k, "sealed "); ok {
		form, k = "sealed", s
	}
	world = "vectors"
	for _, other := range []string{"wide", "even"} {
		if s, ok := strings.CutPrefix(k, other+" "); ok {
			world, k = other, s
		}
	}
	for _, run := range []string{"plain online", "packed online", "keygen", "plain", "packed", "reshare"} {
		if strings.HasPrefix(k, run+" ") {
			r.run = run
			break
		}
	}
	only = strings.Fields(r.run)[0]
	if world != "vectors" {
		r.run = world + " " + r.run
	}
	refusal = r
	return form, world, only
}

func (r *Refusal) play(n *Net, place int, b []byte) {
	b = append([]byte{}, b...)
	if strings.HasSuffix(r.line, " again") {
		r.first(b)
	}
	for _, c := range strings.Split(r.change, ",") {
		switch {
		case c == "none":
		case c[0] == '=':
			b, _ = hex.DecodeString(c[1:])
		case c[0] == '-':
			x, _ := strconv.Atoi(c[1:])
			b = b[:len(b)-x]
		case c[0] == '+':
			x, _ := strconv.Atoi(c[1:])
			b = append(b, make([]byte, x)...)
		default:
			o, h, _ := strings.Cut(c, "^")
			at, _ := strconv.Atoi(o)
			x, _ := hex.DecodeString(h)
			xorInto(b[at:at+len(x)], x)
		}
	}
	n.toP[place] <- b
	a, ok := <-n.fromP[place]
	got := "nothing"
	if name, _ := ended.Load(place); !ok && name == n.name {
		got = "ends"
	} else if ok && len(a) == 1 {
		got = fmt.Sprintf("complaint:%d", a[0])
	} else if ok {
		got = fmt.Sprintf("%d:%s", len(a), hex.EncodeToString(shake256(a, 8)))
	}
	fmt.Printf("REFUSAL %s %s: got %s, pinned %s\n", map[bool]string{true: "pass", false: "FAIL"}[got == r.want && n.bad == 0], r.line, got, r.want)
	os.Exit(0)
}
