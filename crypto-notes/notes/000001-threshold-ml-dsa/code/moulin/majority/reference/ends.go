package main

import (
	"encoding/hex"
	"fmt"
	"slices"
	"strconv"
	"strings"
)

// Ending is one step of a line of ends.txt: End or handed tags replace the message to a machine.
type Ending struct {
	run, got      string
	machine, step int
	tags, cut     bool
	after         bool // the answer to the true message, which comes after End or the tags
}

var ending *Ending

// stopRun ends the coordinator once the answer is read.
type stopRun struct{}

// answer hands a message to a place and reads what comes back.
func answer(n *Net, place int, b []byte) string {
	select {
	case n.toP[place] <- b:
	default: // the party has gone and left a message unread
	}
	a, ok := <-n.fromP[place]
	switch {
	case !ok:
		return "nothing"
	case len(a) == 1:
		return fmt.Sprintf("complaint:%d", a[0])
	}
	return fmt.Sprintf("%d:%s", len(a), hex.EncodeToString(shake256(a, 8)))
}

// play takes the place of the true message b.
func (e *Ending) play(n *Net, place int, b []byte) {
	if e.cut {
		answer(n, place, b[:len(b)-1])
	}
	var m []byte
	if e.tags {
		m = make([]byte, 48*(n.places-1))
	}
	if e.got = answer(n, place, m); e.after && e.got == "nothing" {
		e.got = "neither a disclosure nor a complaint"
	} else if e.after {
		e.got = answer(n, place, b)
	}
}

// late plays the step after the last message to the machine.
func (e *Ending) late(n *Net) {
	if place := slices.Index(n.mach, e.machine); e.run == n.name && e.got == "" && e.step == n.lastTo[place]+1 {
		e.play(n, place, nil)
	}
}

// playEnds runs the batch of the line again for each of its steps.
func playEnds(line string) {
	k, v, _ := strings.Cut(line, " = ")
	k, sealed := strings.CutPrefix(k, "sealed ")
	f := strings.Fields(k)
	machine, _ := strconv.Atoi(f[2])
	w := &World{name: "wide", prefix: "wide ", sealed: sealed}
	noPins = true
	sh := w.keygen(w.committee(5, 7, 0))
	steps, wrong := 0, []string{}
	for _, entry := range strings.Fields(v) {
		span, want, _ := strings.Cut(entry, ":")
		a, b, _ := strings.Cut(span, "-")
		from, _ := strconv.Atoi(a)
		to, _ := strconv.Atoi(b)
		for s := from; s <= to; s++ {
			ending = &Ending{run: "wide " + f[1], machine: machine, step: s, tags: slices.Contains(f, "tags"), cut: slices.Contains(f, "cut"), after: f[3] == "message"}
			if f[1] == "plain" {
				w.c = 1
				w.batch("plain", sh, []int{1, 2, 4, 5, 6, 7}, 4, 0, 0, nil)
			} else {
				w.c = 3
				w.batch("packed", sh, seq(1, 8), 4, 2, 6, nil)
			}
			if steps++; ending.got != want {
				wrong = append(wrong, fmt.Sprintf("step %d gives %q", s, ending.got))
			}
		}
	}
	fmt.Println("ENDS", map[bool]string{true: "pass", false: "FAIL"}[steps > 0 && len(wrong) == 0], steps, "steps", wrong)
}
