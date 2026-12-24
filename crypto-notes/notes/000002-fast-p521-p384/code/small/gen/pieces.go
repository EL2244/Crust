package main

import (
	"encoding/json"
	"fmt"
	"os"
	"slices"
)

// STAGES=FILE writes what the proofs need to know of the steps: texts, seeds, and ranges that cover all calls.
type stagePiece struct {
	Kind, Label string
	Seeds       int
	In, Out     [][][2]int64
	Sums        [][][7]int64 // operand, times, lanes, mask
	Forms       []int
	step        *laneStep
}

var pieces []*stagePiece

func limbRanges(l []*waiting) (r [][][2]int64) {
	for _, x := range l {
		e := make([][2]int64, len(x.limbs))
		for k, s := range x.limbs {
			e[k] = [2]int64{s.lo, s.hi}
		}
		r = append(r, e)
	}
	return r
}

func shapeOf(s *laneStep) string {
	g := newGraph()
	s.graph(g)
	return fmt.Sprint(g.shape(), g.seeds)
}

// notePiece joins the step to an earlier one with its text, if the checks pass on both ranges at once.
func notePiece(s *laneStep, label string, seeds int) {
	if os.Getenv("STAGES") == "" || s.own != nil {
		return
	}
	wide := func(a, b []*waiting) (r []*waiting) {
		for i := range a {
			x := *a[i]
			x.limbs = slices.Clone(x.limbs)
			for k := range x.limbs {
				x.limbs[k] = span{min(x.limbs[k].lo, b[i].limbs[k].lo), max(x.limbs[k].hi, b[i].limbs[k].hi)}
			}
			r = append(r, &x)
		}
		return r
	}
	with := func(t *laneStep, in, out []*waiting) *laneStep {
		c := *t
		c.in, c.out, c.sums = in, out, nil
		for _, a := range t.sums {
			a = slices.Clone(a)
			for i := range a {
				if j := slices.Index(t.in, a[i].waiting); j >= 0 {
					a[i].waiting = in[j]
				} else if a[i].waiting != nil { // the step's own product
					out[0].by, a[i].waiting = &c, out[0]
				}
			}
			c.sums = append(c.sums, a)
		}
		return &c
	}
	for _, p := range pieces {
		if p.Label == label && p.Seeds == seeds && s.kind != "sums" {
			c := with(p.step, wide(p.step.in, s.in), wide(p.step.out, s.out))
			if holds(func() { require(shapeOf(c) == shapeOf(s), "another text") }) {
				p.step, p.In, p.Out = c, limbRanges(c.in), limbRanges(c.out)
				return
			}
		}
	}
	p := &stagePiece{Kind: s.kind, Label: label, Seeds: seeds, In: limbRanges(s.in), Out: limbRanges(s.out), Forms: s.forms, step: s}
	for _, a := range s.sums {
		var l [][7]int64
		for _, t := range a {
			// −1 is the constant one, or the step's own product
			l = append(l, [7]int64{int64(slices.Index(s.in, t.waiting)), t.times, t.lanes[0], t.lanes[1], t.lanes[2], t.lanes[3], int64(t.mask)})
		}
		p.Sums = append(p.Sums, l)
	}
	pieces = append(pieces, p)
}

func writePieces() {
	if f := os.Getenv("STAGES"); f != "" {
		b, _ := json.Marshal(pieces)
		os.WriteFile(f, b, 0o644)
	}
}

func holds(check func()) (ok bool) {
	defer func() { ok = recover() == nil }()
	check()
	return
}
