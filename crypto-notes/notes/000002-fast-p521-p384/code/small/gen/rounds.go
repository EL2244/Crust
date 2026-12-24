package main

import "strings"

// A round makes four products side by side (chapter 10): a line of formula.go with four values, of which _ is not used.
// avx2 and mulx read these lines. ifma does not: ifmaloops.go writes the same products out.

// twiceLines is fastp_plane_double of c/formulas.c, on the state (s, eta, t, H).
const twiceLines = `
	ee, G, u, tt = (H - s - t)*(H - s - t), (H - s - t)*s, (H - s)*(H - s), t*t
	s, eta, t, H = G*ee, (G - u)*eta, (G - u)*(G - u), (G - u)*tt`

// stepLines is fastp_step of c/formulas.c, with each sum put off to the factors that read it: X = a + D, h = b − X,
// H = b + 2X, N = w − me, r = ne − N, E = rr − 2IH and k = Er + dI. Here I = h², IH = 2I·H, d = 2N·h, dI = 2d·I, D = 2k·d and
// Nn = 2N·(k + dI). The column is (x, n), the one before had m for n, and the next has v for x.
const stepLines = `
	ne, I, me, _  = n*e, (b - a - D)*(b - a - D), m*e, _
	rr, IH, d, _  = (ne + me - w)*(ne + me - w), 2*I*(b + 2*a + 2*D), (2*w - 2*me)*(b - a - D), _
	Er, EE, dI, _ = (rr - 2*IH)*(ne + me - w), (rr - 2*IH)*(rr - 2*IH), 2*d*I, _
	D, EEE, Nn, z = (2*Er + 2*dI)*d, EE*(rr - 2*IH), (Er + 2*dI)*(2*w - 2*me), z*EE
	e, a, w, b    = e*EEE, x*z, (2*Er + 2*dI)*(Nn + EE), v*z`

var twiceRounds, stepRounds = laneRounds(twiceLines), laneRounds(stepLines)

// A round has the results and both factors by lanes. Factors are spelled out, one load a name: 2*a - b is a+a-b. They begin with a plus.
type round struct{ out, a, b string }

func laneRounds(text string) (list []round) {
	spelled := func(sum []monomial, times int) (s string) {
		for _, t := range sum {
			require(t.a == nil && t.call == "", "a factor is a sum of names")
			c := t.c * times
			s += strings.Repeat(map[bool]string{false: "+", true: "-"}[c < 0]+t.name, max(c, -c))
		}
		require(s[0] == '+', "a factor begins with a plus")
		return s[1:]
	}
	for _, l := range formulas(text) {
		l.knows()
		var a, b []string
		for lane := range l.names {
			t := l.terms(lane)
			require(l.sign == "=" && len(t) == 1 && (t[0].a != nil || t[0].name == "_" && t[0].c == 1 && t[0].call == ""), "a lane has one product: "+l.text)
			if t[0].a == nil {
				a, b = append(a, "_"), append(b, "_")
			} else {
				a, b = append(a, spelled(t[0].a, t[0].c)), append(b, spelled(t[0].b, 1))
			}
		}
		list = append(list, round{strings.Join(l.names, " "), strings.Join(a, " "), strings.Join(b, " ")})
	}
	return list
}

// places numbers the results: result j of round i is element 4i + j.
func places(list []round) map[string]int {
	place := map[string]int{}
	for i, r := range list {
		out, a, b := strings.Fields(r.out), strings.Fields(r.a), strings.Fields(r.b)
		if len(out) != 4 || len(a) != 4 || len(b) != 4 {
			panic("a round has four lanes")
		}
		for lane, name := range out {
			unused := name == "_"
			if _, twice := place[name]; twice || unused != (a[lane] == "_") || unused != (b[lane] == "_") {
				panic("a result is made twice, or lacks a factor: " + name)
			}
			if !unused {
				place[name] = 4*i + lane
			}
		}
	}
	return place
}

// placeOf is the place of a name that has to have one.
func placeOf(place map[string]int, name string) int {
	at, found := place[name]
	if !found {
		panic(name + " has no place")
	}
	return at
}

type summand struct {
	name  string
	minus bool
}

// summands takes a spelled factor such as "H-s-t" apart. It cannot begin with a minus.
func summands(sum string) (list []summand) {
	if sum == "_" {
		return nil
	}
	for _, s := range strings.Split(strings.ReplaceAll(sum, "-", "+-"), "+") {
		name, minus := strings.CutPrefix(s, "-")
		if name == "" {
			panic(sum)
		}
		list = append(list, summand{name, minus})
	}
	return list
}

const allLanes = 15

// has says whether a set of lanes, a bit for each, has the lane.
func has(set, lane int) bool { return set>>lane&1 == 1 }

// sameLanes are those in which both factors are the same sum. There b is a copy of a.
func sameLanes(a, b []string) (same int) {
	for lane := range a {
		if a[lane] == b[lane] {
			same |= 1 << lane
		}
	}
	return same
}
