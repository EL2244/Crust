package main

import "testing"

// wrongly writes the loops in 512 bits of a field after a change.
func wrongly(p *ifmaField) {
	f := x86File()
	f.forIFMA, lanes = true, 8
	defer func() { lanes, paired = 4, false }()
	p.chains(f)
}

func TestChainsRefuse(t *testing.T) {
	wrongly(ifma384)
	wrongly(ifma521)
	for _, c := range []struct {
		why    string
		x      *int64
		by     int64
		curves *ifmaField
	}{
		{"a number may be negative", &downStep, 1 << 55, ifma384},
		{"a number may be negative", &quadSpare, 1 << 20, ifma384},
		{"top leaves 16 bits", &quadSpare, 1 << 32, ifma384},
		{"is not within", &quadLift, 1 << 40, ifma384},
		{"is not within", &quadLift, 1 << 47, ifma384},
		{"a number may be negative", &raisedB, 2, ifma384},
		{"a number may be negative", &raisedQ, 1, ifma521},
	} {
		old := *c.x
		*c.x = c.by
		refuses(t, c.why, func() { wrongly(c.curves) })
		*c.x = old
	}
}
