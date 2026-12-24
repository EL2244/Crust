package main

// Sums of affine points over common denominators, for the combs of both curves (chapter 5).

// A pair (x, n) at the scale F is the point (x/F², n/(2F³)). A leaf has y in the place of n.
type pointPair struct {
	x, n sum
	of   signs
}

// level adds neighbours at one scale F. With the differences h of their x, Q = Π h and l = Q/h, the sums come out at 2QF,
// or at QF for leaves. A point that is left over is taken there, by q2 and 2·q3 in both cases. Q takes a further factor if
// there is one. The l come from running products; opposites and cofactors have them from a tree, whose paths are shorter.
//
//	        new scale  q2   q3   since
//	leaves  QF         Q²   Q³   the slope is l·(y_b − y_a), and y_a + y_b stands for (n_a + n_b)/2
//	else    2QF        4Q²  4Q³  the slope is l·(n_b − n_a), and (2Q)³·(n_a + n_b)/2 = 4Q³·(n_a + n_b)
func (m *program) level(p []pointPair, leaves bool, by ...sum) (out []pointPair, q sum) {
	n := len(p) / 2
	require(n > 1 || by == nil, "a factor without a place")
	h := func(i int) sum { return xApart(p[2*i:]) }
	more := func(x sum) sum {
		if by == nil {
			return x
		}
		return m.mul(x, by[0])
	}
	before := []sum{more(h(0))} // products of the first h
	for i := 1; i < n; i++ {
		before = append(before, m.mul(h(i), before[i-1]))
	}
	q = before[n-1]
	q2 := m.sqr(q.by(int64(2 - oneIf(leaves))))
	q3, after := m.mul(q2, q), h(n-1)
	out = make([]pointPair, n)
	for i := n - 1; i >= 0; i-- {
		l := after
		if n == 1 {
			l = nil
		} else if i == n-1 {
			l = before[n-2]
		} else if i > 0 {
			l, after = m.mul(after, before[i-1]), m.mul(h(i), after)
		} else {
			l = more(after)
		}
		out[i] = m.chord(p[2*i], p[2*i+1], l, q2, q3)
	}
	if last := p[len(p)-1]; len(p) > 2*n {
		out = append(out, m.scaled(last, q2, q3))
	}
	return out, q
}

// xApart is the difference of the x of two points.
func xApart(p []pointPair) sum { return p[1].x.less(p[0].x) }

// scaled takes a point to another scale.
func (m *program) scaled(p pointPair, q2, q3 sum) pointPair {
	return pointPair{m.mul(p.x, q2), m.mul(p.n.by(2), q3), p.of}
}

// chord is −(a + b).
func (m *program) chord(a, b pointPair, l, q2, q3 sum) pointPair {
	a.of.and(b.of).neverZero(m.group)
	p := m.chordOf(a.x.and(b.x), b.n.less(a.n), a.n.and(b.n), l, q2, q3)
	p.of = a.of.and(b.of)
	return p
}

// chordOf makes −(a + b) from xs = x_a + x_b, the rise s = n_b − n_a and ns = n_a + n_b. Without l, the rise is the slope.
func (m *program) chordOf(xs, s, ns, l, q2, q3 sum) pointPair {
	v := m.lines("w = xs*q2", map[string]sum{"xs": xs, "s": s, "ns": ns, "l": l, "q2": q2, "q3": q3})
	if l != nil {
		m.lines("s = s*l", v)
	}
	m.lines("X = s*s - w; | t ~ 2*X - w; N = s*t + ns*q3", v)
	return pointPair{x: v["X"], n: v["N"]}
}

// alone is −(a + b) at the scale times 2hl, for the difference h of their x.
func (m *program) alone(p []pointPair, l sum) pointPair {
	q := m.mul(xApart(p), l)
	q2 := m.sqr(q.by(2))
	return m.chord(p[0], p[1], l, q2, m.mul(q2, q))
}

// others is the product of the other lanes' scales, and that of all.
func (m *program) others(scale sum) (l, all sum) {
	two, l := m.across(scale)
	if m.wide {
		l = m.mul(l, m.mul(two, two.from(2, 3, 0, 1)).from(otherHalf[:]...))
	}
	return l, m.mul(scale, l)
}
