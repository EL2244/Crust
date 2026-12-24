package main

import "fmt"

// The part of [k]P on P-384 that runs in four lanes, one for each part or column (split384.go).

// across returns the product with the neighbouring lane, and that of the three other lanes.
func (m *program) across(own sum) (pair, others sum) {
	next := own.from(1, 0, 3, 2)
	pair = m.mul(own, next)
	return pair, m.mul(next, pair.from(2, 3, 0, 1))
}

func (m *program) carried(a sum) sum { return sum{{m.hold(a, carriedSum), 1, inOrder, allLanes}} }

// planeEntry384 takes P = (x/z², n/(2z³)) to the state (s, eta, t, H) of 2P, which the catalogue names by P
// (plane-entry-affine-5m6s, at the scale z).
const planeEntry384 = `
	nz, zz = n*z, z*z
	M, q = (x - zz)*(3*x + 3*zz), n*n
	MM, xq, qq = M*M, x*q, q*q
	D = 3*xq - MM
	DD, MD = D*D, M*D
	N ~ 2*MD - qq
	s, eta, t, T = DD*D, nz*N, N*N, (2*MD)*N
	H = T - t`

// intoPlane writes these lines for the lanes (x, n, z, n). It chooses lanes by hand, to move few, and TestLaneEnds holds it to the lines.
func (m *program) intoPlane(p sum) sum {
	const upper = lane1 | lane2 | lane3
	z := m.mul(p, p.lane(2)) // (_, nz, z², _)
	zz := z.lane(2).only(lane0)
	Mq := m.mul(p.less(zz), m.carried(p.and(p.by(2).only(lane0)).and(zz.by(3))))                         // (M, q, _, _)
	r := m.mul(Mq.from(0, 0, 1, 1).only(allLanes-lane1).and(p.lane(0).only(lane1)), Mq.from(0, 1, 1, 1)) // (M², xq, q², _)
	D := m.carried(r.lane(1).only(allLanes).by(3).less(r.lane(0).only(allLanes)))
	d := m.mul(Mq.lane(0).only(upper).and(D.only(lane0)), D) // (D², MD, MD, MD)
	N := d.by(2).less(r.lane(2).only(allLanes)).only(upper)
	left := d.only(allLanes - lane1).and(d.only(lane2 | lane3)).less(r.lane(2).only(lane2)).and(z.only(lane1)) // (D², nz, N, 2MD)
	e := m.mul(left, N.and(D.only(lane0)))                                                                     // (s, eta, t, H + t)
	return m.carried(e.less(e.lane(2).only(lane3)))
}

// A plane384 is a state of the slope plane in each lane, with w = H − s.
type plane384 struct{ s, eta, t, H sum }

func (a plane384) w() sum { return a.H.less(a.s) }

// odd384 returns P, 3P, …, 15P as (x, y), from the states of 2P, 4P and 8P (catalogue, plane-multiples-5m1s and
// six-sums-unknown-z). All lanes have one scale, the product of half in the lanes 0 and 2. Let (X, Y) stand for the point
// (3X, 9Y) at a scale Z. With l = w + t + s and B = 4t(w + s), a state of 2R gives 3R = (l² − 2B − 4tw, 3B(w − t)) and
// R = (X(3R) + 3B, 3sB). Z is known by Z⁴ = 9K, since a = −3, and Z³ = 9v. The other entries are 4P or 12P, ± P or 3P.
func (m *program) odd384(a [3]plane384) (x, y [8]sum, half sum) {
	v := map[string]sum{"eta0": a[0].eta, "eta2": a[2].eta, "s2": a[2].s}
	v["r"] = m.mul(m.mul(a[0].w().less(a[0].t), a[1].w().less(a[1].t)), a[2].eta) // brings the first state and the third to one Z
	for i, by := range []string{"r", "eta0"} {                                    // P and 3P, then 4P and 12P
		u := m.lines(`
			w = w*by; t = t*by; s = s*by
			B = (4*t)*(w + s); C = (4*t)*w
			l ~ w + s + t
			X3 = l*l - 2*B - C
			X1 = X3 + 3*B; Y1 = (3*B)*s; Y3 = (3*B)*(w - t)`, map[string]sum{"w": a[2*i].w(), "t": a[2*i].t, "s": a[2*i].s, "by": v[by]})
		if i == 0 {
			v["X1"], v["X3"], v["Y1"], v["Y3"] = u["X1"], u["X3"], u["Y1"], u["Y3"]
		} else {
			v["X4"], v["X12"], v["Y4"], v["Y12"], v["l4"] = u["X1"], u["X3"], u["Y1"], u["Y3"], u["l"]
		}
	}
	// D is the product of the differences d of x. All lanes go to the product of their K·D, this one by F, and e = 3F/d.
	m.lines(`
		ee = eta2*eta0
		v = ee*ee; v = (6*ee)*v; v = (4*s2)*v
		lY = l4*Y4
		K = X4*X4 - 2*lY
		d0 ~ X1 - X4; d1 ~ X4 - X3; d2 ~ X1 - X12; d3 ~ X3 - X12
		p0 = d0*d1; p1 = d2*d3
		D = p0*p1
		DK = D*K`, v)
	half, v["others"] = m.across(v["DK"])
	m.lines(`
		vo = v*others
		F = vo*D; q0 = (3*vo)*p1; q1 = (3*vo)*p0
		e0 = q0*d1; e1 = q0*d0; e2 = q1*d3; e3 = q1*d2
		f2 = (3*F)*F; f3 = (3*F)*f2
		x1 = X1*f2; x3 = X3*f2; y1 = Y1*f3; y3 = Y3*f3
		x4 = X4*f2; x12 = X12*f2`, v)
	x[0], x[1], y[0], y[1] = v["x1"], v["x3"], v["y1"], v["y3"]
	get := func(name ...any) sum {
		a := v[fmt.Sprint(name...)]
		require(a != nil, "no value")
		return a
	}
	for A, far := range []int{4, 12} {
		for B, near := range []int{1, 3} {
			for _, sign := range []int64{1, -1} {
				entry := (far + int(sign)*near) / 2
				if entry < 2 {
					continue // 4P − 3P and 4P − P are there
				}
				rise := get("Y", far).less(get("Y", near).by(sign))
				if entry == 3 { // d1 is turned round
					rise = rise.by(-1)
				}
				u := m.lines("s = s*l; X = s*s - xb - xa; Y = (X - xa)*s - ya", // s has the other sign
					map[string]sum{"s": rise, "l": get("e", 2*A+B), "xa": x[B], "ya": y[B].by(sign), "xb": get("x", far)})
				x[entry], y[entry] = u["X"], u["Y"]
			}
		}
	}
	return x, y, half
}

// Two points at one scale are given by the differences and sums of their x and of their n.
type twoPoints struct{ h, x, rise, n sum }

func pointsOf(a, b pointPair) twoPoints {
	return twoPoints{b.x.less(a.x), a.x.and(b.x), b.n.less(a.n), a.n.and(b.n)}
}

// tree has the products of neighbours, level by level.
func (m *program) tree(h []sum) (up [][]sum) {
	for up = [][]sum{h}; len(h) > 1; up = append(up, h) {
		var next []sum
		for i := 0; i+1 < len(h); i += 2 {
			next = append(next, m.mul(h[i], h[i+1]))
		}
		h = append(next, h[len(h)&^1:]...)
	}
	return up
}

// outside has for each leaf of a tree o times the product of all others; o may be missing.
func (m *program) outside(up [][]sum, o sum) []sum {
	l := []sum{o}
	for i := len(up) - 2; i >= 0; i-- {
		var next []sum
		for j := range up[i] {
			if above := l[j/2]; j^1 == len(up[i]) {
				next = append(next, above)
			} else if above == nil {
				next = append(next, up[i][j^1])
			} else {
				next = append(next, m.mul(above, up[i][j^1]))
			}
		}
		l = next
	}
	return l
}

// opposites returns −(a + b) for each pair, at the scale times q·o for (x, y) and 2q·o for (x, n), where q is the product of
// all h, on top of the tree; o may be missing.
func (m *program) opposites(p []twoPoints, up [][]sum, o sum, by int64) (out []pointPair) {
	q := up[len(up)-1][0]
	if o != nil {
		q = m.mul(q, o)
	}
	l := m.outside(up, o)
	q2 := m.sqr(q.by(by))
	q3 := m.mul(q2, q)
	for i, a := range p {
		out = append(out, m.chordOf(a.x, a.rise, a.n, l[i], q2, q3))
	}
	return out
}

// columns384 adds the entries of the four parts: column 4v + l is lane l of out[v]. look gives those of parts 2h and
// 2h + 1. All come out at the scale Z.
func (m *program) columns384(half sum, look func(v, h int) twoPoints) (out []pointPair, Z sum) {
	differences := func(p []twoPoints) (h []sum) {
		for _, a := range p {
			h = append(h, a.h)
		}
		return h
	}
	var first, second []twoPoints
	for i := range 12 {
		first = append(first, look(i/2, i%2))
	}
	up := m.tree(differences(first))
	sums := m.opposites(first, up, nil, 1)
	for v := range 6 {
		second = append(second, pointsOf(sums[2*v], sums[2*v+1]))
	}
	upper := m.tree(differences(second))
	both, others := m.across(m.mul(upper[len(upper)-1][0], up[len(up)-1][0]))
	half = m.mul(half, both)
	return m.opposites(second, upper, others, 2), m.mul(half.by(2), half.from(2, 3, 0, 1))
}
