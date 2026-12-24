package main

import (
	"fmt"
	"sort"
	"strings"
)

// ShareList is one share of each value from each party of pts.
type ShareList struct {
	F    Field
	pts  []int
	rows [][]uint64
}

// Findings of one failure, by index.
type Findings struct {
	named, silent []int
	disputes      [][2]int
	misfit        *ShareList
}

func (F *Findings) any() bool {
	return len(F.named)+len(F.silent)+len(F.disputes) > 0 || F.misfit != nil
}
func ints2s(v []int) string { return strings.ReplaceAll(fmt.Sprint(v), " ", ", ") }
func pairs2s(v [][2]int) string {
	var s []string
	for _, p := range v {
		s = append(s, fmt.Sprintf("(%d, %d)", p[0], p[1]))
	}
	return "[" + strings.Join(s, ", ") + "]"
}
func (F *Findings) String() string {
	s := fmt.Sprintf("named %s disputes %s silent %s", ints2s(F.named), pairs2s(F.disputes), ints2s(F.silent))
	if F.misfit != nil {
		s += " misfit"
	}
	return s
}

func evalPoly(F Field, c []uint64, x int) uint64 {
	var s uint64
	for i := len(c) - 1; i >= 0; i-- {
		s = F.Add(F.Mul(s, uint64(x)), c[i])
	}
	return s
}

// decode is the Berlekamp-Welch decoder; nil stands for no result.
func decode(F Field, xs []int, ys []uint64, f int) []uint64 {
	n := len(xs)
	if n < f+1 {
		return nil
	}
	e := (n - f - 1) / 2
	nq := f + e + 1
	cols := nq + e
	A := make([][]uint64, n)
	for i, x := range xs {
		A[i] = make([]uint64, cols+1)
		for k := 0; k < nq; k++ {
			A[i][k] = F.Pow(uint64(x), uint64(k))
		}
		for k := 0; k < e; k++ {
			A[i][nq+k] = F.Neg(F.Mul(ys[i], A[i][k]))
		}
		A[i][cols] = F.Mul(ys[i], F.Pow(uint64(x), uint64(e)))
	}
	sol, r := make([]uint64, cols), 0
	var piv []int
	for c := 0; c < cols && r < n; c++ {
		p := r
		for p < n && A[p][c] == 0 {
			p++
		}
		if p == n {
			continue
		}
		A[p], A[r] = A[r], A[p]
		inv := F.Inv(A[r][c])
		for k := range A[r] {
			A[r][k] = F.Mul(A[r][k], inv)
		}
		for i := range A {
			if t := A[i][c]; i != r && t != 0 {
				for k := range A[i] {
					A[i][k] = F.Sub(A[i][k], F.Mul(t, A[r][k]))
				}
			}
		}
		piv, r = append(piv, c), r+1
	}
	for i := r; i < n; i++ {
		if A[i][cols] != 0 {
			return nil
		}
	}
	for i, c := range piv {
		sol[c] = A[i][cols]
	}
	q, E := sol[:nq], append(append([]uint64{}, sol[nq:]...), 1)
	out := make([]uint64, f+1)
	for d := f; d >= 0; d-- {
		out[d] = q[d+e]
		for k := range E {
			q[d+k] = F.Sub(q[d+k], F.Mul(out[d], E[k]))
		}
	}
	miss := 0
	for i, x := range xs {
		if evalPoly(F, out, x) != ys[i] {
			miss++
		}
	}
	if miss > e {
		return nil
	}
	return out
}

// State of sections 9 and 10
type State struct {
	N, T, f             int
	Id, Late, Susp      []int
	Disp, Match         [][2]int
	wide, stuck, failed bool
	said                []string
}

func newState(T, N int) *State { return &State{N: N, T: T, f: (T - 1) / 2} }
func union(a []int, b ...int) []int {
	o := append([]int{}, a...)
	for _, x := range b {
		if !has(o, x) {
			o = append(o, x)
		}
	}
	sort.Ints(o)
	return o
}
func ends(l [][2]int) []int {
	var o []int
	for _, p := range l {
		o = union(o, p[0], p[1])
	}
	return o
}
func outside(l [][2]int, O []int) [][2]int {
	var o [][2]int
	for _, p := range l {
		if !has(O, p[0]) && !has(O, p[1]) {
			o = append(o, p)
		}
	}
	return o
}
func apart(l [][2]int) [][2]int {
	var o [][2]int
	for _, p := range l {
		if len(outside([][2]int{p}, ends(o))) == 1 {
			o = append(o, p)
		}
	}
	return o
}
func cover(l [][2]int, k int) ([]int, bool) {
	if len(l) == 0 {
		return nil, k >= 0
	}
	for _, x := range l[0] {
		if k > 0 {
			if c, ok := cover(outside(l, []int{x}), k-1); ok {
				return union(c, x), true
			}
		}
	}
	return nil, false
}
func leastCover(l [][2]int, bound int) ([]int, bool) {
	for k := 0; k <= bound; k++ {
		if c, ok := cover(l, k); ok {
			return c, true
		}
	}
	return nil, false
}
func matchCover(l [][2]int, cov []int) ([][2]int, bool) {
	if len(cov) == 0 {
		return nil, true
	}
	for _, p := range l {
		if p[0] == cov[0] || p[1] == cov[0] {
			if m, ok := matchCover(outside(l, p[:]), without(without(cov, p[0]), p[1])); ok {
				return append(m, p), true
			}
		}
	}
	return nil, false
}
func (L *ShareList) at(k int, set []int) []uint64 {
	var o []uint64
	for _, i := range set {
		o = append(o, L.rows[placeIn(L.pts, i)][k])
	}
	return o
}
func (L *ShareList) off(k int, set []int, pol []uint64) []int {
	var o []int
	for n, v := range L.at(k, set) {
		if evalPoly(L.F, pol, set[n]) != v {
			o = append(o, set[n])
		}
	}
	return o
}
func minus(a, b []int) []int {
	var o []int
	for _, x := range a {
		if !has(b, x) {
			o = append(o, x)
		}
	}
	return o
}

// Algorithm 11; it returns the open coordinate, or -1
func (s *State) judge(L *ShareList) int {
	for {
		U, k := minus(L.pts, s.Id), -1
		for c := 0; c < len(L.rows[0]) && k < 0 && len(U) > s.f+1; c++ {
			var rows [][]uint64
			for _, v := range L.at(c, U) {
				rows = append(rows, []uint64{v})
			}
			if _, ok := fit0(L.F, U, rows, s.f); !ok {
				k = c
			}
		}
		if k < 0 {
			s.said = append(s.said, fmt.Sprintf("the shares of U = %v fit", U))
			return -1
		}
		aside := outside(s.Match, s.Id)
		Y := minus(U, ends(aside))
		pol, need := decode(L.F, Y, L.at(k, Y), s.f), 2*s.f+1-len(s.Id)-len(aside)
		if pol == nil || len(Y)-len(L.off(k, Y, pol)) < need {
			s.said = append(s.said, fmt.Sprintf("coordinate %d is open on Y = %v", k, Y))
			return k
		}
		s.said = append(s.said, fmt.Sprintf("coordinate %d: Pol meets %d of Y = %v (needs %d), off it %v", k, len(Y)-len(L.off(k, Y, pol)), Y, need, L.off(k, U, pol)))
		s.Id = union(s.Id, L.off(k, U, pol)...)
	}
}

// Algorithm 12
func (s *State) note(F *Findings) {
	s.failed, s.said = true, nil
	before := len(s.Id)
	for _, p := range F.disputes {
		fresh := true
		for _, q := range s.Disp {
			fresh = fresh && q != p && q != [2]int{p[1], p[0]}
		}
		if fresh {
			s.Disp = append(s.Disp, p)
		}
	}
	s.Id = union(s.Id, F.named...)
	for _, i := range ends(s.Disp) {
		if len(s.Disp)-len(outside(s.Disp, []int{i})) > s.f {
			s.Id = union(s.Id, i)
		}
	}
	s.Late = append(minus(s.Late, F.silent), F.silent...)
	if F.misfit == nil {
		return
	}
	k := s.judge(F.misfit)
	if k < 0 || len(s.Id) > before {
		return
	}
	W := F.misfit.pts
	if s.wide {
		if len(s.Late) > 0 {
			s.Late = s.Late[1:]
		} else {
			s.stuck = true
		}
	} else if pol := decode(F.misfit.F, W, F.misfit.at(k, W), s.f); pol != nil {
		s.Susp = union(s.Susp, F.misfit.off(k, W, pol)...)
	} else {
		s.wide, s.Susp = true, nil
	}
}

// Algorithm 13 and the choice of kappa; W is nil for no result
func (s *State) choose(conf int) (W, S []int, K, kappa int) {
	e := s.N - s.T
	O := union(union(s.Id, s.Late...), s.Susp...)
	if len(s.Susp) > 0 && len(O)+len(apart(outside(s.Disp, O))) > min(s.f, e)/2 {
		s.wide, s.Susp = true, nil
	}
	if 2*len(s.Id) >= s.f {
		s.wide = false
	}
	O = union(s.Id, s.Susp...)
	for n := len(s.Late) - 1; n >= 0; n-- {
		O2 := union(O, s.Late[n])
		if _, ok := leastCover(outside(s.Disp, O2), e-len(O2)); !ok {
			break
		}
		O = O2
	}
	ap := apart(outside(s.Disp, O))
	for n := len(ap); n >= 0 && !s.stuck; n-- {
		O2 := union(O, ends(ap[:n])...)
		cov, ok := leastCover(outside(s.Disp, O2), e-len(O2))
		if !ok {
			continue
		}
		m, ok := matchCover(outside(s.Disp, O2), cov)
		if !ok {
			panic("no pairs for a least cover")
		}
		s.Match = append(append([][2]int{}, ap[:n]...), m...)
		all := minus(seq(1, s.N+1), union(O2, cov...))
		if W = all; !s.wide {
			W = all[:s.T]
		}
		if K = conf; s.failed {
			K = 4
		}
		S = W
		if kmax := (len(all) - 2*s.f + 1) / 2; s.f >= 3 && kmax >= 2 {
			for kappa = 2; ceil(256, kappa) != ceil(256, kmax); kappa++ {
			}
			S = all[:max(len(W), 2*(s.f+kappa-1)+1)]
		}
		return
	}
	return nil, nil, 0, 0
}
func (s *State) conclude(F *Findings) string {
	s.note(F)
	W, S, K, kappa := s.choose(8)
	return fmt.Sprintf("%s Id %v Disp %s Late %v Susp %v wide %v stuck %v; Choose W %v S %v K %d kappa %d Match %s",
		strings.Join(s.said, "; "), s.Id, pairs2s(s.Disp), s.Late, s.Susp, s.wide, s.stuck, W, S, K, kappa, pairs2s(s.Match))
}
