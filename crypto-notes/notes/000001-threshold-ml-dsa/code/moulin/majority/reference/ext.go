package main

import (
	"math/big"
	"math/bits"
	"sync"
)

// ---------- E = F_P[Z]/(Z^8-7) ----------
type E8 [8]uint64

func red128(hi, lo uint64) uint64 { _, r := bits.Div64(hi, lo, P); return r }

func e8mul(a, b *E8) E8 {
	var c E8
	var b7 E8
	for j := 1; j < 8; j++ {
		b7[j] = b[j] * 7 // < 2^47
	}
	for k := 0; k < 8; k++ {
		var H, L uint64
		for i := 0; i <= k; i++ {
			h, l := bits.Mul64(a[i], b[k-i])
			var cy uint64
			L, cy = bits.Add64(L, l, 0)
			H += h + cy
		}
		for i := k + 1; i < 8; i++ {
			h, l := bits.Mul64(a[i], b7[k+8-i])
			var cy uint64
			L, cy = bits.Add64(L, l, 0)
			H += h + cy
		}
		c[k] = red128(H, L)
	}
	return c
}
func e8add(a, b *E8) E8 {
	var c E8
	for i := range c {
		c[i] = addP(a[i], b[i])
	}
	return c
}
func e8sub(a, b *E8) E8 {
	var c E8
	for i := range c {
		c[i] = subP(a[i], b[i])
	}
	return c
}
func e8scal(a *E8, s uint64) E8 {
	var c E8
	for i := range c {
		c[i] = mulP(a[i], s)
	}
	return c
}
func e8base(s uint64) E8 { return E8{s} }
func e8powBig(a E8, e *big.Int) E8 {
	r := E8{1}
	for i := e.BitLen() - 1; i >= 0; i-- {
		r = e8mul(&r, &r)
		if e.Bit(i) == 1 {
			r = e8mul(&r, &a)
		}
	}
	return r
}
func e8pow(a E8, e uint64) E8 { return e8powBig(a, new(big.Int).SetUint64(e)) }

var e8invExp = func() *big.Int {
	x := new(big.Int).Exp(bigP(), big.NewInt(8), nil)
	return x.Sub(x, big.NewInt(2))
}()

func e8inv(a E8) E8 { return e8powBig(a, e8invExp) }
func e8batchInv(a []E8) []E8 {
	n := len(a)
	pre := make([]E8, n+1)
	pre[0] = E8{1}
	for i := range a {
		pre[i+1] = e8mul(&pre[i], &a[i])
	}
	inv := e8inv(pre[n])
	out := make([]E8, n)
	for i := n - 1; i >= 0; i-- {
		out[i] = e8mul(&inv, &pre[i])
		inv = e8mul(&inv, &a[i])
	}
	return out
}
func e8at(v []uint64, i int) E8 {
	var e E8
	copy(e[:], v[8*i:8*i+8])
	return e
}
func e8flat(a ...E8) []uint64 {
	out := make([]uint64, 0, 8*len(a))
	for i := range a {
		out = append(out, a[i][:]...)
	}
	return out
}

// accumulator of E8 x base products with lazy reduction
type acc8 struct {
	H, L [8]uint64
}

func (a *acc8) addScal(x *E8, s uint64) {
	for i := 0; i < 8; i++ {
		h, l := bits.Mul64(x[i], s)
		var cy uint64
		a.L[i], cy = bits.Add64(a.L[i], l, 0)
		a.H[i] += h + cy
	}
}
func (a *acc8) get() E8 {
	var c E8
	for i := range c {
		c[i] = red128(a.H[i]%P, a.L[i])
	}
	return c
}

// ---------- generic extension ----------
type Ext struct {
	F  Field
	D  int
	NR uint64
}

var EP8 = Ext{FP, 8, 7}
var EQ16 = Ext{FQ, 16, 5}
var EP16 = Ext{FP, 16, 7}
var EQ32 = Ext{FQ, 32, 5}

func (e Ext) Mul(a, b []uint64) []uint64 {
	if e.F.M == P && e.D == 8 {
		x, y := e8at(a, 0), e8at(b, 0)
		c := e8mul(&x, &y)
		return c[:]
	}
	c := make([]uint64, e.D)
	if e.F.M == Q {
		for k := 0; k < e.D; k++ {
			var lo, hi uint64
			for i := 0; i <= k; i++ {
				lo += a[i] * b[k-i]
			}
			for i := k + 1; i < e.D; i++ {
				hi += a[i] * b[k+e.D-i]
			}
			c[k] = (lo%Q + (hi%Q)*e.NR) % Q
		}
		return c
	}
	for k := 0; k < e.D; k++ {
		var lo, hi uint64
		for i := 0; i <= k; i++ {
			lo = addP(lo, mulP(a[i], b[k-i]))
		}
		for i := k + 1; i < e.D; i++ {
			hi = addP(hi, mulP(a[i], b[k+e.D-i]))
		}
		c[k] = addP(lo, mulP(hi, e.NR))
	}
	return c
}

// Comb = blind + sum gamma^(i+1) a_i
func (e Ext) Comb(gamma, blind []uint64, lists ...[]uint64) []uint64 {
	acc := make([]uint64, e.D)
	if e.F.M == P && e.D == 8 {
		var a E8
		g := e8at(gamma, 0)
		for l := len(lists) - 1; l >= 0; l-- {
			v := lists[l]
			for i := len(v) - 1; i >= 0; i-- {
				a[0] = addP(a[0], v[i])
				a = e8mul(&a, &g)
			}
		}
		copy(acc, a[:])
	} else {
		for l := len(lists) - 1; l >= 0; l-- {
			v := lists[l]
			for i := len(v) - 1; i >= 0; i-- {
				acc[0] = e.F.Add(acc[0], v[i])
				acc = e.Mul(acc, gamma)
			}
		}
	}
	for i := range acc {
		acc[i] = e.F.Add(acc[i], blind[i])
	}
	return acc
}

// ---------- DFT mod P ----------
type dftPlan struct {
	n   int
	tw  []uint64
	rev []int
}

var dftCache sync.Map

func getPlan(n int, root uint64) *dftPlan {
	key := [2]uint64{uint64(n), root}
	if v, ok := dftCache.Load(key); ok {
		return v.(*dftPlan)
	}
	p := &dftPlan{n: n, tw: make([]uint64, n/2+1), rev: make([]int, n)}
	p.tw[0] = 1
	for i := 1; i < len(p.tw); i++ {
		p.tw[i] = mulP(p.tw[i-1], root)
	}
	lg := bits.Len(uint(n)) - 1
	for i := 0; i < n; i++ {
		if lg > 0 {
			p.rev[i] = int(bits.Reverse(uint(i)) >> (64 - lg))
		}
	}
	dftCache.Store(key, p)
	return p
}

// a[j] <- sum_c a[c] root^(jc)
func (p *dftPlan) run(a []uint64) {
	n := p.n
	for i := 0; i < n; i++ {
		if j := p.rev[i]; i < j {
			a[i], a[j] = a[j], a[i]
		}
	}
	for ln := 1; ln < n; ln <<= 1 {
		st := n / (2 * ln)
		for s := 0; s < n; s += 2 * ln {
			for j := 0; j < ln; j++ {
				t := a[s+j+ln]
				if j > 0 {
					t = mulP(t, p.tw[j*st])
				}
				u := a[s+j]
				a[s+j] = addP(u, t)
				a[s+j+ln] = subP(u, t)
			}
		}
	}
}

const psi uint64 = 11602859195429

var psiPow, psiInvPow [256]uint64
var planF, planI *dftPlan

func init() {
	if powP(7, (P-1)/512) != psi {
		panic("psi")
	}
	pi := invP(psi)
	i256 := invP(256)
	psiPow[0], psiInvPow[0] = 1, i256
	for i := 1; i < 256; i++ {
		psiPow[i] = mulP(psiPow[i-1], psi)
		psiInvPow[i] = mulP(psiInvPow[i-1], pi)
	}
	planF = getPlan(256, mulP(psi, psi))
	planI = getPlan(256, mulP(pi, pi))
}

// slots of a polynomial mod P: a(psi^(2k+1))
func slots(a []uint64) []uint64 {
	o := make([]uint64, 256)
	for i := range o {
		o[i] = mulP(a[i], psiPow[i])
	}
	planF.run(o)
	return o
}
func unslots(s []uint64) []uint64 {
	o := append([]uint64{}, s...)
	planI.run(o)
	for i := range o {
		o[i] = mulP(o[i], psiInvPow[i])
	}
	return o
}

// ---------- Lagrange helpers ----------
// weights w_i with p(x) = sum w_i p(pts[i])
func lagr(F Field, pts []int, x int) []uint64 {
	w := make([]uint64, len(pts))
	for i, a := range pts {
		n, d := uint64(1), uint64(1)
		for j, b := range pts {
			if i != j {
				n = F.Mul(n, F.FromInt(int64(x-b)))
				d = F.Mul(d, F.FromInt(int64(a-b)))
			}
		}
		w[i] = F.Mul(n, F.Inv(d))
	}
	return w
}

// coefficient matrix: coef[r] = sum_i C[r][i] p(pts[i])
func invVand(F Field, pts []int) [][]uint64 {
	n := len(pts)
	C := make([][]uint64, n)
	for r := range C {
		C[r] = make([]uint64, n)
	}
	for i, a := range pts {
		poly := []uint64{1}
		d := uint64(1)
		for j, b := range pts {
			if i == j {
				continue
			}
			np := make([]uint64, len(poly)+1)
			nb := F.FromInt(int64(-b))
			for k, c := range poly {
				np[k] = F.Add(np[k], F.Mul(c, nb))
				np[k+1] = F.Add(np[k+1], c)
			}
			poly = np
			d = F.Mul(d, F.FromInt(int64(a-b)))
		}
		di := F.Inv(d)
		for r := 0; r < n; r++ {
			C[r][i] = F.Mul(poly[r], di)
		}
	}
	return C
}

func dot(F Field, w []uint64, rows [][]uint64, k int) uint64 {
	var s uint64
	for i := range w {
		s = F.Add(s, F.Mul(w[i], rows[i][k]))
	}
	return s
}

// Fit: rows[i] is the vector of shares of the party with index pts[i]. Tests degree deg, returns values at the points at.
func fitAt(F Field, pts []int, rows [][]uint64, deg int, at []int) ([][]uint64, bool) {
	base := pts[:deg+1]
	n := len(rows[0])
	ok := true
	for i := deg + 1; i < len(pts); i++ {
		w := lagr(F, base, pts[i])
		for k := 0; k < n; k++ {
			if dot(F, w, rows, k) != rows[i][k] {
				ok = false
			}
		}
	}
	out := make([][]uint64, len(at))
	for a, x := range at {
		w := lagr(F, base, x)
		out[a] = make([]uint64, n)
		for k := 0; k < n; k++ {
			out[a][k] = dot(F, w, rows, k)
		}
	}
	return out, ok
}
func fit0(F Field, pts []int, rows [][]uint64, deg int) ([]uint64, bool) {
	o, ok := fitAt(F, pts, rows, deg, []int{0})
	return o[0], ok
}

// Fit on symbols; returns the n values (coefficients, constant first, group after group)
func fitCoef(F Field, pts []int, rows [][]uint64, deg int, n int) ([]uint64, bool) {
	_, ok := fitAt(F, pts, rows, deg, nil)
	C := invVand(F, pts[:deg+1])
	g := len(rows[0])
	out := make([]uint64, 0, g*(deg+1))
	for k := 0; k < g; k++ {
		for r := 0; r <= deg; r++ {
			out = append(out, dot(F, C[r], rows, k))
		}
	}
	return out[:n], ok
}

func symbols(F Field, x []uint64, f int, j int) []uint64 {
	g := (len(x) + f) / (f + 1)
	out := make([]uint64, g)
	for k := 0; k < g; k++ {
		var s uint64
		for r := f; r >= 0; r-- {
			s = F.Mul(s, uint64(j))
			if i := (f+1)*k + r; i < len(x) {
				s = F.Add(s, x[i])
			}
		}
		out[k] = s
	}
	return out
}

// ---------- square roots mod P ----------
// P-1 = 2^17 * m
const twoAdic = 17
const oddM = (P - 1) >> twoAdic

var sqTab map[uint64]uint32 // g^k -> k for the 2^17 subgroup
var sqG, sqGinv uint64
var sqGinvPow []uint64

func init() {
	sqG = powP(7, oddM)
	sqGinv = invP(sqG)
	sqTab = make(map[uint64]uint32, 1<<twoAdic)
	sqGinvPow = make([]uint64, 1<<(twoAdic-1))
	x := uint64(1)
	for k := 0; k < 1<<twoAdic; k++ {
		sqTab[x] = uint32(k)
		x = mulP(x, sqG)
	}
	x = 1
	for k := range sqGinvPow {
		sqGinvPow[k] = x
		x = mulP(x, sqGinv)
	}
}

// root below P/2 of a nonzero square
func sqrtP(a uint64) (uint64, bool) {
	if a == 0 {
		return 0, false
	}
	w := powP(a, (oddM-1)/2)
	r := mulP(a, w) // a^((m+1)/2)
	t := mulP(r, w) // a^m
	k := sqTab[t]
	if k&1 == 1 {
		return 0, false
	}
	r = mulP(r, sqGinvPow[k/2])
	if r > P/2 {
		r = P - r
	}
	return r, true
}

func batchInvP(a []uint64) []uint64 {
	n := len(a)
	pre := make([]uint64, n+1)
	pre[0] = 1
	for i := range a {
		pre[i+1] = mulP(pre[i], a[i])
	}
	inv := invP(pre[n])
	out := make([]uint64, n)
	for i := n - 1; i >= 0; i-- {
		out[i] = mulP(inv, pre[i])
		inv = mulP(inv, a[i])
	}
	return out
}

// ---------- Gauss ----------
var tailHi, tailLo [156]uint64
var chainA [22]int64

func expNeg(num, den int64, prec uint) *big.Float {
	// e^{-num/den} = 1/e^{num/den}, by Taylor series after halving
	x := new(big.Float).SetPrec(prec).Quo(new(big.Float).SetPrec(prec).SetInt64(num), new(big.Float).SetPrec(prec).SetInt64(den))
	h := 12
	x.SetMantExp(x, -h)
	sum := new(big.Float).SetPrec(prec).SetInt64(1)
	term := new(big.Float).SetPrec(prec).SetInt64(1)
	for i := int64(1); i < 200; i++ {
		term.Mul(term, x)
		term.Quo(term, new(big.Float).SetPrec(prec).SetInt64(i))
		sum.Add(sum, term)
	}
	for i := 0; i < h; i++ {
		sum.Mul(sum, sum)
	}
	return new(big.Float).SetPrec(prec).Quo(new(big.Float).SetPrec(prec).SetInt64(1), sum)
}

var tailBig [156]*big.Int

func init() {
	const prec = 768
	var rho [156]*big.Float
	den := new(big.Float).SetPrec(prec).SetInt64(1)
	for k := int64(1); k <= 155; k++ {
		rho[k] = expNeg(k*k*100, 34848, prec)
		den.Add(den, rho[k])
		den.Add(den, rho[k])
	}
	tail := new(big.Int)
	mask := new(big.Int).SetUint64(^uint64(0))
	for k := 155; k >= 1; k-- {
		v := new(big.Float).SetPrec(prec).Quo(rho[k], den)
		v.SetMantExp(v, 128)
		m, _ := v.Int(nil)
		tail = new(big.Int).Add(tail, m)
		tailBig[k] = tail
		tailLo[k] = new(big.Int).And(tail, mask).Uint64()
		tailHi[k] = new(big.Int).Rsh(tail, 64).Uint64()
	}
	chainA[1], chainA[2] = 1, 6
	for i := 2; i < 21; i++ {
		chainA[i+1] = 7*chainA[i] - chainA[i-1]
	}
}

func gauss(b []byte) int64 {
	var lo, hi uint64
	for i := 0; i < 8; i++ {
		lo |= uint64(b[i]) << (8 * i)
		hi |= uint64(b[8+i]) << (8 * i)
	}
	odd := lo & 1
	lo = lo>>1 | hi<<63
	hi >>= 1
	// tails fall with k: binary search gives the same count as the scan
	a, z := 0, 155
	for a < z {
		k := (a + z + 1) / 2
		if tailHi[k] > hi || (tailHi[k] == hi && tailLo[k] > lo) {
			a = k
		} else {
			z = k - 1
		}
	}
	if odd == 1 {
		return -int64(a)
	}
	return int64(a)
}

// Chain(n0; last) on 16*(n0+1) bytes (or n0 blocks if last == 0)
func chain(b []byte, n0 int, last int64) int64 {
	var s int64
	for i := 1; i <= n0; i++ {
		s += chainA[i] * gauss(b[16*(i-1):])
	}
	if last != 0 {
		s += last * gauss(b[16*n0:])
	}
	return s
}
