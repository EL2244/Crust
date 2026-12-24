package fastp

import "math/big"

// bigField is the oracle: a field on math/big.
type bigField struct {
	p *big.Int
	w []big.Int
}

func (f bigField) op(d, a, b vec, op func(z, x, y *big.Int) *big.Int) {
	for i := range d.n {
		z := op(new(big.Int), &f.w[a.at+min(i, a.n-1)], &f.w[b.at+i%b.n])
		f.w[d.at+i].Mod(z, f.p)
	}
}
func (f bigField) mul(d, a, b vec)    { f.op(d, a, b, (*big.Int).Mul) }
func (f bigField) sqr(d, a vec)       { f.op(d, a, a, (*big.Int).Mul) }
func (f bigField) add(d, a, b vec)    { f.op(d, a, b, (*big.Int).Add) }
func (f bigField) sub(d, a, b vec)    { f.op(d, a, b, (*big.Int).Sub) }
func (f bigField) mov(d, a vec)       { f.op(d, a, a, func(_, x, _ *big.Int) *big.Int { return x }) }
func (f bigField) set(i int, w words) { b := make([]byte, 72); w.fillBytes(b); f.w[i].SetBytes(b) }
func (f bigField) get(i int) words    { return wordsOf(&f.w[i]) }
func (f bigField) clear()             { clear(f.w) }

func (f bigField) table(t []uint64, x, y vec, order []uint16, _ bool) []uint64 {
	if t == nil {
		t = make([]uint64, 18*x.n)
	}
	for i, at := range order {
		a, b := f.get(x.at+i), f.get(y.at+i)
		copy(t[18*int(at):], append(a[:], b[:]...))
	}
	return t
}

func (f bigField) pick(x, y vec, t []uint64, digits []uint16) {
	for i, d := range digits {
		d &^= mark
		f.set(x.at+i, words(t[18*int(d>>1):]))
		f.set(y.at+i, words(t[18*int(d>>1)+9:]))
		if w := &f.w[y.at+i]; d&1 == 1 {
			w.Mod(w.Neg(w), f.p)
		}
	}
}

func (f bigField) scan(x, y vec, t []uint64, digits []uint16) { f.pick(x, y, t, digits) }
