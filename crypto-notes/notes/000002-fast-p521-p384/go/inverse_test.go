package fastp

import "testing"

func BenchmarkInverse(b *testing.B) {
	for _, c := range []*curve{p384(), p521()} {
		name := c.Params().Name
		for i, m := range []*modulus{c.p, c.n} {
			x := c.rr
			b.Run(name+"/secret/"+"pn"[i:i+1], func(b *testing.B) {
				for b.Loop() {
					x = m.inverse(&x, false)
				}
			})
		}
		x := c.rr
		b.Run(name+"/public/n", func(b *testing.B) {
			for b.Loop() {
				x = c.n.inverse(&x, true)
			}
		})
		b.Run(name+"/mul/n", func(b *testing.B) {
			for b.Loop() {
				x = c.n.mul(&x, &c.rr)
			}
		})
	}
}
