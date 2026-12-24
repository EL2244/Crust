//go:build !amd64

package fastp

// Only amd64 places these frames (frame_amd64.go).

func (g *generator) nonce(nonce *words, key *PrivateKey, e *words, further []byte) {
	g.derive(nonce, key, e, further)
}

func (w *work) secretSum(p *comb, u *words) (x, y, powers vec) { return sum(w, side{p, u}, side{}) }
