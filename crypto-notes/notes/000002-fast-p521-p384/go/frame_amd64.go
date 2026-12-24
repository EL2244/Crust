package fastp

import "unsafe"

// Both functions find their place by the address of step, which a profile that inlined them would move into the
// caller's frame (TestPlacesNotInlined).

// nonce is derive, up to three steps down the stack. In an optimised build without purego its frames take less
// than a step on Zen. Without further bytes it drains slowly, unless the core is Intel's.
//
//go:noinline
func (g *generator) nonce(nonce *words, key *PrivateKey, e *words, further []byte) {
	var step [stackStep]byte
	if g.offset(uintptr(unsafe.Pointer(&step))) < hashFrom+hashRoom+stackStep {
		g.nonce(nonce, key, e, further)
		return
	}
	g.slowly = !intel && len(further) == 0
	g.derive(nonce, key, e, further)
}

// secretSum is sum, further down the stack. In an optimised build a step is shorter than sumRoom. In others it can miss
// the place, and stops a page below u, within what erasing clears (TestWipedFromAnyPlace).
//
//go:noinline
func (w *work) secretSum(p *comb, u *words) (x, y, powers vec) {
	if placeSums {
		var step [192]byte
		if at := uintptr(unsafe.Pointer(&step)); (sumTop-at)%4096 > sumRoom && uintptr(unsafe.Pointer(u))-at < 4096+sumRoom {
			return w.secretSum(p, u)
		}
	}
	return sum(w, side{p, u}, side{})
}
