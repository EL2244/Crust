package fastp

import (
	"io"
	"runtime"
	"runtime/pprof"
	"sync"
	"testing"
	"time"
)

// Calls survive a profile that samples often.
func TestProfiled(t *testing.T) {
	runtime.SetCPUProfileRate(20000) // which stays, though StartCPUProfile prints that it cannot set its own
	if err := pprof.StartCPUProfile(io.Discard); err != nil {
		t.Skip(err)
	}
	defer pprof.StopCPUProfile()
	var all sync.WaitGroup
	for _, c := range subjects() {
		key, private, public := c.keys()
		peer, _ := key.PublicKey.ECDH()
		kept := c.newPeer(peer, c.secret)
		once, _ := c.newPublicKey(&key.PublicKey, c.publicOnce)
		all.Go(func() {
			for end := time.Now().Add(time.Second); time.Now().Before(end); {
				digest := random(c.hash.Size())
				rs, _ := private.SignRaw(digest)
				public.VerifyRaw(digest, rs)
				once.VerifyRaw(digest, rs)
				_, _ = private.ECDH(peer)
				_, _ = private.ECDHWith(kept)
				_, _ = c.generateKey()
			}
		})
	}
	all.Wait()
}
