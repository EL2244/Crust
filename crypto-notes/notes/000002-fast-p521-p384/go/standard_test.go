package fastp

import (
	"bytes"
	"crypto"
	"runtime"
	"slices"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

func lockedToThread() bool {
	var b [64]byte
	return bytes.Contains(b[:runtime.Stack(b[:], false)], []byte("locked to thread"))
}

// The function of AroundSecrets encloses the work of the standard library too, which allocates, on one thread, which
// is released.
func TestAroundStandard(t *testing.T) {
	defer func(was bool) { standard = was; AroundSecrets(nil) }(standard)
	for _, s := range subjects() {
		for _, standard = range []bool{standard, true} {
			key, private, _ := s.keys()
			dh, _ := key.PublicKey.ECDH()
			d, digest := private.Bytes(), make([]byte, 32)
			calls := []func(){func() { _, _ = private.Sign(nil, digest, crypto.SHA256) }}
			if standard {
				calls = append(calls, func() { _, _ = private.SignRaw(digest) }, func() { _, _ = private.ECDH(dh) },
					func() { _, _ = s.parsePrivateKey(d) }, func() { _, _ = s.generateKey() })
			}
			for i, call := range calls {
				seen, at, all := make([]bool, 0, 4), [4]runtime.MemStats{}, [2]runtime.MemStats{}
				AroundSecrets(func(begin bool) {
					if lockedToThread() {
						runtime.ReadMemStats(&at[len(seen)])
						seen = append(seen, begin)
					}
				})
				runtime.ReadMemStats(&all[0])
				call()
				runtime.ReadMemStats(&all[1])
				// GenerateKey draws, and then parses. Most allocations lie within.
				want := []bool{true, false, true, false}[:2+i/4*2]
				within := at[1].Mallocs - at[0].Mallocs + at[3].Mallocs - at[2].Mallocs
				if without := all[1].Mallocs - all[0].Mallocs - within; !slices.Equal(seen, want) || within < 6 || without > []uint64{10, 10, 16, 10, 30}[i] || lockedToThread() {
					t.Errorf("%s, standard %v, call %d: %v, allocations %d and %d", s.name, standard, i, seen, within, without)
				}
				AroundSecrets(nil)
				if call(); lockedToThread() {
					t.Error("locked without a function")
				}
			}
		}
	}
}

// Goroutines that wait between hold and letGo take no more threads than there are seats, and give the seats back.
func TestSeats(t *testing.T) {
	defer func(was chan struct{}) { seats = was; AroundSecrets(nil) }(seats)
	seats = make(chan struct{}, 3)
	AroundSecrets(func(bool) {})
	var now, most atomic.Int32
	var all sync.WaitGroup
	for range 50 {
		all.Go(func() {
			defer letGo(hold())
			most.Store(max(most.Load(), now.Add(1)))
			time.Sleep(time.Millisecond)
			now.Add(-1)
		})
	}
	if all.Wait(); most.Load() > 3 || len(seats) != 0 {
		t.Error(most.Load(), " at a time, and left: ", len(seats))
	}
}
