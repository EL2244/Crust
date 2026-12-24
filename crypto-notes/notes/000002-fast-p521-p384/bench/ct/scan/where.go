// scan.sh lays this file over the runtime, for the child of scan_test.go.

package runtime

import "unsafe"

// ScanWhere names the kind of memory that holds p.
func ScanWhere(p uintptr) string {
	for mp := allm; mp != nil; mp = mp.alllink {
		if g := mp.gsignal; g != nil && g.stack.lo <= p && p < g.stack.hi {
			return "signal-stack"
		}
		if g := mp.g0; g != nil && g.stack.lo <= p && p < g.stack.hi {
			return "g0-stack"
		}
	}
	for _, pp := range allp {
		if a := uintptr(unsafe.Pointer(&pp.xRegs)); a <= p && p < a+unsafe.Sizeof(pp.xRegs) {
			return "preempt-regs"
		}
	}
	s := spanOf(p)
	if s == nil {
		return "offheap"
	}
	switch s.state.get() {
	case mSpanManual:
		r := "freed-stack"
		forEachGRace(func(g *g) {
			if g.stack.lo <= p && p < g.stack.hi {
				r = "stack"
				if readgstatus(g)&^_Gscan == _Gdead {
					r = "stack-of-ended-goroutine"
				}
			}
		})
		return r
	case mSpanInUse:
		var b [20]byte
		return "heap" + string(itoa(b[:], uint64(s.elemsize)))
	}
	return "free-span"
}
