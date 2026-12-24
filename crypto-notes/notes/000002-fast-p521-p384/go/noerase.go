//go:build !(goexperiment.runtimesecret && linux && (amd64 || arm64))

package fastp

// wiped is the depth of stack that erasing clears. Calls stay at least 1 KiB within it (TestWiped).
const wiped = 12288

// erasing runs f and then zeroes the stack below. A stack that grows or shrinks leaves its old copy behind. So erasing
// makes room first, and its pad keeps a quarter of 32 KiB in use, which the collector does not shrink (TestStackStays).
//
//go:noinline
func erasing(f func()) {
	if f == nil { // never: the pad widens the frame, and takes no time
		var pad [8192]byte
		retain(&pad[0])
	}
	wipeStack(false)
	f()
	clearRegisters()
	wipeStack(true)
}

//go:noinline
func wipeStack(wipe bool) {
	if wipe {
		var b [wiped]byte
		retain(&b[0])
	}
}
