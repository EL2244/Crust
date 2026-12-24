//go:build linux && (amd64 || arm64) && !goexperiment.runtimesecret && !conditions

package fastp

import (
	"encoding/binary"
	"flag"
	"fmt"
	"hash/crc32"
	"math/big"
	"os"
	"os/exec"
	"reflect"
	"regexp"
	"runtime"
	"strings"
	"syscall"
	"testing"
	"unsafe"
)

// A step is what one instruction shows: its place, the stack pointer, and the registers that make an address, decide a
// branch or enter a division.
type step [5]uint64

var allSteps = flag.Bool("allsteps", false, "TestTraces steps through every call, which takes far longer")

// traced gives calls on secrets. Each is made in copies of one process, after set has put secret number i in place.
// The point of a peer that is seen once counts as a secret. Of keys and nonces, secret has first words that do not occur
// by chance.
func (c subject) traced() (set func(i int), calls map[string]func(), secret map[uint64]bool) {
	n := c.Params().N
	scalars := []*big.Int{new(big.Int).SetBytes(random(c.size - 1)), new(big.Int).SetBytes(random(c.size - 1)),
		big.NewInt(1), new(big.Int).Sub(n, big.NewInt(1)), new(big.Int).Lsh(big.NewInt(1), uint(c.bits-1))}
	var keys []*PrivateKey
	var nonces []words
	var values, points [][]byte // of the hash function that give d as nonce; [d]G
	for _, d := range scalars {
		k, _ := c.parsePrivateKey(d.FillBytes(make([]byte, c.size)))
		keys, nonces = append(keys, k), append(nonces, wordsOf(d))
		points = append(points, c.sec1(c.ScalarBaseMult(d.Bytes())))
		values = append(values, new(big.Int).Lsh(d, uint(16*c.hash.Size()-c.bits)).FillBytes(make([]byte, 2*c.hash.Size())))
	}
	std, k, _ := c.keys()
	dh, _ := std.PublicKey.ECDH()
	kept, once, digest := c.newPeer(dh, c.secret), c.newPeer(dh, c.secretOnce), random(c.hash.Size())
	e, room, scalar, g := c.digest(digest), make([]byte, 2*c.size), make([]byte, c.size), c.secret.base()
	var nonce words
	pad, bare := c.secret.work.New().(*work), newField384(1)
	h, own, forcedKey := &forced{savedHash: newHash(c.hash), t: make([]byte, 2*c.hash.Size())}, *c.curve, PrivateKey{}
	own.secret, forcedKey.c = &shape{base: c.secret.base}, &own
	own.secret.work.New = func() any { w := c.secret.work.New().(*work); w.h = h; return w }
	set = func(i int) {
		copy(h.t, values[i])
		copy(once.q, points[(i+2)%len(keys)])
		k.x, k.d, nonce = keys[i].x, keys[i].d, nonces[(i+1)%len(keys)]
		forcedKey.x, forcedKey.d = k.x, k.d
		nonces[i].fillBytes(scalar)
	}
	secret = map[uint64]bool{}
	for i := range 2 {
		set(i)
		for _, w := range []uint64{uint64(k.x[0]), uint64(k.d[0]), nonces[i][0], binary.LittleEndian.Uint64(scalar)} {
			secret[w] = true
		}
	}
	set(0)
	calls = map[string]func(){
		"SignRaw": func() { _, _ = k.SignRaw(digest) },
		"signWith": func() { // nonces of special forms
			c.secret.secretly(func(*work) {}, func(f *work) { _, _ = k.signWith(f, g, &nonce, &e, room) })
		},
		"forced":          func() { h.calls = 0; _, _ = forcedKey.SignRaw(digest) }, // and from the hash function
		"ECDH":            func() { _, _ = k.ECDHWith(once) },
		"ECDHWith":        func() { _, _ = k.ECDHWith(kept) },
		"PublicKey":       func() { k.makePoint() },
		"GenerateKey":     func() { _, _ = c.generateKey() }, // each copy draws another key
		"ParsePrivateKey": func() { _, _ = c.parsePrivateKey(scalar) },
		"Bytes":           func() { _ = k.Bytes() },
		"Equal":           func() { _ = k.Equal(keys[0]) },
		"deterministic":   func() { _, _ = k.sign(digest, 0) },
		"drain":           func() { pad.drain(); bare.scan(one, one, nil, nil) },
		"drainSlowly":     func() { pad.slowly = true; pad.drain() },
		// These have to be found.
		"control, branch":  func() { c.n.inverse(&nonce, true) },
		"control, address": func() { room[0] = c.first[0][nonce[0]&63] },
		"control, shift":   func() { room[0] = byte(e[0] >> (nonce[0] & 63)) },
		"control, divisor": func() { room[0] = byte(e[0] / (nonce[0] | 1)) },
		"control, float":   func() { room[0] = byte(float64(int32(nonce[0])) / 3) },
		"control, nil":     func() { room[0] = byte(aimedAt(&nonce)[8]) },
		"control, ask":     func() { pin(); _, _ = bare.(chains); procUnpin() },
		"control, aim":     func() { aimed(&nonce) },
	}
	for name, control := range controls {
		calls[name] = func() { control(nonce[0]) }
	}
	return set, calls, secret
}

var aimed = func(*words) {}

//go:noinline
func aimedAt(w *words) []uint64 { return w[:] }

// TestTraces runs the compiled calls one instruction at a time under ptrace. The steps have to be the same for all
// secrets. None is in floating point. No call or jump by address has the place of a key or nonce as its first argument,
// nor does a check for nil load from one before the pin or in setLimbs. From the pin on the runtime is not asked for an interface. Each
// call takes a quiet process of its own.
func TestTraces(t *testing.T) {
	if standard || race || testing.Short() || testing.CoverMode() != "" {
		t.Skip("other code, or too slow")
	}
	job := os.Getenv("FASTP_TRACE")
	for _, c := range subjects() {
		set, calls, secret := c.traced()
		for name, call := range calls {
			switch job {
			case c.name + "/" + name:
				if name == "Bytes" { // which returns the place of a key
					secret = nil
				}
				steps, stores := trace(t, 5, set, call, secret, name == "PublicKey"), 0
				for _, s := range steps {
					if code := codeAt(s[0]); isFloating(code) {
						t.Error("floating point, against a rule, at ", line(s[0]))
					} else if strings.HasSuffix(runtime.FuncForPC(uintptr(s[0])).Name(), "fastp."+name) && (code[1] == 0x89 || code[1] == 0xc7) && code[2] < 0xc0 {
						stores++ // MOVQ to memory
					}
				}
				if rules(t, steps); drains() && stores != map[string]int{"drain": 2 * 81, "drainSlowly": 3 * 65}[name] {
					t.Error(stores, " stores")
				}
			case "":
				t.Run(c.name+"/"+name, func(t *testing.T) {
					t.Parallel()
					self, _ := os.Executable()
					child := exec.Command(self, "-test.run=^TestTraces$", "-test.v", fmt.Sprint("-allsteps=", *allSteps))
					child.Env = append(os.Environ(), "FASTP_TRACE="+c.name+"/"+name, "GOGC=off", "GOMAXPROCS=1")
					out, err := child.CombinedOutput()
					if child.ProcessState == nil || strings.Contains(string(out), "ptrace is not allowed") {
						lacks(t, "ptrace", fmt.Sprintf("%v %s", err, out))
					}
					control := strings.HasPrefix(name, "control")
					if t.Logf("%s", out); control && (strings.Contains(string(out), "follows a secret") || strings.Contains(string(out), "against a rule")) {
						return
					} else if err != nil || control || !strings.Contains(string(out), " steps") {
						t.Error("the trace fails: ", err)
					}
				})
			}
		}
	}
}

var asks = regexp.MustCompile(`^runtime\.(typeAssert|interfaceSwitch|assertE2I2?|getitab)$`)

func codeAt(pc uint64) *[15]byte { return *(**[15]byte)(unsafe.Pointer(&pc)) }

// trace compares the steps of call for some secrets, up to its end, or the end of the first pin, where results are public.
func trace(t *testing.T, runs int, set func(int), call func(), secret map[uint64]bool, pinOnly bool) (want []step) {
	runtime.LockOSThread() // the tracer is a thread
	call()                 // makes tables, workspaces and stack
	var cpus [16]uint64    // one processor for all is faster
	_, _, _ = syscall.RawSyscall(getCPU, uintptr(unsafe.Pointer(&cpus[15])), 0, 0)
	cpus[cpus[15]/64%15], cpus[15] = 1<<(cpus[15]%64), 0
	_, _, _ = syscall.RawSyscall(syscall.SYS_SCHED_SETAFFINITY, 0, 128, uintptr(unsafe.Pointer(&cpus)))
	procPin() // the copies have no other thread to switch to
	fork := func(flags uintptr) uintptr {
		pid, _, _ := syscall.RawSyscall6(syscall.SYS_CLONE, uintptr(syscall.SIGCHLD)|flags, 0, 0, 0, 0, 0)
		return pid
	}
	if fork(0) == 0 { // the first copy makes the others, so nothing changes between them
		i := 0
		for i < runs-1 && fork(syscall.CLONE_PARENT) != 0 {
			i++
		}
		set(i)
		self, _, _ := syscall.RawSyscall(syscall.SYS_GETPID, 0, 0, 0)
		if _, _, err := syscall.RawSyscall(syscall.SYS_PTRACE, syscall.PTRACE_TRACEME, 0, 0); err == 0 {
			_, _, _ = syscall.RawSyscall(syscall.SYS_KILL, self, uintptr(syscall.SIGSTOP), 0)
			call()
		}
		_, _, _ = syscall.RawSyscall(syscall.SYS_EXIT_GROUP, 0, 0, 0)
	}
	procUnpin()
	var status syscall.WaitStatus
	pids := make([]int, runs)
	for i := range pids {
		if pids[i], _ = syscall.Wait4(-1, &status, 0, nil); !status.Stopped() {
			t.Fatal("ptrace is not allowed here")
		}
		defer func() { _ = syscall.Kill(pids[i], syscall.SIGKILL) }()
	}
	end, found := uint64(reflect.ValueOf(procUnpin).Pointer()), map[uint64]bool{}
	for i, pid := range pids {
		var regs syscall.PtraceRegs
		var seer observer
		proceed := func(how func(int) error) bool {
			if err := how(pid); err != nil {
				t.Fatal(err)
			}
			if _, _ = syscall.Wait4(pid, &status, 0, nil); status.Exited() {
				return false
			} else if status.StopSignal() != syscall.SIGTRAP || syscall.PtraceGetRegs(pid, &regs) != nil {
				t.Fatal("stopped by ", status.StopSignal())
			}
			return true
		}
		begins := func(at uintptr) bool { // with a key or nonce
			var first [8]byte
			_, _ = syscall.PtracePeekData(pid, at, first[:])
			return at != 0 && secret[binary.LittleEndian.Uint64(first[:])]
		}
		n, skip, pinned, calls := 0, false, false, map[uint64]int{}
		for ; proceed(syscall.PtraceSingleStep) && !(pinOnly && regs.PC() == end); n++ {
			f, compared := runtime.FuncForPC(uintptr(regs.PC())), uint64(0)
			entered := ""
			if f != nil && f.Entry() == uintptr(regs.PC()) {
				entered = f.Name()
			}
			if a, b, n := arguments(&regs); entered == "runtime.memequal" { // it stops early
				data := make([]byte, 2*n)
				_, _ = syscall.PtracePeekData(pid, a, data[:n])
				_, _ = syscall.PtracePeekData(pid, b, data[n:])
				compared = uint64(crc32.ChecksumIEEE(data))
			}
			// The allocator is left out, and code outside the program.
			if skip || f == nil || strings.HasPrefix(entered, "runtime.malloc") {
				back, old := returns(pid, &regs), make([]byte, len(trap))
				_, _ = syscall.PtracePeekText(pid, back, old)
				_, _ = syscall.PtracePokeText(pid, back, []byte(trap))
				if !proceed(func(pid int) error { return syscall.PtraceCont(pid, 0) }) {
					break // the call was the exit
				}
				_, _ = syscall.PtracePokeText(pid, back, old)
				regs.SetPC(uint64(back))
				_ = syscall.PtraceSetRegs(pid, &regs)
			}
			code := codeAt(regs.PC()) // a copy has our code
			if a, _, _ := arguments(&regs); isAimed(code) && begins(a) {
				t.Error("a jump by address with a secret, against a rule, at ", line(regs.PC()))
			}
			if pinned = pinned || strings.HasSuffix(entered, "fastp.pin"); !pinned && begins(forNil(&regs, code)) {
				t.Error("a check for nil loads from a secret, against a rule, at ", line(regs.PC()))
			}
			if at := forNil(&regs, code); at != 0 && strings.HasSuffix(f.Name(), ".setLimbs") {
				var word [8]byte
				_, _ = syscall.PtracePeekData(pid, at, word[:])
				compared = binary.LittleEndian.Uint64(word[:])
			}
			if pinned && asks.MatchString(entered) {
				t.Error("a question for an interface, against a rule, from ", line(uint64(returns(pid, &regs))))
			}
			got := seer.see(pid, &regs, code)
			got[4] ^= compared
			if skip = false; isCall(code) && !*allSteps { // steps through turns 1, 2, 4, 8 … of each call in the text
				calls[got[0]]++
				skip = calls[got[0]]&(calls[got[0]]-1) != 0
			}
			if i == 0 {
				want = append(want, got)
			} else if n == len(want) || got[0] != want[n][0] {
				t.Fatal("the way follows a secret after ", line(want[n-1][0]))
			} else if got != want[n] && !found[got[0]] {
				found[got[0]] = true
				t.Errorf("an operand follows a secret at %s: %x, %x", line(got[0]), got[1:], want[n][1:])
			}
		}
		if n != len(want) {
			t.Fatal("the length follows a secret")
		}
	}
	t.Log(len(want), " steps")
	return want
}

func line(pc uint64) string {
	frame, _ := runtime.CallersFrames([]uintptr{uintptr(pc) + 1}).Next()
	return fmt.Sprintf("%s:%d (%s, %#x)", frame.File, frame.Line, frame.Function, pc)
}
