//go:build !conditions && !goexperiment.runtimesecret

package fastp

import (
	"bytes"
	"crypto/elliptic"
	"crypto/rand"
	"encoding/binary"
	"fmt"
	"math/bits"
	"os"
	"os/exec"
	"path"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"syscall"
	"testing"
	"unsafe"
)

// TestSteps runs calls with secrets one instruction at a time, under ptrace, and checks one coding rule: a place that is
// given an address or a condition does not hold a secret at that moment (secrets.go). A secret is, in this package, any
// word that varies, and elsewhere a word of a key, a nonce, a digit or the state of HMAC. Small words, such as
// addresses and counts, are passed over. Values are followed over window instructions. It also checks that the callers
// of the units read digits as whole words.
func TestSteps(t *testing.T) {
	if standard || race || testing.Short() {
		t.Skip("other code, or too slow")
	}
	for _, c := range subjects() {
		for name := range c.stepped() {
			if strings.HasSuffix(c.name, "/go") && Implementation() != "go" {
				continue // the tag purego steps through these
			}
			t.Run(c.name+"/"+name, func(t *testing.T) {
				t.Parallel()
				for place, n := range steps(t, c.name+"/"+name) {
					t.Error(place, " ", n)
				}
			})
		}
	}
}

// stepped gives calls, and after them the numbers that have to stay secret.
func (c subject) stepped() map[string]func(k *PrivateKey) (call func(), secrets func() []words) {
	g, _ := c.ecdh.NewPublicKey(elliptic.Marshal(c.Curve, c.Params().Gx, c.Params().Gy))
	multiple := func(k words, p *comb) (all []words) { // the scalar in its forms, and entries, which show digits
		half := c.n.mul(&k, &c.half)
		all = []words{k, half, c.n.inverse(&half, false), {}}
		all[3].add(&half, &p.started)
		for _, t := range p.tables {
			for i := 0; i < len(t); i += 8 {
				all = append(all, words(append(t[i:i+8:i+8], 0)))
			}
		}
		return all
	}
	return map[string]func(k *PrivateKey) (func(), func() []words){
		"sign": func(k *PrivateKey) (func(), func() []words) {
			var rs []byte
			return func() { rs, _ = k.SignRaw(make([]byte, 48)) }, func() []words { // of 0
				var r, s words
				rd, inv := c.n.mul(r.setBytes(rs[:c.size]), new(words).setLimbs(&k.d)), c.n.inverse(s.setBytes(rs[c.size:]), true)
				nonce := c.n.mul(&rd, &inv)
				nonce.add(&nonce, &nonce)
				return append(multiple(c.n.reduce(&nonce), c.secret.base()), rd)
			}
		},
		"ecdh": func(k *PrivateKey) (func(), func() []words) {
			var shared []byte
			peer := c.newPeer(g, c.secret)
			return func() { shared, _ = k.ECDHWith(peer) }, func() []words {
				return append(multiple(*new(words).setLimbs(&k.x), peer.comb), *new(words).setBytes(shared))
			}
		},
		"once": func(k *PrivateKey) (func(), func() []words) {
			var shared []byte
			return func() { // at one scale, so that the work on the peer's point does not vary
					was := rand.Reader
					rand.Reader = bytes.NewReader(g.Bytes())
					shared, _ = k.ECDH(g)
					rand.Reader = was
				}, func() []words {
					return append(multiple(*new(words).setLimbs(&k.x), &comb{shape: c.secretOnce}), *new(words).setBytes(shared))
				}
		},
		"parse": func(k *PrivateKey) (func(), func() []words) {
			d := k.Bytes()
			return func() { _, _ = c.parsePrivateKey(d) }, func() []words { return nil }
		},
		"copy": func(k *PrivateKey) (func(), func() []words) {
			return func() { k.Equal(k); clear(k.Bytes()) }, func() []words { return nil }
		},
		"generate": func(k *PrivateKey) (func(), func() []words) {
			return func() { other, _ := c.generateKey(); k.x, k.d = other.x, other.d }, func() []words { return nil }
		},
	}
}

func init() { runtime.LockOSThread() } // so that TestMain runs on the thread that is traced

// A child writes where its workspace keeps digits and nonces and where its code lies, and after each call the secrets.
func TestMain(m *testing.M) {
	for _, c := range subjects() {
		if name, ok := strings.CutPrefix(os.Getenv("FASTP_STEPS"), c.name+"/"); ok {
			runtime.MemProfileRate = 0
			s := c.secret
			if name == "once" {
				s = c.secretOnce
			}
			f := s.work.Get().(*work)
			s.work.Put(f)
			_ = binary.Write(os.Stdout, binary.LittleEndian, []uint64{uint64(uintptr(unsafe.Pointer(&f.digits))), uint64(reflect.ValueOf(steps).Pointer())})
			for range 2 {
				k, _ := c.generateKey()
				call, secrets := c.stepped()[name](k)
				call()
				runtime.Breakpoint()
				call()
				runtime.Breakpoint()
				_ = binary.Write(os.Stdout, binary.LittleEndian, append(secrets(), *new(words).setLimbs(&k.d), *new(words).setLimbs(&k.x)))
				_ = binary.Write(os.Stdout, binary.LittleEndian, []limbs{k.x, k.d})
				_, _ = os.Stdout.Write(slices.Concat(make([]byte, 8), k.Bytes(), make([]byte, 8)))
			}
			return
		}
	}
	runtime.UnlockOSThread()
	os.Exit(m.Run())
}

// access returns the address, the size of each register, the registers of data, and those that make the address.
func access(w uint32, x *[32]uint64) (at uint64, size int, data, address []uint32, load, ok bool) {
	t, n, m, vector := w&31, w>>5&31, w>>16&31, w>>26&1 == 1
	scale := w >> 30
	if vector && w>>23&1 == 1 {
		scale = 4
	}
	at, data, address, load = x[n], []uint32{t}, []uint32{n}, w>>22&1 == 1 || !vector && w>>23&1 == 1
	switch {
	case w&0x3b000000 == 0x39000000: // scaled offset
		at += uint64(w>>10&4095) << scale
	case w&0x3b200000 == 0x38000000: // nine bits with a sign
		if w>>10&3 != 1 {
			at += uint64(int64(int32(w<<11) >> 23))
		}
	case w&0x3b200c00 == 0x38200800: // a register
		address = append(address, m)
		at += x[m] << (scale * (w >> 12 & 1))
	case w&0x3a000000 == 0x28000000: // a pair
		if scale = 2 + w>>30; !vector {
			scale = 2 + w>>31
		}
		if data, load = append(data, w>>10&31), w>>22&1 == 1; w>>23&3 != 1 {
			at += uint64(int64(int32(w<<10)>>25)) << scale
		}
	case w&0x3f000000 == 0x08000000, w&0x3b200c00 == 0x38200000, w&0xbe000000 == 0x0c000000: // ordered, atomic, lanes: stores among them are not followed
		load = true
	default:
		return 0, 0, nil, nil, false, false
	}
	if vector && load {
		data = nil
	}
	return at, 1 << scale, data, address, load, true
}

func steps(t *testing.T, name string) map[string]int {
	const window, flags = 256, 32 // instructions; the index of the flags
	runtime.LockOSThread()
	out, _ := os.CreateTemp(t.TempDir(), "")
	child := exec.Command(os.Args[0])
	child.Env = append(os.Environ(), "FASTP_STEPS="+name, "GODEBUG=asyncpreemptoff=1", "GOGC=off")
	child.Stdout, child.SysProcAttr = out, &syscall.SysProcAttr{Ptrace: true}
	if err := child.Start(); err != nil {
		lacks(t, "ptrace", err)
	}
	defer func() { _ = child.Process.Kill() }()
	pid := child.Process.Pid
	var status syscall.WaitStatus
	wait := func() {
		if _, err := syscall.Wait4(pid, &status, 0, nil); err != nil {
			t.Fatal(err)
		}
	}
	wait()
	memory, _ := os.Open(fmt.Sprint("/proc/", pid, "/mem"))
	word := func(at uint64) uint64 {
		var b [8]byte
		_, _ = memory.ReadAt(b[:], int64(at))
		return binary.LittleEndian.Uint64(b[:])
	}
	var place [16]byte
	where := func(pc uint64) string {
		pc += uint64(reflect.ValueOf(steps).Pointer()) - binary.LittleEndian.Uint64(place[8:]) // they differ under PIE
		f := runtime.FuncForPC(uintptr(pc))
		if f == nil {
			return "vdso"
		}
		file, line := f.FileLine(uintptr(pc))
		return fmt.Sprint(path.Base(f.Name()), " ", path.Base(file), ":", line)
	}
	type store struct {
		step    int
		pc, old uint64
		by      uint64 // the instruction that stored old, or 0 if that was before the call
		before  *store // the one before at the same place
	}
	type site struct{ store, load, by uint64 }
	var seen [2]map[site][]uint64 // what the places held
	again := map[uint64]bool{}    // all that the second run finds where it stores
	found, code, total := map[string]int{}, map[uint64]uint32{}, 0
	var last []byte
	held := [3]map[uint64]bool{{}, {}, {}} // by the workspace in either run, and named by the child
	note := func(set int, b []byte) {
		for i := range len(b) - 7 {
			if w := binary.LittleEndian.Uint64(b[i:]); bytes.Count(b[i:i+8], []byte{0}) < 4 || w<<16 == 0 && bits.OnesCount64(w) > 2 { // few bits: chance
				held[set][w], held[set][bits.ReverseBytes64(w)] = true, true
			}
		}
	}
	for run := range seen {
		seen[run] = map[site][]uint64{}
		for _ = syscall.PtraceCont(pid, 0); ; _ = syscall.PtraceCont(pid, int(status.StopSignal())) {
			if wait(); status.StopSignal() == syscall.SIGTRAP {
				break
			}
		}
		var regs syscall.PtraceRegs
		var x [32]uint64
		var from [33]struct { // of a register or the flags: the load that it follows, and the last store to that place
			pc, step int
			*store
		}
		stores, writers, g := map[uint64]*store{}, map[uint64]uint64{}, uint64(0)
		_, _ = out.ReadAt(place[:], 0)
		for step := window; ; step++ {
			_ = syscall.PtraceGetRegs(pid, &regs)
			w, known := code[regs.Pc]
			if !known && where(regs.Pc) == "vdso" && strings.HasPrefix(where(regs.Regs[30]), "runtime.nanotime1") {
				// clock_gettime starts again if the kernel's clock ticks meanwhile, and would never end in slow steps.
				var now syscall.Timespec
				_, _, _ = syscall.RawSyscall(syscall.SYS_CLOCK_GETTIME, uintptr(regs.Regs[0]), uintptr(unsafe.Pointer(&now)), 0)
				_, _ = syscall.PtracePokeData(pid, uintptr(regs.Regs[1]), (*[16]byte)(unsafe.Pointer(&now))[:])
				regs.Regs[0], regs.Pc = 0, regs.Regs[30]
				_ = syscall.PtraceSetRegs(pid, &regs)
				continue
			}
			if !known {
				w = uint32(word(regs.Pc))
				code[regs.Pc] = w
			}
			if w&0xffe0001f == 0xd4200000 { // BRK
				regs.Pc += 4
				if _ = syscall.PtraceSetRegs(pid, &regs); step > window {
					break
				}
				continue
			}
			if total++; total%64 == 0 {
				now := make([]byte, unsafe.Sizeof(work{})-unsafe.Offsetof(work{}.digits))
				if _, _ = memory.ReadAt(now, int64(binary.LittleEndian.Uint64(place[:]))); !bytes.Equal(now, last) {
					last = now
					note(run, now)
					note(run, append(make([]byte, 8), now[unsafe.Offsetof(work{}.generator)-unsafe.Offsetof(work{}.digits)+unsafe.Offsetof(generator{}.data):][:8]...)) // the nonce's top under zeros
				}
			}
			if g == 0 {
				g = regs.Regs[28]
			} else if g != regs.Regs[28] { // the slow steps bring requests to stop, which the system's stack takes up
				clear(stores)
				clear(from[:])
			}
			copy(x[:], regs.Regs[:])
			x[31] = regs.Sp
			d, n, m, a := w&31, w>>5&31, w>>16&31, w>>10&31
			at, size, data, address, load, ok := access(w, &x)
			if w&0xff9ffc1f == 0xd61f0000 { // BR, BLR, RET
				address = []uint32{n}
			}
			if w>>26&31 == 13 { // CBZ, TBZ
				address = []uint32{d}
			} else if w>>24 == 0x54 { // B.cond
				address = []uint32{flags}
			}
			for _, r := range address {
				if f := &from[r]; r != 31 && step-f.step < window {
					for s := f.store; s != nil && step-s.step < window; s = s.before {
						if at := (site{s.pc, uint64(f.pc), s.by}); s.old>>48 != 0 {
							seen[run][at] = append(seen[run][at], s.old)
						}
					}
					f.step = 0
				}
			}
			if ok && load && data != nil && size < 8 && at-binary.LittleEndian.Uint64(place[:]) < uint64(unsafe.Sizeof(work{}.digits)) && !strings.Contains(name, "/go/") {
				found["digits are not read as a word in "+where(regs.Pc)]++
			}
			switch {
			case ok && load:
				for i, r := range data {
					if from[r].step, from[r].store = 0, stores[(at+uint64(i*size))&^7]; from[r].store != nil {
						from[r].pc, from[r].step = int(regs.Pc), from[r].store.step
					}
				}
			case ok:
				for i := uint64(0); i < uint64(len(data)*size); i += 8 {
					s := &store{step, regs.Pc, word((at + i) &^ 7), writers[(at+i)&^7], stores[(at+i)&^7]}
					if s.before != nil && step-s.before.step > window {
						s.before = nil
					}
					again[s.old] = again[s.old] || run == 1
					stores[(at+i)&^7], writers[(at+i)&^7] = s, regs.Pc
				}
			case w>>26&7 == 4 && (w>>24&31 == 16 || w>>23&7 == 5): // an address or a constant
				from[d].step = 0
			case w>>26&7 == 4:
				from[d] = from[n]
			case w>>25&7 == 5:
				latest := from[n]
				if from[m].step > latest.step {
					latest = from[m]
				}
				if w>>24&31 == 27 && from[a].step > latest.step {
					latest = from[a]
				}
				from[d] = latest
			}
			if !ok && d == 31 && w>>29&1 == 1 && (w>>26&7 == 4 || w>>25&7 == 5) { // a comparison
				from[flags] = from[31]
			}
			from[31].step = 0
			_ = syscall.PtraceSingleStep(pid)
			wait()
		}
	}
	_ = syscall.PtraceCont(pid, 0)
	wait()
	named, _ := os.ReadFile(out.Name())
	note(2, named)
	for s, olds := range seen[0] {
		place := "stored in " + where(s.store) + ", loaded in " + where(s.load)
		ours := strings.Count(place, "in fastp.") == 2 && (s.by == 0 || strings.HasPrefix(where(s.by), "fastp.")) && !strings.Contains(place, "affine") && // which meets a peer's scale
			!strings.Contains(place, "generator") // in these two only the words named count
		for _, old := range olds {
			if !again[old] && (ours || held[2][old] || held[0][old] && !held[1][old]) {
				found[place+", over a word from "+where(s.by)]++
			}
		}
	}
	return found
}
