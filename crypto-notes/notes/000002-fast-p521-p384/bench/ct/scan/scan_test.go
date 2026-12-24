// scan.sh copies this file into a copy of ../../../go.  TestResidue starts a child that makes many calls with one key, clears what the caller
// owns and waits; the parent works out the words of key, nonces and shared secrets in the forms that the package computes with,
// and looks for them in all writable memory of the child and in the registers of its threads.

package fastp

import (
	"bufio"
	"bytes"
	"crypto"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/subtle"
	"encoding"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io"
	"math/big"
	"math/bits"
	"os"
	"os/exec"
	"reflect"
	"runtime"
	"runtime/pprof"
	"slices"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"
	"unsafe"
)

//go:noinline
func descend(n int) byte {
	var b [1024]byte
	b[n%1024] = byte(n)
	if n > 0 {
		b[0] += descend(n - 1)
	}
	return b[0]
}

var sink []byte

// takeField makes both curves anew on the field that SCAN_FIELD names, since a TestMain may have made them already.
// words is for P-384, beside neon for P-521.
var takeField = sync.OnceFunc(func() {
	for _, cs := range []*[]config{&configs384, &configs521} {
		name := os.Getenv("SCAN_FIELD")
		if name == "words" && cs == &configs521 {
			name = "neon"
		}
		if i := slices.IndexFunc(*cs, func(c config) bool { return c.name == name }); i >= 0 {
			*cs = (*cs)[:i+1]
		} else if name != "" {
			panic("no field " + name)
		}
	}
	c384, c521 := newCurve(elliptic.P384(), ecdh.P384(), crypto.SHA384, configs384), newCurve(elliptic.P521(), ecdh.P521(), crypto.SHA512, configs521)
	p384, p521 = func() *curve { return c384 }, func() *curve { return c521 }
})

func curveNamed(s string) *curve {
	takeField()
	if s == "384" {
		return p384()
	}
	return p521()
}

// masked carries a secret out byte by byte, in a form that the scan does not look for.
//
//go:noinline
func masked(b []byte) []byte {
	o := make([]byte, len(b))
	for i := range b {
		o[i] = b[i] ^ byte(0x5a+i)
	}
	return o
}

func wipeKey(k *PrivateKey) { k.x, k.d = limbs{}, limbs{} }

// taken returns the scalar under the mask, and clears the key.
func taken(k *PrivateKey) []byte {
	d := k.Bytes()
	defer clear(d)
	wipeKey(k)
	return masked(d)
}

// memory returns the words of a field's workspace.
func memory(f field) []uint64 {
	v := reflect.ValueOf(f)
	if v.Kind() == reflect.Pointer && v.Elem().Field(0).Kind() != reflect.Slice {
		return unsafe.Slice((*uint64)(v.UnsafePointer()), v.Elem().Field(0).Type().Size()/8)
	}
	if v.Kind() == reflect.Pointer {
		v = v.Elem().Field(0)
	}
	return unsafe.Slice((*uint64)(v.UnsafePointer()), uintptr(v.Len())*v.Type().Elem().Size()/8)
}

func digestOf(c *curve, i int) []byte {
	h := c.hash.New()
	fmt.Fprint(h, i)
	return h.Sum(nil)
}

// The child runs one operation many times, clears what the caller owns (keys, results), reports and waits.
func TestResidueChild(t *testing.T) {
	scen, op := os.Getenv("SCAN_SCEN"), os.Getenv("SCAN_OP")
	if scen == "" {
		t.Skip()
	}
	c := curveNamed(os.Getenv("SCAN_CURVE"))
	in := make([]byte, c.size)
	io.ReadFull(os.Stdin, in)
	private, _ := ParsePrivateKey(c.Curve, in)
	clear(in)
	var peers []*ecdh.PublicKey
	var kept []*Peer
	for i := range 64 {
		k, _ := c.ecdh.GenerateKey(rand.Reader)
		peers = append(peers, k.PublicKey())
		if op == "with" && i < 16 {
			p, _ := NewPeer(k.PublicKey())
			kept = append(kept, p)
		}
	}
	do := func(i int) (a, b []byte) {
		switch op {
		case "sign":
			a, _ = private.SignRaw(digestOf(c, i))
		case "signnil":
			der, _ := private.Sign(nil, digestOf(c, i), c.hash)
			a = raw(c.size, der)
		case "keygen":
			k, _ := GenerateKey(c.Curve)
			k.PublicKey()
			a = taken(k)
		case "ephemeral":
			k, _ := GenerateKey(c.Curve)
			k.PublicKey()
			x, _ := k.ECDH(peers[i%64])
			a, b = taken(k), masked(x)
			clear(x)
		case "ecdh":
			x, _ := private.ECDH(peers[i%64])
			b = masked(x)
			clear(x)
		case "with":
			x, _ := private.ECDHWith(kept[i%16])
			b = masked(x)
			clear(x)
		}
		return
	}
	n := 20000
	if strings.Contains(scen, "parked") {
		n = 100
	}
	outs := make([][2][]byte, n)
	var wg sync.WaitGroup
	if strings.Contains(scen, "parked") { // 100 goroutines run once and wait
		for i := range n {
			wg.Add(1)
			go func() { outs[i][0], outs[i][1] = do(i); wg.Done(); select {} }()
		}
	} else { // a goroutine a call, with garbage and, but for quiet, the profiler
		if !strings.HasPrefix(scen, "quiet") && !strings.HasPrefix(scen, "urg") {
			pprof.StartCPUProfile(io.Discard)
		}
		sem := make(chan bool, 16)
		for i := range n {
			sem <- true
			wg.Go(func() {
				if strings.HasSuffix(scen, "big") {
					descend(50)
				}
				descend(3)
				outs[i][0], outs[i][1] = do(i)
				for range 8 {
					sink = make([]byte, 4096)
				}
				<-sem
			})
		}
		wg.Wait()
		pprof.StopCPUProfile()
	}
	wg.Wait()
	wipeKey(private)
	w := bufio.NewWriter(os.Stdout)
	for _, s := range outs {
		fmt.Fprintf(w, "S %x,%x\n", s[0], s[1])
	}
	fmt.Fprintln(w, "END")
	w.Flush()
	time.AfterFunc(3*time.Minute, func() { os.Exit(1) })
	for sc := bufio.NewScanner(os.Stdin); sc.Scan(); {
		p, _ := strconv.ParseUint(sc.Text(), 16, 64)
		fmt.Println(runtime.ScanWhere(uintptr(p)))
	}
}

// A number is a secret of call sig in one form, with the count of its words that are searched for. A spot is one such word.
type number struct{ sig, form, words int32 }
type spot struct{ number, word int32 }

var forms = []string{"k", "k/2", "R/k", "comb", "limbs", "limbs48", "limbs30", "r*d", "r*d+e", "kBE", "Tbytes", "Twords", "digits", "d", "dR", "dlimbs", "dRlimbs", "dBE", "d/2", "dcomb", "ddigits", "K", "V", "hmac", "x", "xBE", "xlimbs", "n-k", "cut", "sched"}

func TestResidue(t *testing.T) {
	runtime.LockOSThread()
	program, _ := os.ReadFile(os.Args[0])
	for _, cn := range []string{"384", "521"} {
		for _, op := range strings.Fields(os.Getenv("SCAN_OPS")) {
			for _, scen := range strings.Fields(os.Getenv("SCAN_SCENS")) {
				c := curveNamed(cn)
				key, _ := ecdsa.GenerateKey(c.Curve, rand.Reader)
				db, _ := key.Bytes()
				cmd := exec.Command(os.Args[0], "-test.run=TestResidueChild")
				cmd.Env = append(os.Environ(), "SCAN_SCEN="+scen, "SCAN_OP="+op, "SCAN_CURVE="+cn)
				if strings.HasPrefix(scen, "quiet") {
					cmd.Env = append(cmd.Env, "GODEBUG=asyncpreemptoff=1,"+os.Getenv("GODEBUG"))
				}
				in, _ := cmd.StdinPipe()
				out, _ := cmd.StdoutPipe()
				cmd.Start()
				in.Write(db)
				N, d := c.Params().N, new(big.Int).SetBytes(db)
				R := new(big.Int).Lsh(big.NewInt(1), uint(c.bits+63)/64*64)
				var numbers []number
				marks, also := map[uint64]spot{}, map[uint64][]spot{} // also: further numbers with the same word
				put := func(sig int, name string, ws []uint64) {
					n := number{sig: int32(sig), form: int32(slices.Index(forms, name))}
					for i, w := range ws {
						if w > 1<<40 && w^veil > 1<<40 {
							n.words++
							if m := (spot{int32(len(numbers)), int32(i)}); marks[w] == (spot{}) {
								marks[w] = m
							} else {
								also[w] = append(also[w], m)
							}
						}
					}
					numbers = append(numbers, n)
				}
				put(-1, "k", nil) // so that no spot is zero
				le := func(x *big.Int) []uint64 { w := wordsOf(x); return w[:] }
				be := func(x *big.Int) (ws []uint64) {
					b := x.FillBytes(make([]byte, c.size))
					for ; len(b) >= 8; b = b[:len(b)-8] {
						ws = append(ws, binary.LittleEndian.Uint64(b[len(b)-8:]))
					}
					return
				}
				front := func(b []byte, o binary.ByteOrder) (ws []uint64) {
					for ; len(b) >= 8; b = b[8:] {
						ws = append(ws, o.Uint64(b))
					}
					return
				}
				mod := func(x *big.Int) *big.Int { return x.Mod(x, N) }
				inv2 := new(big.Int).ModInverse(big.NewInt(2), N)
				comb := func(sig int, k *big.Int, s *shape, a, b, g string) {
					hw := wordsOf(mod(new(big.Int).Mul(k, inv2)))
					var u words
					u.add(&hw, &s.started)
					put(sig, a, hw[:])
					put(sig, b, u[:])
					var ds [256]uint16
					for i := range s.count {
						s.digits(ds[i*s.columns:(i+1)*s.columns], &u, i, true)
					}
					put(sig, g, (*[64]uint64)(unsafe.Pointer(&ds))[:s.count*s.columns/4])
				}
				veiled := func(x *big.Int) []uint64 {
					var g limbs
					w := wordsOf(x)
					g.setWords(&w)
					return (*[9]uint64)(unsafe.Pointer(&g))[:]
				}
				// The negatives, and limbs of the widths that can be told from chance.
				putMore := func(sig int, k *big.Int) {
					half := mod(new(big.Int).Mul(k, inv2))
					for _, x := range []*big.Int{k, half} {
						neg := new(big.Int).Sub(N, x)
						put(sig, "n-k", le(neg))
						put(sig, "n-k", veiled(neg))
						put(sig, "n-k", be(neg))
					}
					for _, x := range []*big.Int{half, new(big.Int).Sub(N, half), new(big.Int).Lsh(half, 1)} {
						for _, w := range []uint{48, 51, 52, 58} {
							var ws []uint64
							for y := new(big.Int).Set(x); y.BitLen() >= int(w); y.Rsh(y, w) {
								ws = append(ws, uint64(y.Bits()[0])&(1<<w-1))
							}
							put(sig, "cut", ws)
						}
					}
					hw := wordsOf(half)
					for _, s := range []*shape{c.secret, c.secretOnce} {
						var u words
						u.add(&hw, &s.started)
						for i := range u {
							u[i] = ^u[i]
						}
						put(sig, "n-k", u[:c.bits/64])
					}
				}
				putBoth := func(sig int, name string, b []byte) {
					put(sig, name, front(b, binary.LittleEndian))
					put(sig, name, front(b, binary.BigEndian))
				}
				putKey := func(sig int, d *big.Int) {
					dR := mod(new(big.Int).Mul(d, R))
					put(sig, "d", le(d))
					put(sig, "dR", le(dR))
					put(sig, "dlimbs", veiled(d))
					put(sig, "dRlimbs", veiled(dR))
					put(sig, "dBE", be(d))
					putMore(sig, d)
					comb(sig, d, c.secret, "d/2", "dcomb", "ddigits")
					comb(sig, d, c.secretOnce, "d/2", "dcomb", "ddigits")
				}
				// The keys, values and chaining values of HMAC for a deterministic signature, and, if deep, the ends of the message schedules.
				putHMAC := func(sig int, e []byte, deep bool) (nonce []byte) {
					open := true // the first key is public
					hs := c.hash.Size()
					hash := func(m []byte) []byte { // puts what each block leaves
						n := len(m)
						m = append(append(slices.Clone(m), 0x80), make([]byte, (111-n%128+128)%128+8)...)
						m = binary.BigEndian.AppendUint64(m, uint64(8*n))
						h, state := c.hash.New(), []byte(nil)
						for i := 0; len(m) > 0; i, m = i+1, m[128:] {
							h.Write(m[:128])
							state, _ = h.(encoding.BinaryMarshaler).MarshalBinary()
							if i == 0 && open {
								continue
							}
							putBoth(sig, "hmac", state[4:68])
							if deep && (i < 2 || c.bits == 521) { // the third block holds nothing of a key on P-384
								w := schedule(m)
								put(sig, "sched", w[64:])
								for t := range w {
									w[t] += cubeRoots()[t]
								}
								put(sig, "sched", w[16:])
							}
						}
						return state[4 : 4+hs]
					}
					mac := func(k []byte, m ...[]byte) []byte {
						in, out := bytes.Repeat([]byte{0x36}, 128), bytes.Repeat([]byte{0x5c}, 128)
						subtle.XORBytes(in, in, k)
						subtle.XORBytes(out, out, k)
						if !open {
							putBoth(sig, "K", in[:hs])
							putBoth(sig, "K", out[:hs])
						}
						return hash(append(out, hash(slices.Concat(append([][]byte{in}, m...)...))...))
					}
					k, v := make([]byte, hs), bytes.Repeat([]byte{1}, hs)
					for b := range byte(2) {
						k = mac(k, v, []byte{b}, db, e)
						open = false
						v = mac(k, v)
						putBoth(sig, "K", k)
						putBoth(sig, "V", v)
					}
					for t := 0; t < c.size; t += hs {
						v = mac(k, v)
						putBoth(sig, "V", v)
						nonce = append(nonce, v...)
					}
					return nonce[:c.size]
				}
				f := c.secret.work.New().(*work).field
				var places []int // of element 4
				f.set(4, wordsOf(new(big.Int).Div(c.Params().P, big.NewInt(7))))
				for i, w := range memory(f) {
					if w > 1<<40 {
						places = append(places, i)
					}
				}
				if len(places) < 6 {
					panic("limbs")
				}
				putShared := func(sig int, x *big.Int) {
					put(sig, "x", le(x))
					put(sig, "xBE", be(x))
					f.set(4, wordsOf(x))
					var ws []uint64
					for _, i := range places {
						ws = append(ws, memory(f)[i])
					}
					put(sig, "xlimbs", ws)
				}
				putKey(-1, d)
				sc := bufio.NewScanner(out)
				nsig := 0
				for sc.Scan() && sc.Text() != "END" {
					if !strings.HasPrefix(sc.Text(), "S ") {
						continue
					}
					sa, sb, _ := strings.Cut(sc.Text()[2:], ",")
					a, _ := hex.DecodeString(sa)
					b, _ := hex.DecodeString(sb)
					if strings.HasPrefix(op, "sign") {
						ew := c.digest(digestOf(c, nsig))
						e := new(big.Int).SetBytes(func() []byte { b := make([]byte, 72); ew.fillBytes(b); return b }())
						r, s := new(big.Int).SetBytes(a[:c.size]), new(big.Int).SetBytes(a[c.size:])
						rd := mod(new(big.Int).Mul(r, d))
						sum := mod(new(big.Int).Add(rd, e))
						k := mod(new(big.Int).Mul(sum, new(big.Int).ModInverse(s, N)))
						if nsig == 0 { // the recovered nonce is the right one
							if x, _ := c.ScalarBaseMult(k.Bytes()); x.Mod(x, N).Cmp(r) != 0 {
								panic("nonce")
							}
						}
						ki := new(big.Int).ModInverse(k, N)
						put(nsig, "k", le(k))
						putMore(nsig, k)
						put(nsig, "R/k", le(mod(ki.Mul(ki, R))))
						comb(nsig, k, c.secret, "k/2", "comb", "digits")
						half := mod(new(big.Int).Mul(k, inv2))
						hw, lanes48, pairs30 := wordsOf(half), new([12][lanes]uint64), []uint64{}
						setLane(lanes48, 0, &hw)
						for i, g := range veiled(half) { // beside the limbs of −n, as the inversion on arm64 starts
							f, g := uint64(c.n.negated[i]^veil), g^veil
							pairs30 = append(pairs30, (f&mask30|g&mask30<<32)^veil, (f>>30&(1<<32-1)|g>>30<<32)^veil)
						}
						put(nsig, "limbs", veiled(half))
						put(nsig, "limbs48", (*[12 * lanes]uint64)(unsafe.Pointer(lanes48))[:])
						put(nsig, "limbs30", pairs30[:c.bits/60]) // above these the half of −n is zero, and the rest too short to tell from chance
						if op == "signnil" {
							t := putHMAC(nsig, e.FillBytes(make([]byte, c.size)), nsig < 100 || nsig >= 19700)
							if new(big.Int).Rsh(new(big.Int).SetBytes(t), uint(8*c.size-c.bits)).Cmp(k) != 0 {
								panic("HMAC")
							}
						}
						put(nsig, "r*d", le(rd))
						put(nsig, "r*d+e", le(sum))
						put(nsig, "kBE", be(k))
						if cn == "521" {
							tb := new(big.Int).Lsh(k, 7).FillBytes(make([]byte, 66))[:64]
							put(nsig, "Tbytes", front(tb, binary.LittleEndian))
							put(nsig, "Twords", front(tb, binary.BigEndian))
						}
					} else {
						if len(a) > 0 {
							putKey(nsig, new(big.Int).SetBytes(masked(a)))
						}
						if len(b) > 0 {
							putShared(nsig, new(big.Int).SetBytes(masked(b)))
						}
					}
					nsig++
				}
				for i := 0; i+8 <= len(program); i++ { // four digits are short enough to occur among constants
					w := binary.LittleEndian.Uint64(program[i:])
					if m, ok := marks[w]; ok {
						for _, m := range append(also[w], m) {
							numbers[m.number].words--
						}
						delete(marks, w)
					}
				}
				time.Sleep(100 * time.Millisecond)
				at, values := map[uint64]spot{}, map[uint64]uint64{}
				scan := func(b []byte, found map[spot]bool, base uint64) {
					for i := 0; i+8 <= len(b); i++ {
						if v := binary.LittleEndian.Uint64(b[i:]); v > 1<<40 {
							if m, ok := marks[v]; ok {
								for _, m := range append(also[v], m) {
									found[m] = true
								}
								if base != 0 && len(at) < 3000 {
									at[base+uint64(i)], values[base+uint64(i)] = m, v
								}
							}
						}
					}
				}
				pid := cmd.Process.Pid
				regs, regErr := map[spot]bool{}, ""
				tasks, _ := os.ReadDir(fmt.Sprintf("/proc/%d/task", pid))
				for _, task := range tasks {
					tid, _ := strconv.Atoi(task.Name())
					if err := syscall.PtraceAttach(tid); err != nil {
						regErr = " (ptrace: " + err.Error() + ")"
						continue
					}
					var ws syscall.WaitStatus
					syscall.Wait4(tid, &ws, syscall.WALL, nil)
					for _, nt := range []uintptr{1, 2, 0x202, 0x405} {
						buf := make([]byte, 16384)
						iov := syscall.Iovec{Base: &buf[0], Len: uint64(len(buf))}
						if _, _, en := syscall.Syscall6(syscall.SYS_PTRACE, 0x4204, uintptr(tid), nt, uintptr(unsafe.Pointer(&iov)), 0, 0); en == 0 {
							scan(buf[:iov.Len], regs, 0)
						}
					}
				}
				mem, _ := os.Open(fmt.Sprintf("/proc/%d/mem", pid))
				maps, _ := os.ReadFile(fmt.Sprintf("/proc/%d/maps", pid))
				found, total, ranges := map[spot]bool{}, 0, [][2]uint64{}
				for _, l := range strings.Split(string(maps), "\n") {
					var lo, hi uint64
					var perm string
					if n, _ := fmt.Sscanf(l, "%x-%x %s", &lo, &hi, &perm); n == 3 && strings.HasPrefix(perm, "rw") {
						ranges = append(ranges, [2]uint64{lo, hi})
						buf := make([]byte, hi-lo)
						n, _ := mem.ReadAt(buf, int64(lo))
						total += n
						scan(buf[:n], found, lo)
					}
				}
				mem.Close()
				for _, task := range tasks {
					tid, _ := strconv.Atoi(task.Name())
					syscall.PtraceDetach(tid)
				}
				where := map[string]int{}
				for p, m := range at {
					fmt.Fprintf(in, "%x\n", p)
					if sc.Scan() {
						form := forms[numbers[m.number].form]
						if slices.ContainsFunc(ranges, func(r [2]uint64) bool { return r[0] <= values[p] && values[p] < r[1] }) {
							form += "=address" // of the process's own memory: a chance match of 48 bits
						} else if strings.HasSuffix(form, "digits") && strings.HasPrefix(sc.Text(), "heap") {
							form += fmt.Sprintf("=%x", values[p]) // short enough to match by chance
						}
						where[sc.Text()+":"+form]++
					}
				}
				cmd.Process.Kill()
				go cmd.Wait()
				report := func(found map[spot]bool) string {
					got := map[int32]int{}
					for m := range found {
						got[m.number]++
					}
					whole, part, s := map[int32]bool{}, map[int32]bool{}, ""
					per := map[int32][3]int{}
					for i, n := range got {
						k := numbers[i]
						p := per[k.form]
						if n == int(k.words) {
							p[0]++
							whole[k.sig] = true
						} else {
							p[1]++
							p[2] = max(p[2], n)
							part[k.sig] = true
						}
						per[k.form] = p
					}
					for k := range whole {
						delete(part, k)
					}
					for f, name := range forms {
						if p, ok := per[int32(f)]; ok {
							s += fmt.Sprintf(" %s=%d+%d(%d)", name, p[0], p[1], p[2])
						}
					}
					return fmt.Sprintf("whole %d part %d [%s ]", len(whole), len(part), s)
				}
				fmt.Printf("M %s %s %s %s n=%d marks=%d %dMB memory: %s | registers%s: %s | words at %v\n", configs384[len(configs384)-1].name, cn, op, scen, nsig, len(marks), total>>20, report(found), regErr, report(regs), where)
			}
		}
	}
}

// schedule is the message schedule of FIPS 180-4, 6.4.2.
func schedule(m []byte) (w [80]uint64) {
	r := func(x uint64, n int) uint64 { return bits.RotateLeft64(x, -n) }
	for t := range w {
		if t < 16 {
			w[t] = binary.BigEndian.Uint64(m[8*t:])
		} else {
			a, b := w[t-2], w[t-15]
			w[t] = (r(a, 19) ^ r(a, 61) ^ a>>6) + w[t-7] + (r(b, 1) ^ r(b, 8) ^ b>>7) + w[t-16]
		}
	}
	return
}

// The fractional parts of the cube roots of the first 80 primes.
var cubeRoots = sync.OnceValue(func() (k [80]uint64) {
	p := int64(2)
	for t := range k {
		for !big.NewInt(p).ProbablyPrime(0) {
			p++
		}
		x, root := new(big.Int).Lsh(big.NewInt(p), 192), new(big.Int)
		for b := 67; b >= 0; b-- {
			if y := new(big.Int).SetBit(root, b, 1); new(big.Int).Exp(y, big.NewInt(3), nil).Cmp(x) <= 0 {
				root = y
			}
		}
		k[t], p = uint64(root.Bits()[0]), p+1
	}
	return
})
