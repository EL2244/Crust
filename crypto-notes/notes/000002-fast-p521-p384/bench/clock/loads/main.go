// loads: how far the clock falls when calls run among ordinary work on both threads of a core. Process A does fixed work
// with and without calls and probes the clock after every unit of work; B, on the core's other thread, does work of its own.
// run.sh builds and runs it, and falls.py reads its output.
package main

/*
#cgo CFLAGS: -I${SRCDIR}/../..
#cgo LDFLAGS: -ldl
#include <dlfcn.h>
#include <string.h>
#include <stdlib.h>
#include "adapter.h"
struct job { const struct bench_op *op; void *state; size_t i; };
static void go_run(struct job *j) { if (j->op->run(j->state, j->i)) abort(); }
static void *runner(void) { return (void *)go_run; }
static struct job *open_job(const char *so, const char *curve, const char *name, struct bench_input *pool, size_t n) {
	void *h = dlopen(so, RTLD_NOW | RTLD_LOCAL); if (!h) return 0;
	const struct bench_lib *(*o)(const char *) = dlsym(h, "bench_open"); const struct bench_lib *l = o("");
	for (size_t i = 0; i < l->n_ops; i++) if (!strcmp(l->ops[i].curve, curve) && !strcmp(l->ops[i].name, name)) {
		struct job *j = malloc(sizeof *j); j->op = &l->ops[i]; j->state = j->op->prepare(j->op, pool, n); return j; }
	return 0;
}
*/
import "C"

import (
	"bytes"
	"compress/flate"
	"crypto"
	"crypto/ecdsa"
	"crypto/elliptic"
	crand "crypto/rand"
	"encoding/asn1"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math/big"
	"math/rand/v2"
	"os"
	"os/exec"
	"runtime"
	"runtime/debug"
	"sort"
	"strconv"
	"strings"
	"sync/atomic"
	"unsafe"

	"golang.org/x/sys/unix"
	"loads/probe"
)

//go:linkname asmcgocall runtime.asmcgocall
func asmcgocall(fn, arg unsafe.Pointer) int32

//go:linkname now runtime.nanotime
func now() int64

func must[T any](v T, err error) T {
	if err != nil {
		panic(err)
	}
	return v
}

const pool = 256

type inputs struct {
	key         *ecdsa.PrivateKey
	digest, raw [][]byte
}

func makeInputs(c elliptic.Curve, h crypto.Hash) *inputs {
	in := &inputs{key: must(ecdsa.GenerateKey(c, crand.Reader))}
	n := (c.Params().BitSize + 7) / 8
	for range pool {
		x := h.New()
		x.Write([]byte(crand.Text()))
		d := x.Sum(nil)
		der := must(ecdsa.SignASN1(crand.Reader, in.key, d))
		var rs struct{ R, S *big.Int }
		must(asn1.Unmarshal(der, &rs))
		in.digest = append(in.digest, d)
		in.raw = append(in.raw, append(rs.R.FillBytes(make([]byte, n)), rs.S.FillBytes(make([]byte, n))...))
	}
	return in
}

var curves = map[string]elliptic.Curve{"384": elliptic.P384(), "521": elliptic.P521()}
var hashes = map[string]crypto.Hash{"384": crypto.SHA384, "521": crypto.SHA512}
var made = map[string]*inputs{}

// contender makes "adapter+operation-curve", or "control-0": a chain of additions in place of a call.
func contender(name string) func(int) {
	at := strings.LastIndex(name, "-")
	lib, cv := name[:at], name[at+1:]
	if lib == "control" {
		return func(int) { probe.Chain(1200) }
	}
	if made[cv] == nil {
		made[cv] = makeInputs(curves[cv], hashes[cv])
	}
	in := made[cv]
	lib, op, _ := strings.Cut(lib, "+")
	p := unsafe.Slice((*C.struct_bench_input)(C.calloc(pool, C.sizeof_struct_bench_input)), pool)
	put := func(to *C.uint8_t, b []byte) { copy(unsafe.Slice((*byte)(to), len(b)), b) }
	for i := range p {
		p[i].len, p[i].digest_len = C.size_t(len(in.raw[i])/2), C.size_t(len(in.digest[i]))
		put(&p[i].d[0], must(in.key.Bytes()))
		put(&p[i].Q[0], must(in.key.PublicKey.Bytes()))
		put(&p[i].digest[0], in.digest[i])
		put(&p[i].sig[0], in.raw[i])
		k, peer := must(ecdsa.GenerateKey(curves[cv], crand.Reader)), must(ecdsa.GenerateKey(curves[cv], crand.Reader))
		put(&p[i].k[0], must(k.Bytes()))
		put(&p[i].P[0], must(peer.PublicKey.Bytes()))
	}
	j := C.open_job(C.CString(*dir+"/"+lib+".so"), C.CString("P-"+cv), C.CString(op), &p[0], pool)
	if j == nil {
		panic("no " + name)
	}
	run := C.runner()
	return func(i int) { j.i = C.size_t(i); asmcgocall(run, unsafe.Pointer(j)) }
}

var sink int
var dir = flag.String("dir", ".", "folder of the adapters")

// unit makes one piece of other work.
func unit(kind string) func() {
	doc := map[string]any{}
	for i := range 14 {
		doc[fmt.Sprint("key", i)] = []any{i, strings.Repeat("x", 3*i), map[string]any{"a": i, "b": 1.5, "c": true}}
	}
	text := must(json.Marshal(doc))
	if size, ok := strings.CutPrefix(kind, "tls"); ok { // json, and a record sealed by AWS-LC every 40 units
		j, run, n, u := C.open_job(C.CString(*dir+"/gcm.so"), C.CString("gcm"), C.CString("gcm"), nil, 0), C.runner(), 0, unit("json")
		j.i = C.size_t(must(strconv.Atoi(size)))
		return func() {
			u()
			if n++; n%40 == 0 {
				asmcgocall(run, unsafe.Pointer(j))
			}
		}
	}
	switch kind {
	case "chain":
		return func() { probe.Chain(600) }
	case "adds": // independent integer work, many instructions a cycle
		return func() {
			var a, b, c, d int
			for i := range 1000 {
				a, b, c, d = a+i, b^i, c-i, d|i
			}
			sink += a + b + c + d
		}
	case "json":
		var b bytes.Buffer
		return func() { b.Reset(); json.Compact(&b, text) }
	case "alloc":
		return func() { var v map[string]any; json.Unmarshal(text, &v); sink += len(v) }
	case "flate":
		self := must(os.ReadFile("/proc/self/exe"))[1<<20:][:1<<14]
		w := must(flate.NewWriter(io.Discard, 5))
		return func() { w.Write(self[:4096]); w.Flush() }
	case "hash":
		m, keys := map[string]int{}, []string{}
		for i := range 500000 {
			keys = append(keys, strconv.Itoa(i))
			m[keys[i]] = i
		}
		rand.Shuffle(len(keys), func(i, j int) { keys[i], keys[j] = keys[j], keys[i] })
		at := 0
		return func() {
			for _, k := range keys[at : at+100] {
				sink += m[k]
			}
			at = (at + 100) % len(keys)
		}
	}
	panic(kind)
}

// The shared page: units, time, units again, calls (B writes); contender+1, units a round, collect, B's thread (A writes, but the last).
type page struct{ u1, t, u2, calls, who, per, gc, tid atomic.Int64 }

func (p *page) mark() (u, t, c int64) {
	for {
		u2 := p.u2.Load()
		t, c = p.t.Load(), p.calls.Load()
		if u = p.u1.Load(); u == u2 {
			return
		}
	}
}

var ts unix.Timespec

func nap(ns int64) {
	ts.Nsec = ns
	unix.RawSyscall(unix.SYS_NANOSLEEP, uintptr(unsafe.Pointer(&ts)), 0, 0)
}
func pin(c int) {
	var s unix.CPUSet
	s.Set(c)
	if err := unix.SchedSetaffinity(0, &s); err != nil {
		panic(err)
	}
}
func waited(path string) int64 {
	b, err := os.ReadFile(path)
	if err != nil {
		return -1
	}
	return must(strconv.ParseInt(strings.Fields(string(b))[1], 10, 64))
}
func collect() {
	var m runtime.MemStats
	runtime.ReadMemStats(&m)
	if m.HeapAlloc > 300<<20 {
		runtime.GC()
	}
}

func main() {
	a, b := flag.Int("a", 0, "cpu of A"), flag.Int("b", 0, "cpu of B")
	work, sib := flag.String("work", "json", ""), flag.String("sib", "idle", "idle, same (work and calls as in A), shell or a kind of work; :BURST:PERCENT lets both threads sleep")
	who, gaps := flag.String("who", "", ""), flag.String("gaps", "100,300,1000,1700,3000", "")
	reps, asB := flag.Int("reps", 10, ""), flag.String("asb", "", "set by A when it starts B")
	flag.Parse()
	debug.SetGCPercent(-1)
	label, burst, duty := *sib, int64(0), 0.0
	if k, v, ok := strings.Cut(*sib, ":"); ok {
		v, d, _ := strings.Cut(v, ":")
		*sib, burst, duty = k, int64(must(strconv.Atoi(v)))*1000, float64(must(strconv.Atoi(d)))
	}
	var dozed, until int64
	doze := func() {
		if t := now(); burst > 0 && t > until {
			nap(max(1, int64(rand.ExpFloat64()*float64(burst)*(100-duty)/duty)-55e3))
			dozed += now() - t
			until = now() + int64(rand.ExpFloat64()*float64(burst))
		}
	}
	now := func() int64 { return now() - dozed }
	names := strings.Split(*who, ",")
	var run []func(int)
	if *asB == "" || *sib == "same" {
		for _, n := range names {
			run = append(run, contender(n))
		}
	}
	path := *asB
	if path == "" {
		f := must(os.CreateTemp("", "loads"))
		f.Truncate(4096)
		path = f.Name()
		defer os.Remove(path)
	}
	p := (*page)(unsafe.Pointer(&must(unix.Mmap(must(unix.Open(path, unix.O_RDWR, 0)), 0, 4096, 3, unix.MAP_SHARED))[0]))
	if *asB != "" {
		kind := *sib
		if kind == "same" {
			kind = *work
		}
		u, n, left := unit(kind), int64(0), int64(0)
		pin(*b)
		p.tid.Store(int64(unix.Gettid()))
		for {
			u()
			if w := p.who.Load(); *sib == "same" && w > 0 {
				if left--; left <= 0 {
					run[w-1](rand.IntN(pool))
					p.calls.Add(1)
					per := p.per.Load()
					left = max(1, per-per/4+rand.Int64N(per/4*2+1))
				}
			}
			n++
			p.u1.Store(n)
			p.t.Store(now())
			p.u2.Store(n)
			doze()
			if p.gc.Load() == 1 {
				collect()
				pin(*b)
				p.tid.Store(int64(unix.Gettid()))
				p.gc.Store(0)
			}
		}
	}
	statB := func() string { return "" }
	if *sib != "idle" {
		c := exec.Command(os.Args[0], append(os.Args[1:], "-asb", path)...)
		if *sib == "shell" {
			c = exec.Command("taskset", "-c", strconv.Itoa(*b), "dash", "-c", "while :; do :; done")
		}
		c.Stderr, c.SysProcAttr = os.Stderr, &unix.SysProcAttr{Pdeathsig: unix.SIGKILL}
		if err := c.Start(); err != nil {
			panic(err)
		}
		defer c.Process.Kill()
		for *sib != "shell" && p.u2.Load() < 100 {
			unix.Nanosleep(&unix.Timespec{Nsec: 1e7}, nil)
		}
		if *sib == "shell" {
			p.tid.Store(int64(c.Process.Pid))
		}
		statB = func() string { return fmt.Sprintf("/proc/%d/task/%d/schedstat", c.Process.Pid, p.tid.Load()) }
	}
	pin(*a)
	u := unit(*work)
	probes := make([]float64, 0, 1<<20)
	t0, k0 := now(), probe.Ticks()
	step := func() { u(); probes = append(probes, probe.Clock()); doze() }
	var times []float64
	for range 40 {
		t := now()
		for range 500 {
			step()
		}
		times, probes = append(times, float64(now()-t)/500), probes[:0]
	}
	sort.Float64s(times)
	tsc := float64(probe.Ticks()-k0) / float64(now()-t0)
	fmt.Printf("# unit %.0f ns, tsc %.4f GHz\nwork,sib,who,gap,arm,rounds,ns,call,callmed,ghz,ghzmed,ghzfirst,bunits,bns,bcalls,waita,waitb\n", times[10], tsc)
	calls := make([]float64, 0, 1<<16)
	window := func(w, gap, per int, on bool) {
		p.per.Store(int64(per))
		if p.who.Store(0); on {
			p.who.Store(int64(w + 1))
		}
		round := func() {
			if on {
				i := rand.IntN(pool)
				t := now()
				run[w](i)
				calls = append(calls, float64(now()-t))
			}
			probes = append(probes, -probe.Clock())
			for range per {
				step()
			}
		}
		wa, wb := waited("/proc/thread-self/schedstat"), waited(statB())
		for t, n := now(), 0; now()-t < 20e6 || n < 2; n++ {
			round()
		}
		probes, calls = probes[:0], calls[:0]
		bu, bt, bc := p.mark()
		t, n := now(), 0
		for ; now()-t < 28e6 || n < 10; n++ {
			round()
		}
		ns := now() - t
		bu2, bt2, bc2 := p.mark()
		wa, wb = waited("/proc/thread-self/schedstat")-wa, waited(statB())-wb
		var first []float64
		sum, call, kept := 0.0, 0.0, probes[:0]
		for _, x := range probes {
			if x < 0 {
				first = append(first, -x)
			} else {
				kept = append(kept, x)
			}
		}
		sort.Float64s(kept)
		sort.Float64s(first)
		sort.Float64s(calls)
		mid := kept[len(kept)/2]
		cut := kept[:len(kept)-len(kept)/50]
		for _, x := range cut {
			sum += x
		}
		med := 0.0
		for _, x := range calls {
			call += x / float64(n)
			med = calls[len(calls)/2]
		}
		ghz := func(x float64) float64 { return probe.Cycles / x * tsc }
		fmt.Printf("%s,%s,%s,%d,%v,%d,%d,%.0f,%.0f,%.4f,%.4f,%.4f,%d,%d,%d,%d,%d\n", *work, label, names[w], gap, on, n, ns, call, med,
			ghz(sum/float64(len(cut))), ghz(mid), ghz(first[len(first)/2]), bu2-bu, bt2-bt, bc2-bc, wa, wb)
	}
	for range *reps {
		for _, g := range strings.Split(*gaps, ",") {
			gap := must(strconv.Atoi(g))
			per := max(1, int(float64(gap)*1000/times[10]+0.5))
			for _, w := range rand.Perm(len(run)) {
				p.who.Store(0)
				collect()
				if *sib != "idle" && *sib != "shell" {
					for p.gc.Store(1); p.gc.Load() == 1; {
					}
				}
				pin(*a)
				run[w](0)
				f := rand.IntN(2) == 0
				window(w, gap, per, f)
				window(w, gap, per, !f)
			}
		}
	}
}
