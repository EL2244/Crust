package main

// sample.c for Go: the same table, options and output; its head explains them. Further options:
//
//	-g  the runtime as an application has it: collector running beside an allocating goroutine, preemption by signals
//	-F  a made-up clock, to test the plumbing without timing anything
//	-h  SSBD through AroundSecrets, for the work on secrets alone
//
// Without -g the collector runs only between sweeps, preemption by signals is off, stacks do not shrink, and the
// goroutine yields between calls before the monitor asks it to. The runtime's other threads run on CT_HOUSE (default:
// the processors that the process was started on). The places of stack, heap and buffers follow the seed.

import (
	"bufio"
	"crypto/subtle"
	"encoding/binary"
	"flag"
	"fmt"
	"math"
	"os"
	"runtime"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"time"
	"unsafe"

	"fastp"
	"golang.org/x/sys/unix"
)

func ticks() uint64
func chain()
func probe180()
func probe400()
func divisions(unit uint64)
func loads(unit uint64)
func setcsr(x uint32)

var (
	clock   uint64         // 0 constant rate, 1 perf's counter, 2 RDPRU, 3 made up
	counter unsafe.Pointer // perf's page
	fake    [2]uint64      // time and noise of the made-up clock
	steps   *struct {
		d     [4]float64
		p     [4]uintptr
		c     [8]uint64
		lines [128]byte
	}
	state [2]uint64
	junk  [][]byte
	grain = 1.0
)

const chainCycles, cOutMax = 3000.0, 16384

func init() {
	if s := os.Getenv("CT_SEED"); s != "" { // before the package allocates
		seed, _ := strconv.ParseUint(s, 10, 64)
		seedWith(seed ^ 0x5eed)
		for range 400 {
			junk = append(junk, make([]byte, 8<<(rnd()%12)+rnd()%512))
		}
	}
}

func seedWith(seed uint64) {
	state = [2]uint64{seed*0x9e3779b97f4a7c15 + 1, 77}
	for range 32 {
		rnd()
	}
}

func rnd() uint64 {
	a, b := state[0], state[1]
	a ^= a << 23
	state = [2]uint64{b, a ^ b ^ a>>17 ^ b>>26}
	return state[1] + b
}

func shuffle(v []uint32) {
	for i := len(v) - 1; i > 0; i-- {
		k := rnd() >> 32 * uint64(i+1) >> 32
		v[i], v[k] = v[k], v[i]
	}
}

func setGroups(slow uint64) {
	for i := range 4 {
		steps.d[i] = 1 + 2*float64(int64(slow>>i&1))
		steps.c[i] = 9 + longer*(slow>>i&1)
		steps.p[i] = uintptr(unsafe.Pointer(&steps.lines)) + 60*uintptr(slow>>i&1)
	}
}

func setDelay(b, random uint64) { setGroups((b&7 ^ 4) | b&((random&15-1)>>63<<3) | b>>4<<3) }

func fakeDelay(unit uint64) {
	for i := range 4 {
		fake[0] += unit * uint64(steps.d[i]+19) / 2 << (2 * i)
	}
}

func centre(y []uint32, q float64) float64 {
	slices.Sort(y)
	middle, sum, kept := float64(y[int(float64(len(y)-1)*q)]), 0.0, 0.0
	for i := 0; (grain > 4 || coarse) && i < len(y); i++ {
		if math.Abs(float64(y[i])-middle) < 1.5*grain {
			sum, kept = sum+float64(y[i]), kept+1
		}
	}
	if kept > 0 {
		return sum / kept
	}
	return middle
}

func quantile(q float64, f func()) float64 {
	var y [501]uint32
	for ok := false; !ok; ok = right(core) {
		for !right(core) {
			if time.Now().After(deadline) {
				die("no such core")
			}
		}
		for i := range y {
			phase()
			t := ticks()
			f()
			y[i] = uint32(ticks() - t)
		}
	}
	runtime.Gosched()
	return centre(y[:], q)
}

var sink int
var core string // -k
var deadline time.Time
var longer uint64 = 0xffff

// phase lets a call start at a random alignment to the tick of a coarse counter.
func phase() {
	if coarse {
		for n := rnd() >> 57; n > 0; n-- {
			sink++
		}
	}
}

func grainOfCounter() float64 {
	y, widest := make([]uint32, 20000), uint32(1)
	for i := range y {
		t := ticks()
		for n := i % 397; n > 0; n-- {
			sink++
		}
		y[i] = uint32(ticks() - t)
	}
	slices.Sort(y)
	for i := len(y) / 10; i < len(y)/2; i++ {
		widest = max(widest, y[i+1]-y[i])
	}
	return float64(widest)
}

func stepOf(delay func(uint64), chain func(), stamp float64) float64 {
	fast, slow, base := 1e30, 1e30, 1e30
	if coarse { // the clock and the core may change between turns: the median turn
		var y []float64
		for range 21 {
			setGroups(0)
			fast = quantile(0.5, func() { delay(8) })
			setGroups(15)
			slow = quantile(0.5, func() { delay(8) })
			y = append(y, (slow-fast)/(8*85)*chainCycles/(quantile(0.5, chain)-stamp))
		}
		slices.Sort(y)
		return y[10]
	}
	for range 20 {
		setGroups(0)
		fast = min(fast, quantile(0.25, func() { delay(8) }))
		setGroups(15)
		slow = min(slow, quantile(0.25, func() { delay(8) }))
		base = min(base, quantile(0.25, chain)-stamp)
	}
	return (slow - fast) / (8 * 85) * chainCycles / base
}

// -q first,count,stride as in train.h: before a call, a load of a pointer and a load through it at these code offsets
var pairs []func(*uintptr)
var flush, drain func(*uintptr)
var walk []*uintptr
var lines []uintptr

func makePairs(spec string) {
	first, count, stride := 0, 0, 8
	fmt.Sscanf(spec, "%d,%d,%d", &first, &count, &stride)
	b, _ := unix.Mmap(-1, 0, 20480, unix.PROT_READ|unix.PROT_WRITE, unix.MAP_PRIVATE|unix.MAP_ANON)
	at := func(i int, code string) func(*uintptr) {
		copy(b[i:], code)
		c := new(uintptr)
		*c = uintptr(unsafe.Pointer(&b[i]))
		return *(*func(*uintptr))(unsafe.Pointer(&c))
	}
	for o := first; o < first+count; o++ {
		i := o&7*2048 + o
		pairs = append(pairs, at(i, "\x48\x8b\x00\xe9"))
		binary.LittleEndian.PutUint32(b[i+4:], uint32(16384-i-8))
	}
	at(16384, "\x48\x8b\x00\xc3")
	flush, drain = at(17920, "\x0f\xae\x38\xc3"), at(17984, "\x0f\xae\xf0\xc3")
	unix.Mprotect(b, unix.PROT_READ|unix.PROT_EXEC)
	room := pages[uintptr](16384)
	walk, lines = pages[*uintptr](24), pages[uintptr](2048)
	for k := range walk {
		walk[k] = &room[8192+256+k*stride/8]
		*walk[k] = uintptr(unsafe.Pointer(&lines[(k*37%96*168+8)%2048&^7]))
	}
}

// prime walks over 24 pointers to lines that are not in the cache.
func prime() {
	for _, f := range pairs {
		for k := range walk {
			flush(&lines[(k*37%96*168+8)%2048&^7])
		}
		drain(nil)
		for k := range walk {
			f(walk[k])
		}
	}
}

func pages[T any](n int) []T {
	b, err := unix.Mmap(-1, 0, (n+1)*int(unsafe.Sizeof(*new(T))), unix.PROT_READ|unix.PROT_WRITE, unix.MAP_PRIVATE|unix.MAP_ANON)
	if err != nil {
		die(err)
	}
	for i := 0; i < len(b); i += 4096 {
		b[i] = 0
	}
	return unsafe.Slice((*T)(unsafe.Pointer(&b[0])), n)
}

func bytesOf[T any](v []T) []byte {
	return unsafe.Slice((*byte)(unsafe.Pointer(unsafe.SliceData(v))), len(v)*int(unsafe.Sizeof(*new(T))))
}

//go:noinline
func deeper(n int, f func()) {
	if n == 0 {
		f()
		return
	}
	deeper(n-1, f)
	sink++
}

//go:noinline
func grow() {
	var room [1 << 18]byte
	sink += int(room[sink&0xffff])
}

var zeros [128]uint64

func sample(lib string, op *fastp.CTOp, args []string) {
	fs := flag.NewFlagSet("sample", flag.ExitOnError)
	secs, most, seed, cpu := fs.Float64("s", 10, ""), fs.Int("n", 4000000, ""), fs.Uint64("r", 1, ""), fs.Int("c", -1, "")
	ssbd, csr, nops, again := fs.Bool("b", false, ""), fs.String("m", "1f80", ""), fs.Int("w", 180, ""), fs.Int("x", 0, "")
	constant, aperf, dit := fs.Bool("t", false, ""), fs.Bool("a", false, ""), fs.Bool("d", false, "")
	collect, madeUp := fs.Bool("g", false, ""), fs.Bool("F", false, "")
	bare, train := fs.Bool("p", false, ""), fs.String("q", "", "")
	around, stores := fs.Bool("h", false, ""), fs.Uint64("z", 1, "")
	fs.StringVar(&core, "k", "", "")
	if len(args) < 2 {
		die("usage: see the head of sample.c")
	}
	fs.Parse(args[2:])
	if os.Getenv("CT_SEED") == "" { // start again, so that all threads have the settings from their start
		if house := os.Getenv("CT_HOUSE"); house != "" {
			var cpus []int
			for _, c := range strings.Split(house, ",") {
				n, _ := strconv.Atoi(c)
				cpus = append(cpus, n)
			}
			pin(cpus...)
		}
		if *ssbd && !bypass(true) {
			die("cannot set SSBD")
		}
		godebug := os.Getenv("GODEBUG")
		if !*collect {
			godebug += ",asyncpreemptoff=1,gcshrinkstackoff=1"
		}
		exe, _ := os.Executable()
		die(unix.Exec(exe, os.Args, append(os.Environ(), "GODEBUG="+godebug, "GOMAXPROCS=2", fmt.Sprint("CT_SEED=", *seed))))
	}
	if *around && !(bypass(true) && bypass(false)) {
		die("cannot set SSBD")
	}
	var marked uint64 // operations named _key are timed from the pin on
	if keyed := strings.HasSuffix(op.Name, "_key"); *around || keyed {
		fastp.AroundSecrets(func(begin bool) {
			if *around {
				bypass(begin)
			}
			if keyed && begin {
				marked = ticks()
			}
		})
	}
	if *cpu >= 0 {
		pin(*cpu)
	}
	mxcsr, _ := strconv.ParseUint(*csr, 16, 32)
	probe, chain := map[int]func(){180: probe180, 400: probe400}[*nops], chain
	if probe == nil {
		die("-w is 180 or 400")
	}
	if *bare {
		probe = func() {}
	}
	off := bypassOff()
	seedWith(*seed)
	debug.SetGCPercent(-1)

	t, _ := os.ReadFile(args[0])
	if len(t) < 8 {
		die("bad table")
	}
	n, inLen := int(binary.LittleEndian.Uint32(t)), int(binary.LittleEndian.Uint32(t[4:]))
	if n < 2 || n > 65535 || len(t) < 8+n*(1+inLen) {
		die("bad table")
	}
	length, mask := inLen, uint64(4095&^7)
	if op.Prepare != nil {
		length, mask = op.WorkLen, 4095&^63
	}
	size := (8 + length + 63) &^ 63
	records, dealt, page := pages[byte](n*size), pages[byte](n*size+8192), pages[byte](length+outMax+12288)
	at := int(rnd() & mask)
	work := page[at : at+length : at+length]
	at = (at + length + 63 + int(rnd()%4096)) &^ 63
	out := page[at : at+outMax]
	steps = &pages[struct {
		d     [4]float64
		p     [4]uintptr
		c     [8]uint64
		lines [128]byte
	}](1)[0]
	status, hash := make([]int32, n), make([]uint64, n)
	run, made := op.Run, make([]uint32, n) // what Prepare allocates lies in random order, not by class
	for i := range made {
		made[i] = uint32(i)
	}
	shuffle(made)
	for _, j := range made {
		i := int(j)
		raw := t[8+i*(1+inLen):][:1+inLen]
		if op.Prepare != nil {
			op.Prepare(work, raw[1:])
		} else {
			copy(work, raw[1:])
		}
		binary.LittleEndian.PutUint64(records[i*size:], uint64(raw[0])<<32)
		copy(records[i*size+8:], work)
		clear(out)
		status[i], hash[i] = int32(run(out, work)), 0xcbf29ce484222325
		for _, b := range out {
			hash[i] = (hash[i] ^ uint64(b)) * 0x100000001b3
		}
		for range cOutMax - outMax {
			hash[i] *= 0x100000001b3
		}
	}
	copy(work, records[8:]) // the calibration calls the first record, a random input
	times, probed, record := pages[uint32](*most), pages[uint16](*most), pages[uint16](*most)
	place, order, chains := make([]uint32, n), make([]uint32, n), make([]uint32, 0, 4096)
	for i := range n {
		place[i], order[i] = uint32(i), uint32(i)
	}
	// Calls are logged by the place of the record, which changes with every deal: a label kept for the whole process could itself move the time.
	deals, from := pages[uint16](*most/8 + 2*n)[:0], pages[uint32](*most/(8*n) + 2)[:0]

	var stamp, ratio, call, step, extra, hz float64
	var unit uint64
	calls, delay, kind := 0, divisions, "divisions"
	measure := func() {
		switch {
		case *madeUp:
			clock, fake[1], delay = 3, *seed, fakeDelay
			chain, probe = func() { fake[0] += chainCycles }, func() { fake[0] += 500 }
		case *aperf:
			clock = 2
		case !*constant:
			openCounter()
		}
		var before, after runtime.MemStats
		runtime.GC()
		runtime.ReadMemStats(&before)
		warm := 0
		for t := time.Now(); time.Since(t) < 200*time.Millisecond; warm++ {
			run(out, work)
		}
		runtime.ReadMemStats(&after)
		perSweep := (after.TotalAlloc - before.TotalAlloc) / uint64(warm) * uint64(2*n*(1+*again))
		if clock == 0 {
			grain = grainOfCounter()
		}
		deadline = time.Now().Add(time.Duration(3**secs+20) * time.Second)
		stamp = 1e30
		for range 20 {
			stamp = min(stamp, quantile(0.25, func() {}))
		}
		ratio = chainCycles / (quantile(0.1, chain) - stamp)
		call = (quantile(0.05, func() { run(out, work) }) - stamp) * ratio
		if marked != 0 {
			t0 := ticks()
			run(out, work)
			t1 := ticks()
			call *= float64(t1-marked) / float64(t1-t0)
		}
		for _, o := range []int{0, 60} {
			binary.LittleEndian.PutUint64(steps.lines[o:], uint64(uintptr(unsafe.Pointer(&steps.lines[o]))))
		}
		if step = stepOf(delay, chain, stamp); step < 0.5 && coarse {
			delay, kind = integers, "integers"
			if step = stepOf(delay, chain, stamp); step < 0.5 {
				longer = 1 << 40
				step = stepOf(delay, chain, stamp)
			}
		}
		if step < 0.5 {
			delay, kind = loads, "loads"
			step = stepOf(delay, chain, stamp)
		}
		unit = uint64(max(1, call/20000/max(step, 1)+0.5))
		setDelay(0, 0)
		extra = (quantile(0.1, func() { delay(unit) }) - stamp) * ratio
		if *collect {
			debug.SetGCPercent(100)
			go func() {
				var live [256][]*byte
				for i := 0; ; i++ {
					live[i%256] = make([]*byte, 4096)
					if i%16 == 0 {
						time.Sleep(100 * time.Microsecond)
					}
				}
			}()
		}

		makePairs(*train)
		start, begin, base, allocated := ticks(), time.Now(), 0, uint64(1<<62)
		yield, yielded := uint64(1e7/ratio), start // ten million cycles, under the monitor's 10 ms
		for sweep := 0; calls+2*n <= *most && time.Since(begin).Seconds() < *secs; sweep++ {
			if allocated += perSweep; !*collect && allocated > 8<<20 {
				runtime.GC()
				allocated = perSweep
			}
			if sweep%4 == 0 {
				shuffle(place)
				base = int(rnd() % 64 * 64)
				for i := range n {
					copy(dealt[base+i*size:][:size], records[int(place[i])*size:])
					deals = append(deals, uint16(place[i]))
				}
				from = append(from, uint32(calls))
			}
			for !right(core) && time.Since(begin).Seconds() < *secs {
			}
			if coarse {
				chain() // a collection just before slows the clock
			}
			t0, mark := ticks(), calls
			chain()
			if t := uint32(ticks() - t0); len(chains) < cap(chains) {
				chains = append(chains, t)
			} else {
				chains[sweep%4096] = t
			}
			shuffle(order)
			for i := range 2 * n {
				if core != "" && i%16 == 0 { // calls since the last look are dropped if the thread has moved
					if !right(core) {
						for calls = mark; !right(core) && time.Since(begin).Seconds() < *secs; {
						}
					}
					mark = calls
				}
				r := dealt[base+int(order[i/2])*size:][:size]
				h := binary.LittleEndian.Uint64(r)
				copy(work, r[8:])
				setDelay(h>>32, rnd()>>32)
				record[calls] = uint16(order[i/2])
				setcsr(uint32(mxcsr))
				for j := i & 1 * *again; j > 0; j-- {
					run(out, work)
				}
				phase()
				prime()
				a := ticks()
				probe()
				for j := *seed % *stores; j > 0; j-- {
					zeros[j%128] = 0
				}
				b := ticks()
				run(out, work)
				delay(unit)
				e := ticks()
				probed[calls], times[calls] = uint16(min(b-a, 65535)), uint32(min(e-max(b, marked), 0xffffffff))
				calls++
				if i&1 == 1 && e-yielded > yield && !*collect {
					runtime.Gosched()
					yielded = e
				}
			}
		}
		hz = float64(ticks()-start) / time.Since(begin).Seconds()
		setcsr(0x1f80)
	}
	grow()
	deeper(int(rnd()%256), func() {
		if *dit {
			subtle.WithDataIndependentTiming(measure)
		} else {
			measure()
		}
	})
	if len(chains) > 0 {
		ratio = chainCycles / (centre(chains, map[bool]float64{true: 0.5, false: 0.25}[coarse]) - stamp)
	}

	f, e := os.Create(args[1])
	if e != nil {
		die(e)
	}
	w, bit := bufio.NewWriter(f), map[bool]int{true: 1}
	fmt.Fprintf(w, "{\"lib\":%q,\"set\":%q,\"op\":%q,\"out\":8,\"varies\":%d,\"distinct\":%d,\"records\":%d,\"calls\":%d,\"seed\":%d,\"cpu\":%d,\"ssbd\":%d,\"dit\":%d,"+
		"\"mxcsr\":%d,\"nops\":%d,\"ticks_per_second\":%.0f,\"stamp\":%.1f,\"grain\":%.0f,\"cycles_per_tick\":%.5f,\"call\":%.0f,\"extra\":%.0f,\"step\":%.3f,"+
		"\"unit\":%d,\"delay\":%q,\"counter\":%q,\"binary\":%q}\n",
		lib, op.Curve, op.Name, bit[op.Inputs == "Np"], min(n, 128), n, calls, *seed, *cpu, bit[off], bit[*dit],
		mxcsr, *nops, hz, stamp, grain, ratio, call, extra, step, unit, kind, []string{"constant rate", "core cycles", "all cycles", "made up"}[clock], os.Args[0])
	for i, d := 0, 0; i < calls; i++ {
		for d+1 < len(from) && int(from[d+1]) <= i {
			d++
		}
		record[i] = deals[d*n+int(record[i])]
	}
	for _, b := range [][]byte{bytesOf(status), bytesOf(hash), bytesOf(times[:calls]), bytesOf(probed[:calls]), bytesOf(record[:calls])} {
		w.Write(b)
	}
	if w.Flush() != nil || f.Close() != nil {
		die("cannot write")
	}
}
