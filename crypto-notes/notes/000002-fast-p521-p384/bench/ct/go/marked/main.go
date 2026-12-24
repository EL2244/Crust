//go:build ct && darwin && arm64

// marked is bench/ct's marked.c for ECDH in the Go implementation, with stored peer tables (o=0) and with a peer seen once (o=1).
//
// It plays a peer that foresees the seed of the random scale: it draws points until a word of the peer's tables has the
// form of an address, takes a key whose call stores that word (class 1) and one whose call does not (class 0), and maps
// the workspace and a marked line to fit the word. Then it calls ECDH with either key, with the foreseen seed (A0) or a
// fresh one (A1), with DIT clear (d0) or set (d1), while the lines that hold the word are pushed out of the core's cache
// (m as in marked.c), and times a load of the marked line. It prints fast loads / calls for class 0 and class 1; in= says
// for how many of the 16 words a watching thread saw the word, by seed and class. It touches only lines of its own.
//
// marked d takes a word of four digits of the key instead, on P-521, in ECDH with stored peer tables (o=0) and in the making of
// the public key (o=2). The build marked-go-unmarked, which leaves the tag bit out of the digits, is its control.
package main

import (
	"crypto/ecdh"
	crand "crypto/rand"
	"fmt"
	"io"
	"math/rand/v2"
	"os"
	"runtime"
	"runtime/debug"
	"slices"
	"strings"
	"sync/atomic"
	"syscall"
	"time"
	"unsafe"

	"fastp"
)

func flush(p uintptr)
func fence()
func touch(p uintptr)
func spin(n int)
func setDIT()
func put(p uintptr, v uint64)
func get(p uintptr) uint64
func reload(p, q uintptr) uint64 // ticks of a load of p, after one of q on the same page
func add0(p uintptr)             // an atomic access, which takes the line
func ticks() uint64

// source gives zeros while foreseen is set.
type source struct{ io.Reader }

var foreseen bool

func (s source) Read(b []byte) (int, error) {
	if foreseen {
		clear(b)
		return len(b), nil
	}
	return s.Reader.Read(b)
}

// at maps n bytes at a (anywhere for 0), and returns 0 if the place is taken.
func at(a, n uintptr) uintptr {
	p, _, e := syscall.Syscall6(syscall.SYS_MMAP, a, n, 3, syscall.MAP_ANON|syscall.MAP_PRIVATE, ^uintptr(0), 0)
	if e != 0 {
		return 0
	}
	if a != 0 && p != a {
		syscall.Syscall(syscall.SYS_MUNMAP, p, n, 0)
		return 0
	}
	for i := uintptr(0); i < n; i += 8 {
		put(p+i, 0)
	}
	return p
}

type item struct {
	word       uint64
	mark, work uintptr
	bytes      int
	w          any
	q          *ecdh.PublicKey
	kept       [2]*fastp.Peer // by seed
	k          [2]*fastp.PrivateKey
	lines      []uintptr
	seen       [2]int
}

var keep = ^uint64(0) // the bits of a word that the helper compares
var job, ack, class atomic.Int32
var current atomic.Pointer[item]

// helper looks for the word in the workspace (job 1) or flushes the lines where it was seen (job 2).
func helper() {
	runtime.LockOSThread()
	setDIT()
	for {
		j, t := job.Load(), current.Load()
		ack.Store(j)
		for j == 1 && job.Load() == 1 {
			for p := t.work; p < t.work+uintptr(t.bytes); p += 8 {
				if get(p)&keep == t.word {
					t.seen[class.Load()]++
					if l := p &^ 127; len(t.lines) < 12 && !slices.Contains(t.lines, l) {
						t.lines = append(t.lines, l)
					}
				}
			}
		}
		for j == 2 && job.Load() == 2 {
			for _, l := range t.lines {
				flush(l)
			}
			fence()
		}
	}
}

func set(j int32, t *item) {
	current.Store(t)
	job.Store(j)
	for ack.Load() != j {
	}
}

func r(n int) uintptr { return uintptr(rand.IntN(n)) }

var pool, scratch uintptr

// scrub feeds the prefetcher 160 other addresses, so that it forgets the last call.
func scrub() {
	a := scratch + r(63)<<14
	for i := range uintptr(160) {
		put(a+128*i, uint64(pool+r(256)<<14+r(120)*128))
	}
	fence()
	for i := range uintptr(160) {
		flush(a + 128*i)
	}
	fence()
	for i := range uintptr(160) {
		touch(a + 128*(i*37%160))
		spin(60)
	}
	fence()
	for i := range uintptr(160) {
		put(a+128*i, 0)
	}
}

var file uintptr
var used [14336][130]bool
var next int

// fresh maps a page of a file behind t whose lines near t have not been used, and returns another line of it.
func fresh(t uintptr) uintptr {
	l := t >> 7 & 127
	for i := 0; ; i++ {
		next = (next + 1237) % len(used)
		if !slices.Contains(used[next][l:l+4], true) {
			break
		}
		if i > len(used) {
			os.Exit(4)
		}
	}
	copy(used[next][l:l+4], []bool{true, true, true, true})
	page := t &^ 16383
	if p, _, _ := syscall.Syscall6(syscall.SYS_MMAP, page, 16384, 1, syscall.MAP_SHARED|syscall.MAP_FIXED, file, uintptr(next)<<14); p != page {
		os.Exit(5)
	}
	touch(page + 16256)
	fence()
	return page + 16256
}

var turn atomic.Uint64
var moved atomic.Pointer[item]
var acks [6]struct {
	ack, slow atomic.Uint64
	_         [112]byte
}
var movers int
var quick = ^uint64(0)

func slow() bool {
	a := ticks()
	spin(6000)
	return (ticks()-a)*4 > quick*5
}

// mover takes the lines of the item if it finds itself on a slow core.
func mover(me int) {
	runtime.LockOSThread()
	for t := uint64(0); ; {
		for turn.Load() == t {
		}
		t = turn.Load()
		e, s := moved.Load(), t&1 == 1 && slow()
		acks[me].slow.Store(0)
		if s {
			acks[me].slow.Store(1)
		}
		acks[me].ack.Store(t)
		for s && turn.Load() == t {
			for _, l := range e.lines {
				add0(l)
				spin(200)
			}
		}
	}
}

// move starts the movers on e or, with nil, stops them, and returns how many are at work.
func move(e *item) (n uint64) {
	moved.Store(e)
	t := turn.Add(1)
	for i := range movers {
		for acks[i].ack.Load() != t {
		}
		n += acks[i].slow.Load()
	}
	return
}

func draw(p *fastp.Marked) *fastp.PrivateKey {
	d := make([]byte, p.Size())
	for i := range d {
		d[i] = byte(rand.Uint32())
	}
	if len(d) == 66 {
		d[0] &= 1
	} else {
		d[0] %= 255
	}
	return p.Key(d)
}

func findDigits(p *fastp.Marked, base bool) (items []*item, tries int) {
	for ; len(items) < 16 && tries < 40000; tries++ {
		k := draw(p)
		v := p.DigitWord(k, 0)
		a := uintptr(v)
		if v == 0 || at(a&^16383, 16384) == 0 {
			continue
		}
		e := &item{word: v, mark: a &^ 127, work: at(a>>32<<32+0xc0000000+uintptr(len(items))<<20, 10<<14), q: p.Point(draw(p)), bytes: 16384}
		if e.work == 0 {
			continue
		}
		e.w, e.kept[0], e.k[1] = p.Whole(unsafe.Pointer(e.work)), p.Base(), k
		if !base {
			e.kept[0] = p.Peer(e.q)
		}
		for e.k[0] = draw(p); p.DigitWord(e.k[0], v>>32) != 0; e.k[0] = draw(p) {
		}
		items = append(items, e)
	}
	return
}

func find(p *fastp.Marked) (items []*item, tries int) {
	for ; len(items) < 16; tries++ {
		q := p.Point(draw(p))
		foreseen = true
		kept := p.Peer(q)
		foreseen = false
		p.Negated(kept, func(m, j int, v uint64) bool {
			if hi := v >> 32; m == p.Tables()-1 && m > 0 || hi < 0x200 || hi >= 0x5f00 || v&16383 > 15000 || v&16383 < 1024 {
				return false
			}
			a := uintptr(v)
			if at(a&^16383, 16384) == 0 {
				return false
			}
			e := &item{word: v, mark: a &^ 127, work: at((a^0x80000000)&^0xfffff, 9<<14), q: q, kept: [2]*fastp.Peer{kept, p.Peer(q)}}
			if e.work == 0 {
				return false
			}
			e.w, e.bytes = p.Work(unsafe.Pointer(e.work))
			for c := range 2 {
				for {
					e.k[c] = draw(p)
					if n := p.Picks(e.k[c], m, j); c == 1 && n[1] > 0 || c == 0 && n[1] == 0 && n[0] > 0 {
						break
					}
				}
			}
			items = append(items, e)
			return true
		})
	}
	return
}

func measure(p *fastp.Marked, items []*item, seeds, mode int, cut float64) (fast, n [2][2][2]int) {
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	end := time.Now().Add(6 * time.Second)
	for did := 0; did < 800*seeds && time.Now().Before(end); {
		c, on, seed, e := rand.IntN(2), rand.IntN(2), rand.IntN(seeds), items[rand.IntN(16)]
		if len(e.lines) == 0 {
			continue
		}
		p.Use(e.w)
		foreseen = seed == 0
		acting, late := uint64(1), false
		if mode == 3 {
			if slow() {
				time.Sleep(300 * time.Microsecond)
				continue
			}
			ready := move(e)
			move(nil)
			if ready == 0 {
				spin(30000)
				continue
			}
		}
		did++
		q := fresh(e.mark)
		scrub()
		if mode == 3 {
			acting, late = move(e), slow()
		} else {
			set(2, e)
		}
		fence()
		spin(2000)
		flush(e.mark)
		flush(e.mark + 128)
		fence()
		spin(300)
		p.Run(on == 1, e.k[c], e.q, e.kept[seed])
		fence()
		spin(2000)
		t := reload(e.mark, q)
		if mode == 3 {
			late = slow() || late
			move(nil)
		} else {
			set(0, e)
		}
		if !late && acting > 0 {
			n[seed][on][c]++
			if float64(t) < cut {
				fast[seed][on][c]++
			}
		}
	}
	return
}

func main() {
	time.AfterFunc(150*time.Second, func() { os.Exit(9) })
	crand.Reader = source{crand.Reader}
	brand, _ := syscall.Sysctl("machdep.cpu.brand_string")
	mode := 2
	if strings.Contains(brand, "M2") {
		mode = 3
	}
	runtime.LockOSThread()
	pool = at(0, (512+66)<<14)
	scratch = pool + 256<<14
	f, _ := os.CreateTemp("", "u")
	os.Remove(f.Name())
	for range 16384 {
		f.Write(slices.Repeat([]byte{0x5a}, 16384))
	}
	f.Sync()
	file = f.Fd()
	defer f.Close()
	spin(300000000)

	var ticksOf [2][]uint64 // of hits and of misses
	for i := range 4000 {
		t := scratch + (66+r(256))<<14 + 1024 + r(104)*128
		q := fresh(t)
		flush(t)
		fence()
		spin(300)
		if i%2 == 0 {
			touch(t)
		}
		fence()
		spin(1000)
		ticksOf[i%2] = append(ticksOf[i%2], reload(t, q))
	}
	slices.Sort(ticksOf[0])
	slices.Sort(ticksOf[1])
	cut := max(float64(ticksOf[0][1000]+ticksOf[1][1000])/2, 2)
	fmt.Println("cpu", brand, runtime.Version(), fastp.Implementation(), "hit", ticksOf[0][1000], "miss", ticksOf[1][1000], "cut", cut)
	for range 200 {
		a := ticks()
		spin(6000)
		quick = min(quick, ticks()-a)
	}
	runtime.GOMAXPROCS(16)
	go helper()
	if mode == 3 {
		movers = max(1, min(6, runtime.NumCPU()-2))
	}
	for i := range movers {
		go mover(i)
	}

	digits, curves, seeds := len(os.Args) > 1 && os.Args[1] == "d", []int{521, 384}, 2
	if digits {
		keep, curves, seeds = ^uint64(0x8000800080008000), curves[:1], 1
	}
	for _, bits := range curves {
		for op := range 2 {
			p := fastp.NewMarked(bits, op == 1 && !digits)
			var items []*item
			var tries int
			if digits {
				op *= 2
				items, tries = findDigits(p, op == 2)
			} else {
				items, tries = find(p)
			}
			if len(items) < 16 {
				fmt.Println("too few words can be mapped")
				continue
			}
			old := p.Use(nil)
			var in [2][2]int
			for _, e := range items {
				for seed := range seeds {
					for c := range 2 {
						class.Store(int32(c))
						e.seen[c] = 0
						set(1, e)
						foreseen = seed == 0
						for range 150 {
							spin(rand.IntN(40000) + 1)
							p.Use(e.w)
							p.Run(true, e.k[c], e.q, e.kept[seed])
						}
						set(0, e)
						if e.seen[c] > 0 {
							in[seed][c]++
						}
					}
				}
			}
			fast, n := measure(p, items, seeds, mode, cut)
			fmt.Printf("go digits=%t b=%d o=%d tries=%d in=%v m=%d", digits, bits, op, tries, in, mode)
			for seed := range seeds {
				for on := range 2 {
					fmt.Printf(" | A%d d%d %d/%d %d/%d", seed, on, fast[seed][on][0], n[seed][on][0], fast[seed][on][1], n[seed][on][1])
				}
			}
			fmt.Println()
			p.Restore(old)
			for _, e := range items {
				syscall.Syscall(syscall.SYS_MUNMAP, e.mark&^16383, 16384, 0)
				if digits {
					syscall.Syscall(syscall.SYS_MUNMAP, e.work, 10<<14, 0)
				}
			}
		}
	}
}
