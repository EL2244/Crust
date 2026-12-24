package main

import (
	"bytes"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"os"
	"strconv"
	"strings"
)

const (
	List = iota
	Echo
	Sum
	Hand
	Spread
	Tell
	Word
	Give
)

// Vec is a vector of N values of field F, or N raw bytes if F.M == 0.
type Vec struct {
	F Field
	N int
}

func raw(n int) Vec { return Vec{N: n} }
func vp(n int) Vec  { return Vec{FP, n} }
func vq(n int) Vec  { return Vec{FQ, n} }
func (v Vec) Len() int {
	if v.F.M == 0 {
		return v.N
	}
	return v.F.PackLen(v.N)
}
func formLen(f []Vec) int {
	n := 0
	for _, v := range f {
		n += v.Len()
	}
	return n
}

// split bytes into the vectors of a form
func unform(f []Vec, b []byte) [][]uint64 {
	out := make([][]uint64, len(f))
	for i, v := range f {
		l := v.Len()
		if v.F.M != 0 {
			x, ok := v.F.Unpack(b[:l], v.N)
			if !ok {
				fail("form: value out of range")
			}
			out[i] = x
		}
		b = b[l:]
	}
	return out
}
func cat(b ...[]byte) []byte { return bytes.Join(b, nil) }

type Fld struct {
	Route   int
	Name    []byte
	Senders []int
	Recv    func(s int) []int // Echo, Hand, Spread
	Form    func(s int) []Vec // entry; for Hand one piece; for Word s = -1
	Priv    func(j int) []Vec // Give: the piece of j
}

func same(v ...Vec) func(int) []Vec { return func(int) []Vec { return v } }
func others(set []int) func(int) []int {
	return func(s int) []int { return without(set, s) }
}
func without(set []int, s int) []int {
	var o []int
	for _, x := range set {
		if x != s {
			o = append(o, x)
		}
	}
	return o
}
func has(set []int, x int) bool {
	for _, y := range set {
		if x == y {
			return true
		}
	}
	return false
}
func seq(a, b int) []int {
	var o []int
	for i := a; i < b; i++ {
		o = append(o, i)
	}
	return o
}
func (f *Fld) entryLen(s int) int {
	if f.Route == Hand {
		return formLen(f.Form(s)) * len(f.Recv(s))
	}
	return formLen(f.Form(s))
}
func (f *Fld) tagged() bool { return f.Route == Echo || f.Route == Spread }

type failure struct {
	why  string
	list *ShareList // the list that failed Fit, if that was the test
}
type authFail struct{ place int }
type endSig struct{}

func fail(s string, a ...any) { panic(failure{why: fmt.Sprintf(s, a...)}) }

// Run holds what all know of a run.
type Run struct {
	kind   int
	idx    []int // index by place
	nOld   int   // places from nOld on are new parties of a resharing
	f      int
	sealed bool
	parts  [][]byte
}

func (r *Run) task() []byte { return enc(r.parts...) }
func (r *Run) batch() bool  { return r.kind == 2 || r.kind == 4 }
func (r *Run) num(p int) []byte {
	if p >= r.nOld {
		return u16(r.idx[p] + 128)
	}
	return u16(r.idx[p])
}
func (r *Run) part(p int) []byte {
	if r.kind == 3 {
		return r.num(p)
	}
	return r.num(p)[:1]
}
func (r *Run) pts(places []int) []int {
	o := make([]int, len(places))
	for i, p := range places {
		o[i] = r.idx[p]
	}
	return o
}

type Party struct {
	*Run
	me      int
	in, out chan []byte
	k, rk   map[int][]byte
	rid, th []byte
	replay  bool // run by the coordinator on disclosed secrets: no tags, inner messages
	online  bool // not wrapped
}

type Rep struct {
	ent  []map[int][]byte // List, Echo: entries by sender; Hand: pieces; Spread: symbols
	sum  [][][]uint64     // Sum
	word [][]byte         // Word, Give
}

const tagHash = 64 // bytes of the hash of an expected tag

func xorInto(a, b []byte) {
	for i := range a {
		a[i] ^= b[i]
	}
}

func (p *Party) tag(key, name []byte, i, j int, x []byte) []byte {
	return readN(PRF(key, "echo", name, p.part(i), p.part(j), p.th, x), 32)
}

func (p *Party) seal(inner []byte, G []int, last bool, th []byte, tagL, streamL string) ([]byte, []byte) {
	var out, hashes []byte
	sum := make([]byte, 48)
	for _, j := range without(G, p.me) {
		out = append(out, readN(PRF(p.k[j], tagL, p.num(p.me), p.num(j), th), 48)...)
		a := readN(PRF(p.k[j], tagL, p.num(j), p.num(p.me), th), 48)
		xorInto(sum, a)
		if last {
			hashes = append(hashes, readN(XOF("sealed tag hash", th, p.num(j), p.num(p.me), a), tagHash)...)
		}
	}
	body := append(make([]byte, 48), inner...)
	xorInto(body, readN(XOF(streamL, sum, th, p.num(p.me)), len(body)))
	return cat(out, hashes, body), sum
}

// Round sends the message of round rd and reads the reply. G is the set of places of the round.
func (p *Party) Round(rd int, flds []Fld, ent [][]byte, G []int, last bool) *Rep {
	var msg []byte
	for i := range flds {
		f := &flds[i]
		if !has(f.Senders, p.me) {
			continue
		}
		if len(ent[i]) != f.entryLen(p.me) {
			panic(fmt.Sprintf("round %d field %d: entry length %d, form %d", rd, i, len(ent[i]), f.entryLen(p.me)))
		}
		msg = append(msg, ent[i]...)
		if f.tagged() {
			for _, j := range f.Recv(p.me) {
				if p.replay {
					msg = append(msg, make([]byte, 32)...)
					continue
				}
				x := ent[i]
				if f.Route == Spread {
					v := f.Form(p.me)[0]
					vals, _ := v.F.Unpack(x, v.N)
					x = v.F.Pack(symbols(v.F, vals, p.f, p.idx[j]))
				}
				msg = append(msg, p.tag(p.k[j], f.Name, p.me, j, x)...)
			}
		}
	}
	wrapped := p.sealed && !p.online && !p.replay
	var wantSum []byte
	if wrapped && rd >= 3 {
		msg, wantSum = p.seal(msg, G, last, p.th, "view tag", "view stream")
	}
	p.out <- msg
	if last {
		return nil
	}
	rep, ok := <-p.in
	if !ok {
		fail("no reply")
	}
	if len(rep) == 0 && p.batch() && !p.online {
		panic(endSig{})
	}
	if wrapped && rd >= 3 && p.batch() && len(rep) == 48*(len(G)-1) { // handed tags
		for n, j := range without(G, p.me) {
			if !bytes.Equal(rep[48*n:48*n+48], readN(PRF(p.k[j], "view tag", p.num(j), p.num(p.me), p.th), 48)) {
				panic(authFail{j})
			}
		}
		fail("round %d: all handed tags match", rd)
	}
	return p.read(rd, flds, ent, G, rep, wrapped, wantSum)
}

func (p *Party) read(rd int, flds []Fld, ent [][]byte, G []int, rep []byte, wrapped bool, wantSum []byte) *Rep {
	var list []byte
	if len(rep) < 4 {
		fail("round %d: reply too short", rd)
	}
	cl := int(binary.LittleEndian.Uint32(rep))
	if len(rep) < 4+cl {
		fail("round %d: reply too short", rd)
	}
	if wrapped {
		if p.kind == 3 {
			G = seq(0, len(p.idx))
		}
		n := 64 * len(G)
		if len(rep) < 4+cl+n+len(wantSum) {
			fail("round %d: reply too short", rd)
		}
		list = rep[len(rep)-n:]
		rep = rep[:len(rep)-n]
		pos := 0
		for i, g := range G {
			if g == p.me {
				pos = i
			}
		}
		if !bytes.Equal(list[64*pos:64*pos+64], readN(XOF("private", rep[4+cl:]), 64)) {
			fail("round %d: own hash of the private part", rd)
		}
		sum := rep[len(rep)-len(wantSum):]
		rep = rep[:len(rep)-len(wantSum)]
		if !bytes.Equal(sum, wantSum) {
			fail("round %d: sum of view tags", rd)
		}
	}
	common, priv := rep[4:4+cl], rep[4+cl:]
	c := common
	take := func(b *[]byte, n int) []byte {
		if len(*b) < n {
			fail("round %d: reply too short", rd)
		}
		x := (*b)[:n]
		*b = (*b)[n:]
		return x
	}
	R := &Rep{ent: make([]map[int][]byte, len(flds)), sum: make([][][]uint64, len(flds)), word: make([][]byte, len(flds))}
	bad := -1
	for i := range flds {
		f := &flds[i]
		R.ent[i] = map[int][]byte{}
		switch f.Route {
		case List, Echo:
			for _, s := range f.Senders {
				R.ent[i][s] = take(&c, f.entryLen(s))
				unform(f.Form(s), R.ent[i][s])
				if s == p.me && !p.replay && !bytes.Equal(R.ent[i][s], ent[i]) {
					fail("round %d: Own", rd)
				}
			}
		case Sum:
			fm := f.Form(f.Senders[0])
			R.sum[i] = unform(fm, take(&c, formLen(fm)))
		case Word:
			R.word[i] = take(&c, formLen(f.Form(-1)))
			unform(f.Form(-1), R.word[i])
		}
		switch f.Route {
		case Echo, Hand, Spread:
			for _, s := range f.Senders {
				if !has(f.Recv(s), p.me) {
					continue
				}
				if f.Route == Hand {
					R.ent[i][s] = take(&priv, formLen(f.Form(s)))
					unform(f.Form(s), R.ent[i][s])
					continue
				}
				if f.Route == Spread {
					v := f.Form(s)[0]
					v.N = (v.N + p.f) / (p.f + 1)
					R.ent[i][s] = take(&priv, v.Len())
					unform([]Vec{v}, R.ent[i][s])
				}
				t := take(&priv, 32)
				if !p.replay && !bytes.Equal(t, p.tag(p.k[s], f.Name, s, p.me, R.ent[i][s])) && (bad < 0 || s < bad) {
					bad = s
				}
			}
		case Give:
			R.word[i] = take(&priv, formLen(f.Priv(p.me)))
			unform(f.Priv(p.me), R.word[i])
		}
	}
	if len(c) != 0 || len(priv) != 0 {
		fail("round %d: reply too long (%d, %d)", rd, len(c), len(priv))
	}
	if bad >= 0 {
		panic(authFail{bad})
	}
	if rd == 1 && !p.online {
		parts := append([][]byte{}, p.parts...)
		for _, s := range flds[0].Senders {
			parts = append(parts, R.ent[0][s])
		}
		p.rid = Hash("rid", parts...)
		p.th = p.rid
	}
	if wrapped {
		p.th = Hash("view", p.th, common, list)
	} else {
		p.th = Hash("view", p.th, common)
	}
	return R
}

// ---------- vectors and the comparison ----------
type pin struct {
	n int
	h string
}

var pins map[string]map[int]pin
var pinOrder []string
var met = map[string]bool{}
var noPins = false  // set for runs whose messages no file pins
var metered = false // the hash of each run is formed all the same
var lastMeter *sha3.SHAKE
var extra map[string][]string

func loadPins(path string) {
	pins, extra, pinOrder = map[string]map[int]pin{}, map[string][]string{}, nil
	b, err := os.ReadFile(path)
	if err != nil {
		panic(err)
	}
	for _, l := range strings.Split(string(b), "\n") {
		k, v, ok := strings.Cut(l, " = ")
		if !ok || strings.HasPrefix(l, "#") {
			continue
		}
		if !strings.Contains(k, " step ") {
			extra[k] = append(extra[k], v)
			continue
		}
		m := map[int]pin{}
		for _, e := range strings.Fields(v) {
			x := strings.Split(e, ":")
			a, _ := strconv.Atoi(x[0])
			n, _ := strconv.Atoi(x[1])
			m[a] = pin{n, x[2]}
		}
		pins[k] = m
		pinOrder = append(pinOrder, k)
	}
}

type Net struct {
	name     string
	run      int
	mach     []int
	toP      []chan []byte
	fromP    []chan []byte
	step     int
	places   int         // the places of the round
	lastTo   map[int]int // place -> the last step with a message to it
	bad, ok  int
	seen     map[string]int
	tamper   func(step, place int, b []byte) []byte
	firstBad string
	quiet    bool
	phase    int
	meter    *sha3.SHAKE
	live     []int // the places that run, in the order of their start
}

func newNet(name string, mach []int) *Net {
	n := &Net{name: name, mach: mach, seen: map[string]int{}, lastTo: map[int]int{}, meter: sha3.NewSHAKE256(), phase: 1}
	for i, s := range map[int]string{0: "keygen", 2: "online", 3: "reshare"} {
		if strings.HasSuffix(name, s) {
			n.phase = i
		}
	}
	for range mach {
		n.toP = append(n.toP, make(chan []byte, 1))
		n.fromP = append(n.fromP, make(chan []byte, 1))
	}
	return n
}
func (n *Net) check(dir string, place int, b []byte) {
	if noPins && !metered {
		return
	}
	key := fmt.Sprintf("%s run %d step %d %s", n.name, n.run, n.step, dir)
	m := n.mach[place]
	n.seen[key]++
	met[key] = true
	way := 0
	if dir == "up" {
		way = 1
	}
	n.meter.Write(cat(u8(n.phase), u8(way), u64(uint64(n.step)), u64(uint64(m)), u64(uint64(len(b))), b))
	if verbose {
		fmt.Printf("  %s %d:%d:%x\n", key, m, len(b), shake256(b, 8))
	}
	if noPins {
		return
	}
	w, ok := pins[key][m]
	if ok && w.n == len(b) && w.h == hex.EncodeToString(shake256(b, 8)) {
		n.ok++
		return
	}
	n.bad++
	if n.firstBad == "" {
		n.firstBad = fmt.Sprintf("%s machine %d", key, m)
	}
	if n.bad <= 6 {
		fmt.Printf("MISMATCH %s machine %d: length %d, pinned %d (%v)\n", key, m, len(b), w.n, ok)
	}
}
func (n *Net) down(place int, b []byte) {
	n.check("down", place, b)
	if r := refusal; r != nil && r.run == n.name && r.step == n.step && r.machine == n.mach[place] {
		r.play(n, place, b)
	}
	if e := ending; e != nil && e.run == n.name && e.step == n.step && e.machine == n.mach[place] {
		e.play(n, place, b)
		panic(stopRun{})
	}
	n.lastTo[place] = n.step
	n.toP[place] <- b
}

// take gives a message as it arrives; the caller pins it
func (n *Net) take(place int) ([]byte, bool) {
	b, ok := <-n.fromP[place]
	if !ok {
		return nil, false
	}
	if n.tamper != nil {
		b = n.tamper(n.step, place, b)
	}
	return b, true
}

// report: every pinned line of this run must have been met in full
func (n *Net) report() bool {
	if lastMeter = n.meter; noPins {
		return true
	}
	miss := 0
	for _, k := range pinOrder {
		if strings.HasPrefix(k, fmt.Sprintf("%s run %d ", n.name, n.run)) && n.seen[k] != len(pins[k]) {
			miss++
			if miss <= 2 {
				fmt.Printf("  line not met in full: %s (%d of %d)\n", k, n.seen[k], len(pins[k]))
			}
		}
	}
	pass := n.bad == 0 && miss == 0 && n.ok > 0
	note(fmt.Sprintf("%s run %d", n.name, n.run), pass, fmt.Sprintf("equal %d, different %d, lines not met %d %s", n.ok, n.bad, miss, n.firstBad))
	same32(n.name+" transcript", readN(n.meter, 32))
	return pass
}

// ---------- coordinator ----------
type Coord struct {
	*Run
	net     *Net
	rid, th []byte
	online  bool
	rd      int
	sums    map[int][]byte
	add     [][]uint64 // helped Moulin: the coordinator's own share of the next Sum
	// kept for a replay
	flds    map[int][]Fld
	gotMsg  map[int]map[int][]byte // round -> place -> inner message without tags
	sentRep map[int]map[int][]byte // round -> place -> inner reply
}

type Msgs struct {
	ent  []map[int][]byte
	tags []map[int][]byte
}

func newCoord(r *Run, n *Net) *Coord {
	return &Coord{Run: r, net: n, flds: map[int][]Fld{}, gotMsg: map[int]map[int][]byte{}, sentRep: map[int]map[int][]byte{}}
}
func (c *Coord) open(first []byte, to []int) {
	c.net.step = 0
	for _, p := range to {
		c.net.down(p, first)
	}
}

// a complaint is one byte that names another party of the task's set
func (c *Coord) complaint(p int, b []byte) bool {
	return c.batch() && len(b) == 1 && int(b[0]) != c.idx[p] && has(c.idx, int(b[0]))
}

// collect is the first half of Algorithm 9
func (c *Coord) collect(G []int, F *Findings) map[int][]byte {
	raws := map[int][]byte{}
	for _, p := range G {
		b, ok := c.net.take(p)
		switch {
		case !ok:
			F.silent = append(F.silent, c.idx[p])
		case c.complaint(p, b):
			F.disputes = append(F.disputes, [2]int{c.idx[p], int(b[0])})
		default:
			c.net.check("up", p, b)
			raws[p] = b
		}
	}
	return raws
}

// afterLast takes complaints on a last reply
func (c *Coord) afterLast(G []int) {
	F := &Findings{}
	for _, p := range G {
		if b, ok := c.net.take(p); ok && c.complaint(p, b) {
			F.disputes = append(F.disputes, [2]int{c.idx[p], int(b[0])})
		}
	}
	if F.any() {
		panic(F)
	}
}

// unseal opens the messages of a wrapped round; it leaves out those that do not open
func (c *Coord) unseal(raws map[int][]byte, G []int, last func(int) bool, th []byte, streamL string, F *Findings) map[int][]byte {
	for _, i := range G {
		need := 48 * len(G)
		if last(i) {
			need += tagHash * (len(G) - 1)
		}
		if b, ok := raws[i]; ok && len(b) < need {
			F.named = append(F.named, c.idx[i])
		}
	}
	if F.any() {
		panic(F)
	}
	c.sums = map[int][]byte{}
	tags := map[[2]int][]byte{}
	for _, j := range G {
		c.sums[j] = make([]byte, 48)
	}
	for _, i := range G {
		for n, j := range without(G, i) {
			tags[[2]int{i, j}] = raws[i][48*n : 48*n+48]
			xorInto(c.sums[j], tags[[2]int{i, j}])
		}
	}
	out := map[int][]byte{}
	var hand []int
	for _, i := range G {
		b := raws[i][48*(len(G)-1):]
		hashes := b
		if last(i) {
			b = b[tagHash*(len(G)-1):]
		}
		b = append([]byte{}, b...)
		xorInto(b, readN(XOF(streamL, c.sums[i], th, c.num(i)), len(b)))
		switch {
		case bytes.Equal(b[:48], make([]byte, 48)):
			out[i] = b[48:]
		case !c.batch():
			fail("zero bytes of place %d", i)
		case !last(i):
			hand = append(hand, i)
		default:
			before := len(F.disputes)
			for n, j := range without(G, i) {
				if !bytes.Equal(hashes[tagHash*n:tagHash*(n+1)], readN(XOF("sealed tag hash", th, c.num(j), c.num(i), tags[[2]int{j, i}]), tagHash)) {
					F.disputes = append(F.disputes, [2]int{c.idx[i], c.idx[j]})
				}
			}
			if len(F.disputes) == before {
				F.named = append(F.named, c.idx[i])
			}
		}
	}
	if hand != nil {
		c.net.step++
	}
	for _, i := range hand {
		var t []byte
		for _, j := range without(G, i) {
			t = append(t, tags[[2]int{j, i}]...)
		}
		c.net.down(i, t)
	}
	for _, i := range hand {
		b, ok := c.net.take(i)
		if ok {
			c.net.check("up", i, b)
		}
		switch {
		case !ok:
			F.silent = append(F.silent, c.idx[i])
		case c.complaint(i, b):
			F.disputes = append(F.disputes, [2]int{c.idx[i], int(b[0])})
		default:
			F.named = append(F.named, c.idx[i])
		}
	}
	return out
}

func parseMsg(flds []Fld, s int, b []byte, M *Msgs) []byte {
	var bare []byte
	for i := range flds {
		f := &flds[i]
		if !has(f.Senders, s) {
			continue
		}
		n := f.entryLen(s)
		if len(b) < n {
			fail("message of place %d too short", s)
		}
		if M != nil {
			M.ent[i][s] = b[:n]
		}
		bare = append(bare, b[:n]...)
		if f.Route == Hand {
			l := formLen(f.Form(s))
			for k := range f.Recv(s) {
				unform(f.Form(s), b[k*l:(k+1)*l])
			}
		} else {
			unform(f.Form(s), b[:n])
		}
		b = b[n:]
		if f.tagged() {
			n = 32 * len(f.Recv(s))
			if len(b) < n {
				fail("message of place %d too short", s)
			}
			if M != nil {
				M.tags[i][s] = b[:n]
			}
			b = b[n:]
		}
	}
	if len(b) != 0 {
		fail("message of place %d too long", s)
	}
	return bare
}

func never(int) bool { return false }

func (c *Coord) Recv(rd int, flds []Fld, G []int, last func(int) bool) *Msgs {
	c.net.step, c.rd = rd-1, rd
	F := &Findings{}
	raws := c.collect(G, F)
	c.sums = map[int][]byte{}
	if c.sealed && !c.online && rd >= 3 {
		raws = c.unseal(raws, G, last, c.th, "view stream", F)
	}
	M := &Msgs{}
	for range flds {
		M.ent = append(M.ent, map[int][]byte{})
		M.tags = append(M.tags, map[int][]byte{})
	}
	c.gotMsg[rd] = map[int][]byte{}
	c.flds[rd] = flds
	for _, p := range G {
		if b, ok := raws[p]; ok && refused(func() { c.gotMsg[rd][p] = parseMsg(flds, p, b, M) }) != "" {
			F.named = append(F.named, c.idx[p])
		}
	}
	if F.any() {
		panic(F)
	}
	if rd == 1 && !c.online {
		parts := append([][]byte{}, c.parts...)
		for _, s := range flds[0].Senders {
			parts = append(parts, M.ent[0][s])
		}
		c.rid = Hash("rid", parts...)
		c.th = c.rid
	}
	return M
}

func (M *Msgs) sum(f *Fld, i int) [][]uint64 {
	fm := f.Form(f.Senders[0])
	var acc [][]uint64
	for _, s := range f.Senders {
		v := unform(fm, M.ent[i][s])
		if acc == nil {
			acc = v
			continue
		}
		for a := range v {
			for k := range v[a] {
				acc[a][k] = fm[a].F.Add(acc[a][k], v[a][k])
			}
		}
	}
	return acc
}

// Send forms the replies. own[i] is the Word of field i, give[i][j] the piece of a Give.
func (c *Coord) Send(rd int, flds []Fld, M *Msgs, G, to []int, own map[int][]byte, give map[int]map[int][]byte) {
	c.net.step, c.net.places = rd, len(G)
	var common []byte
	priv := map[int][]byte{}
	for i := range flds {
		f := &flds[i]
		switch f.Route {
		case List, Echo:
			for _, s := range f.Senders {
				common = append(common, M.ent[i][s]...)
			}
		case Sum:
			fm := f.Form(f.Senders[0])
			for a, v := range c.total(M, f, i) {
				common = append(common, fm[a].F.Pack(v)...)
			}
		case Word:
			common = append(common, own[i]...)
		case Give:
			for _, j := range G {
				priv[j] = append(priv[j], give[i][j]...)
			}
		}
		if f.Route == Echo || f.Route == Hand || f.Route == Spread {
			for _, s := range f.Senders {
				var vals []uint64
				var v Vec
				if f.Route == Spread {
					v = f.Form(s)[0]
					vals, _ = v.F.Unpack(M.ent[i][s], v.N)
				}
				for n, j := range f.Recv(s) {
					if f.Route == Hand {
						l := formLen(f.Form(s))
						priv[j] = append(priv[j], M.ent[i][s][n*l:(n+1)*l]...)
						continue
					}
					if f.Route == Spread {
						priv[j] = append(priv[j], v.F.Pack(symbols(v.F, vals, c.f, c.idx[j]))...)
					}
					priv[j] = append(priv[j], M.tags[i][s][32*n:32*n+32]...)
				}
			}
		}
	}
	wrapped := c.sealed && !c.online
	var list []byte
	if wrapped {
		if c.kind == 3 {
			G = seq(0, len(c.idx))
		}
		for _, j := range G {
			list = append(list, readN(XOF("private", cat(priv[j], c.sums[j])), 64)...)
		}
		c.th = Hash("view", c.th, common, list)
	} else {
		c.th = Hash("view", c.th, common)
	}
	c.sentRep[rd] = map[int][]byte{}
	for _, j := range to {
		inner := cat(u32(len(common)), common, priv[j])
		c.sentRep[rd][j] = inner
		if wrapped {
			inner = cat(inner, c.sums[j], list)
		}
		c.net.down(j, inner)
	}
}

// rows of vector a of the entries of a field, by sender
func rowsOf(ent map[int][]byte, f *Fld, places []int, a int) [][]uint64 {
	var o [][]uint64
	for _, s := range places {
		o = append(o, unform(f.Form(s), ent[s])[a])
	}
	return o
}

// start runs a party; onEnd forms the disclosure
func start(p *Party, n *Net, place int, body func(), onEnd func() []byte) chan struct{} {
	p.in, p.out = n.toP[place], n.fromP[place]
	n.live = append(n.live, place)
	done := make(chan struct{})
	go func() {
		defer close(done)
		defer close(p.out)
		defer func() {
			switch e := recover().(type) {
			case nil:
				ended.Store(place, n.name)
			case failure:
				if stopped.Store(place, e.why); e.why != "no reply" && !n.quiet {
					fmt.Printf("  %s place %d stops: %s\n", n.name, place, e.why)
				}
			case authFail:
				fmt.Printf("  %s place %d: a tag of place %d is false\n", n.name, place, e.place)
				if p.batch() {
					p.out <- []byte{byte(p.idx[e.place])}
				}
			case endSig:
				if onEnd != nil {
					if d := onEnd(); d != nil {
						p.out <- d
					}
				}
			default:
				panic(e)
			}
		}()
		body()
	}()
	return done
}

// guard runs the coordinator and then closes the channels
func guard(n *Net, done []chan struct{}, body func()) {
	func() {
		defer func() {
			switch e := recover().(type) {
			case nil, stopRun:
			case failure:
				fmt.Printf("  %s coordinator stops: %s\n", n.name, e.why)
			case *Findings:
				fmt.Printf("  %s coordinator stops: %v\n", n.name, e)
			default:
				panic(e)
			}
		}()
		body()
	}()
	if ending != nil {
		ending.late(n)
	}
	for i := range n.toP {
		close(n.toP[i])
	}
	for k, d := range done {
		i := n.live[k]
		for range n.fromP[i] {
			if !n.quiet {
				fmt.Printf("  %s place %d sent a message that nobody read\n", n.name, i)
			}
		}
		<-d
	}
}
