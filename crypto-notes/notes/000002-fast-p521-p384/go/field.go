package fastp

// A vec names n consecutive elements of a field's workspace.
type vec struct{ at, n int }

func (v vec) slice(from, to int) vec { return vec{v.at + from, to - from} }
func (v vec) elem(i int) vec         { return vec{v.at + i, 1} }

// A field is a workspace of elements modulo p, with arithmetic on runs of them. All methods but pick take time that
// depends on the vecs alone. A result may take the place of an operand, but not overlap it in part.
//
// Sums need not carry. An element has a weight: add adds the weights, mov keeps them, and all else gives 1. No weight
// may exceed maxWeight (TestWeights).
type field interface {
	mul(d, a, b vec) // d[i] = a[i]·b[i mod b.n], where b.n divides d.n
	sqr(d, a vec)
	add(d, a, b vec)
	sub(d, a, b vec)
	mov(d, a vec) // d[i] = a[i], or a[0] if a has one element
	set(i int, w words)
	get(i int) words // the residue below p
	// table returns the points (x[i], y[i]) as entries order[i], laid out for scan if secret and for pick if not. It
	// writes to t, a table of the same kind, unless that is nil.
	table(t []uint64, x, y vec, order []uint16, secret bool) []uint64
	// pick and scan set (x[i], y[i]) to the entry digits[i]>>1 of t, negated if digits[i] is odd. scan ignores mark,
	// and needs at least four digits, and a capacity that reaches seven beyond the last.
	pick(x, y vec, t []uint64, digits []uint16)
	scan(x, y vec, t []uint64, digits []uint16)
	clear()
}

// A field with lanes has forms of its own for the two chains of comb.go, with four multiplications a round. They take at
// least one turn. join may write to the element before xs and to the one behind ys.
type chains interface {
	double(state vec, n int)     // the state has to come from mul, sqr or double
	join(r, xs, ys, scratch vec) // 24 elements of scratch
}

// chainsOf (forms_*.go) returns a field's chains, or nil. It names the field's type, since to ask for an interface can
// call the runtime within the pin, which stores addresses and allocates (secrets.go; TestTraces). unnamed serves the
// portable fields, and the types that tests make.
func unnamed(f field) (own chains) {
	switch f.(type) {
	case field384, field521:
	default:
		own, _ = f.(chains)
	}
	return own
}

const maxWeight = 7

// apart is never called. A call of it in the text of a function widens the frame by the argument, at no cost in time.
//
// Multiplications spill secret words. Below such a frame these lie deeper than the frames of other functions
// (secrets.go). A function with such a call must not be inlined, or every caller's frame widens, beyond the depth that
// erasing clears. The size was chosen for the speed of signature verification.
//
//go:noinline
func apart([256]uint64) {}

// farther does the same for the inversion, with a wider frame than that of get, which hands it its input.
//
//go:noinline
func farther([384]uint64) {}

// The first elements of every workspace are constants.
var zero, one = vec{0, 1}, vec{1, 1}

// A frame hands out the elements of a workspace; what a function takes from its copy is free again on return.
type frame struct {
	field
	next int
}

// clear is never called. It hides the field's clear, so that a frame is not a field (see work.pick).
func (frame) clear(struct{}) {}

func (f *frame) take(n int) vec {
	if n >= 8 {
		f.next = (f.next + 7) &^ 7 // long runs start on a cache line of a field with lanes
	}
	f.next += n
	return vec{f.next - n, n}
}
