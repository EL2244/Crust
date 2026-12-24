//! Sorting the near places of parts into slots, and the tables of a slot. A count is held as the bits [count = k], one
//! entry for each k up to a cap.
use crate::gates;
use crate::gates::Bit;
use crate::gates::Gates;
use crate::gates::Side;
use crate::gates::Sizes;
use crate::gates::Top;
use crate::gates::mul;
use crate::gates::no;
use crate::gates::place;
use crate::gates::xor;
use crate::profile::Kind;
use crate::profile::Shape;

#[cfg(test)]
mod tests;

/// Places of a block.
const BLOCK: usize = 8;

/// The position of a block among the lanes. Its number has one digit for each level. The digit of the root comes
/// first, and then the others from the lowest level up.
fn position(shape: &Shape, block: usize) -> usize {
    let (levels, mut rest, mut out) = (shape.levels, block, 0);
    for i in 0..levels {
        out = out * shape.fans[i] + rest % shape.fans[i];
        rest /= shape.fans[i];
    }
    rest * (shape.places / BLOCK / shape.fans[levels]) + out
}

/// The lane of place n of part number a among count parts, in the vectors that sort takes.
pub fn lane(shape: &Shape, count: usize, n: usize, a: usize) -> usize {
    ((n % BLOCK) * (shape.places / BLOCK) + position(shape, n / BLOCK)) * count + a
}

/// The slots of some parts. Slot j of part a has lane j count + a.
pub struct Sorted<C: Gates> {
    /// The bits of the place, lowest first: those of iota and then those of h.
    pub place: Vec<C::Wire>,
    /// The payload.
    pub payload: Vec<C::Wire>,
    /// nu', which is 1 exactly in live slots.
    pub live: C::Wire,
    /// lambda, with 1 + ok in the first slot.
    pub lambda: C::Wire,
}

/// A run of lanes: a vector, its first lane and the count.
type Run<W> = (W, usize, usize);

/// Counts of some nodes. Entry k is run number start + k stride of the vector, for runs of outer lanes.
#[derive(Clone, Copy)]
struct Counts<W> {
    wire: W,
    outer: usize,
    start: usize,
    stride: usize,
    len: usize,
}

impl<W: Copy> Counts<W> {
    /// A whole vector.
    fn whole(wire: W, outer: usize, len: usize) -> Counts<W> {
        Counts { wire, outer, start: 0, stride: 1, len }
    }

    /// Child k of m, whose number is the first digit of the nodes.
    fn child(&self, m: usize, k: usize) -> Counts<W> {
        let (outer, start, stride) = (self.outer / m, self.start * m + k, self.stride * m);
        Counts { wire: self.wire, outer, start, stride, len: self.len }
    }

    /// The lanes of entry k from lane from on, or zeros.
    fn entry(&self, k: usize, from: usize, zeros: W) -> Run<W> {
        if k < self.len {
            (self.wire, (self.start + k * self.stride) * self.outer + from, self.outer - from)
        } else {
            (zeros, 0, self.outer - from)
        }
    }
}

fn lesser(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// The counts of the sums, up to a cap. The count with fewer entries stands on the left.
fn convolve<C: Gates>(c: &mut C, a: Counts<C::Wire>, b: Counts<C::Wire>, cap: usize) -> Counts<C::Wire> {
    if a.len <= b.len { sided(c, a, b, cap) } else { sided(c, b, a, cap) }
}

/// The same, with a on the left.
fn sided<C: Gates>(c: &mut C, a: Counts<C::Wire>, b: Counts<C::Wire>, cap: usize) -> Counts<C::Wire> {
    let (cols, step) = (lesser(cap, a.len + b.len - 2) + 1, b.stride as isize);
    let left = Side { wire: a.wire, start: a.start as isize, row: 0, step: a.stride as isize };
    let right = Side { wire: b.wire, start: b.start as isize, row: step, step: -step };
    let sizes = Sizes { outer: a.outer, rows: 1, cols, inner: lesser(a.len, cols) };
    Counts::whole(c.dot(left, right, sizes), a.outer, cols)
}

/// Run number i of a vector that is cut into runs of len lanes.
fn cut<C: Gates>(c: &mut C, w: C::Wire, i: usize, len: usize) -> Bit<C::Wire> {
    Bit::Is(c.concat(&[(w, i * len, len)]))
}

/// Vectors of len lanes, one after another.
fn join<C: Gates>(c: &mut C, list: &[Bit<C::Wire>], len: usize) -> C::Wire {
    let mut parts = Vec::with_capacity(list.len());
    for i in 0..list.len() {
        parts.push((gates::wire(c, list[i], len), 0, len));
    }
    c.concat(&parts)
}

/// The sums of the first 1, 2, ... vectors of a list.
fn sums<C: Gates>(c: &mut C, list: &[Bit<C::Wire>]) -> Vec<Bit<C::Wire>> {
    let (mut out, mut sum) = (Vec::with_capacity(list.len()), Bit::Zero);
    for i in 0..list.len() {
        sum = xor(c, &[sum, list[i]]);
        out.push(sum);
    }
    out
}

/// Adds entry k + step to each entry k that lacks the digit step.
fn lower<C: Gates>(c: &mut C, list: &mut [Bit<C::Wire>], step: usize) {
    for k in 0..list.len() - step {
        if k & step == 0 {
            list[k] = xor(c, &[list[k], list[k + step]]);
        }
    }
}

/// The bits [count = k] from the elementary symmetric forms. C(r, k) is odd exactly if r holds the digits of k.
fn hot<C: Gates>(c: &mut C, e: &[Bit<C::Wire>]) -> Vec<Bit<C::Wire>> {
    let (mut out, mut step) = (e.to_vec(), 1);
    while step < e.len() {
        lower(c, &mut out, step);
        step *= 2;
    }
    out
}

/// The bits [count > k] for k under the last entry, from the bits [count = k].
fn above<C: Gates>(c: &mut C, counts: &[Bit<C::Wire>]) -> Vec<Bit<C::Wire>> {
    let mut out = counts[1..].to_vec();
    for i in 1..out.len() {
        let k = out.len() - 1 - i;
        out[k] = xor(c, &[out[k], out[k + 1]]);
    }
    out
}

/// The pairs of entries whose numbers add to s.
fn pairs_at<W: Copy>(a: &[Bit<W>], b: &[Bit<W>], s: usize) -> Vec<(Bit<W>, Bit<W>)> {
    let mut out = Vec::new();
    for i in 0..a.len() {
        if i <= s && s - i < b.len() {
            out.push((a[i], b[s - i]));
        }
    }
    out
}

/// The symmetric forms of two lists joined.
fn both<C: Gates>(c: &mut C, a: &[Bit<C::Wire>], b: &[Bit<C::Wire>]) -> Vec<Bit<C::Wire>> {
    let mut out = Vec::new();
    for s in 0..a.len() + b.len() - 1 {
        out.push(place(c, &pairs_at(a, b, s), &[]));
    }
    out
}

/// The first count runs of a vector that is cut into runs of len lanes.
fn cuts<C: Gates>(c: &mut C, w: C::Wire, count: usize, len: usize) -> Vec<Bit<C::Wire>> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(cut(c, w, i, len));
    }
    out
}

/// Step 1: the counts of the blocks, entry by entry.
fn blocks<C: Gates>(c: &mut C, flags: C::Wire, lanes: usize, cap: usize) -> Vec<Bit<C::Wire>> {
    let (column, mut e) = (cuts(c, flags, BLOCK, lanes), vec![Bit::One]);
    let digits = gates::add(c, &[column], 4, Top::Joined).0;
    for r in 1..BLOCK + 1 {
        let i = r.ilog2() as usize;
        let next = mul(c, digits[i], e[r - (1 << i)]);
        e.push(next);
    }
    let mut out = hot(c, &e);
    out.truncate(cap + 1);
    out
}

/// The counts of the first 1, 2, ... children of some nodes.
fn prefixes<C: Gates>(c: &mut C, children: &[Counts<C::Wire>], caps: &[usize]) -> Vec<Counts<C::Wire>> {
    let mut out = vec![children[0]];
    for k in 1..children.len() {
        let next = convolve(c, out[k - 1], children[k], caps[k]);
        out.push(next);
    }
    out
}

/// The m children of some nodes.
fn children<W: Copy>(nodes: Counts<W>, m: usize) -> Vec<Counts<W>> {
    let mut out = Vec::with_capacity(m);
    for k in 0..m {
        out.push(nodes.child(m, k));
    }
    out
}

/// Lists of counts.
type Levels<W> = Vec<Vec<Counts<W>>>;

/// Step 2 under one child of the root. It gives the prefixes of each level, and the count of this child.
fn upward<C: Gates>(c: &mut C, shape: &Shape, blocks: Counts<C::Wire>) -> (Levels<C::Wire>, Counts<C::Wire>) {
    let (mut nodes, mut out) = (blocks, Vec::new());
    for i in 0..shape.levels {
        let m = shape.fans[i];
        let sums = prefixes(c, &children(nodes, m), &vec![shape.caps[i + 1]; m]);
        nodes = sums[m - 1];
        out.push(sums);
    }
    (out, nodes)
}

/// The offset of a child, from that of its node, which is zero if first is set, and the count before the child.
fn shifted<C: Gates>(
    c: &mut C,
    node: Counts<C::Wire>,
    before: Counts<C::Wire>,
    cap: usize,
    first: bool,
) -> Counts<C::Wire> {
    if first { before } else { convolve(c, node, before, cap) }
}

/// Appends entry e of each count.
fn entry_of_each<W: Copy>(out: &mut Vec<Run<W>>, counts: &[Counts<W>], e: usize, zeros: W) {
    for k in 0..counts.len() {
        out.push(counts[k].entry(e, 0, zeros));
    }
}

/// The first len entries of some counts, entry by entry.
fn entries<W: Copy>(counts: &[Counts<W>], len: usize, zeros: W) -> Vec<Run<W>> {
    let mut out = Vec::new();
    for e in 0..len {
        entry_of_each(&mut out, counts, e, zeros);
    }
    out
}

/// The offsets of the children of some nodes as one count, from the prefixes of these children.
fn spread<C: Gates>(
    c: &mut C,
    nodes: Counts<C::Wire>,
    sums: &[Counts<C::Wire>],
    cap: usize,
    first: bool,
    zeros: C::Wire,
) -> Counts<C::Wire> {
    let mut all = vec![nodes];
    for k in 1..sums.len() {
        all.push(shifted(c, nodes, sums[k - 1], cap, first));
    }
    let len = lesser(cap + 1, all[all.len() - 1].len);
    Counts::whole(c.concat(&entries(&all, len, zeros)), nodes.outer * sums.len(), len)
}

/// Step 3 under child root of the root, whose offset is start. It gives the offset of the next child, end, and then the
/// offsets level by level, down to the blocks.
fn downward<C: Gates>(
    c: &mut C,
    shape: &Shape,
    root: usize,
    (start, end): (Counts<C::Wire>, Counts<C::Wire>),
    sums: &[Vec<Counts<C::Wire>>],
    zeros: C::Wire,
) -> Vec<Counts<C::Wire>> {
    let (cap, mut here, mut out) = (lesser(shape.slots - 1, shape.prefixes[root]), start, vec![end]);
    for step in 0..shape.levels {
        here = spread(c, here, &sums[shape.levels - 1 - step], cap, root + step == 0, zeros);
        out.push(here);
    }
    out
}

/// The offsets of the blocks, child by child of the root.
fn lowest<W: Copy>(shape: &Shape, ends: &[Vec<Counts<W>>]) -> Vec<Counts<W>> {
    let mut out = Vec::with_capacity(ends.len());
    for root in 0..ends.len() {
        out.push(ends[root][shape.levels]);
    }
    out
}

/// Appends entry e of the offset of the next block, for the blocks under one child of the root. The block after the
/// last child of a node is the first block of the next node.
fn next_under<W: Copy>(out: &mut Vec<Run<W>>, shape: &Shape, ends: &[Counts<W>], e: usize, zeros: W) {
    for step in 0..shape.levels {
        let level = ends[shape.levels - step];
        out.push(level.entry(e, level.outer / shape.fans[step], zeros));
    }
    out.push(ends[0].entry(e, 0, zeros));
}

/// The same for all blocks.
fn next_of_all<W: Copy>(out: &mut Vec<Run<W>>, shape: &Shape, ends: &[Vec<Counts<W>>], e: usize, zeros: W) {
    for root in 0..ends.len() {
        next_under(out, shape, &ends[root], e, zeros);
    }
}

/// The offsets G_(b + 1), entry by entry.
fn next<W: Copy>(shape: &Shape, ends: &[Vec<Counts<W>>], zeros: W) -> Vec<Run<W>> {
    let mut out = Vec::new();
    for e in 0..shape.slots {
        next_of_all(&mut out, shape, ends, e, zeros);
    }
    out
}

/// Steps 2 and 3. It gives the total, the offsets G_b, and the sums G_b + G_(b + 1), with J entries each.
fn offsets<C: Gates>(
    c: &mut C,
    shape: &Shape,
    counts: Counts<C::Wire>,
) -> (Counts<C::Wire>, C::Wire, C::Wire) {
    let (wide, zeros) = (shape.fans[shape.levels], c.zeros(counts.outer));
    let (mut below, mut totals, mut ends) = (Vec::new(), Vec::new(), Vec::new());
    for root in 0..wide {
        let (sums, total) = upward(c, shape, counts.child(wide, root));
        below.push(sums);
        totals.push(total);
    }
    let (first, count) = (prefixes(c, &totals, &shape.prefixes), totals[0].outer);
    let mut start = Counts::whole(gates::wire(c, Bit::One, count), count, 1);
    for root in 0..wide {
        ends.push(downward(c, shape, root, (start, first[root]), &below[root], zeros));
        start = first[root];
    }
    let from = c.concat(&entries(&lowest(shape, &ends), shape.slots, zeros));
    let to = c.concat(&next(shape, &ends, zeros));
    (first[wide - 1], from, c.xor(from, to))
}

/// The runs (o, k) of inner lanes, for all o under outer.
fn runs<W: Copy>(w: W, outer: usize, m: usize, k: usize, inner: usize) -> Vec<Run<W>> {
    let mut out = Vec::with_capacity(outer);
    for o in 0..outer {
        out.push((w, (o * m + k) * inner, inner));
    }
    out
}

/// For lanes (outer, k, inner) with k under m: the sum over the k that hold the bits of mask.
fn fold<C: Gates>(c: &mut C, w: C::Wire, outer: usize, m: usize, mask: usize) -> C::Wire {
    let (inner, mut list) = (c.count(w) / (outer * m), Vec::new());
    for k in 0..m {
        if k & mask == mask {
            list.push(Bit::Is(c.concat(&runs(w, outer, m, k, inner))));
        }
    }
    let sum = xor(c, &list);
    gates::wire(c, sum, outer * inner)
}

/// The sum over the digits of the levels from number from on.
fn fold_from<C: Gates>(c: &mut C, shape: &Shape, mut w: C::Wire, from: usize) -> C::Wire {
    for later in from..shape.levels {
        w = fold(c, w, shape.slots, shape.fans[later], 0);
    }
    w
}

/// Appends the bits of the digit of level i.
fn level_bits<C: Gates>(c: &mut C, shape: &Shape, rest: C::Wire, i: usize, out: &mut Vec<C::Wire>) {
    for bit in 0..shape.fans[i].ilog2() {
        let w = fold(c, rest, shape.slots, shape.fans[i], 1 << bit);
        out.push(fold_from(c, shape, w, i + 1));
    }
}

/// The bits of the number of the block of each slot, lowest first.
fn block_bits<C: Gates>(c: &mut C, shape: &Shape, chosen: C::Wire) -> Vec<C::Wire> {
    let (wide, mut out) = (shape.fans[shape.levels], Vec::new());
    let (mut rest, mut roots) = (fold(c, chosen, shape.slots, wide, 0), chosen);
    for i in 0..shape.levels {
        level_bits(c, shape, rest, i, &mut out);
        if i + 1 < shape.levels {
            rest = fold(c, rest, shape.slots, shape.fans[i], 0);
        }
        roots = fold(c, roots, shape.slots * wide, shape.fans[i], 0);
    }
    for bit in 0..wide.next_power_of_two().ilog2() {
        out.push(fold(c, roots, shape.slots, wide, 1 << bit));
    }
    out
}

/// The pairs of entries of two lists, as far as both reach.
fn pairs<W: Copy>(a: &[Bit<W>], b: &[Bit<W>]) -> Vec<(Bit<W>, Bit<W>)> {
    let mut out = Vec::new();
    for i in 0..lesser(a.len(), b.len()) {
        out.push((a[i], b[i]));
    }
    out
}

/// The sum of the products of two lists, as far as both reach.
fn inner<C: Gates>(c: &mut C, a: &[Bit<C::Wire>], b: &[Bit<C::Wire>]) -> Bit<C::Wire> {
    place(c, &pairs(a, b), &[])
}

/// A list whose entries sum to nu, from all entries but the first.
fn fill<C: Gates>(c: &mut C, nu: Bit<C::Wire>, mut list: Vec<Bit<C::Wire>>) -> Vec<Bit<C::Wire>> {
    list[0] = nu;
    list[0] = xor(c, &list);
    list
}

/// The rank inside the group of four, and the first three flags of this group. first is the count of the first group.
#[allow(clippy::type_complexity)]
fn group<C: Gates>(
    c: &mut C,
    f: &[Bit<C::Wire>],
    rho: &[Bit<C::Wire>],
    first: &[Bit<C::Wire>],
    (low, high): (Bit<C::Wire>, Bit<C::Wire>),
) -> (Vec<Bit<C::Wire>>, Vec<Bit<C::Wire>>) {
    let (mut rank, mut g) = (vec![Bit::Zero], Vec::new());
    for r in 1..4 {
        let less = inner(c, first, &rho[r..]);
        let gap = xor(c, &[rho[r], less]);
        rank.push(place(c, &[(high, gap)], &[rho[r]]));
        g.push(place(c, &[(low, f[r - 1]), (high, f[r + 3])], &[]));
    }
    (rank, g)
}

/// The sums of two lists, where the second one may be shorter.
fn gaps<C: Gates>(c: &mut C, now: &[Bit<C::Wire>], before: &[Bit<C::Wire>]) -> Vec<Bit<C::Wire>> {
    let mut out = Vec::new();
    for r in 0..now.len() {
        let gap = if r < before.len() { xor(c, &[now[r], before[r]]) } else { now[r] };
        out.push(gap);
    }
    out
}

/// The one-hot vector of the place inside the group.
fn in_group<C: Gates>(
    c: &mut C,
    rank: &[Bit<C::Wire>],
    g: &[Bit<C::Wire>],
    nu: Bit<C::Wire>,
) -> Vec<Bit<C::Wire>> {
    let (mut e, mut before, mut last) = (vec![Bit::One], Vec::new(), Vec::new());
    for t in 0..3 {
        e = both(c, &e, &[Bit::One, g[t]]);
        let counts = hot(c, &e);
        let now = above(c, &counts);
        let gap = gaps(c, &now, &before);
        last.push(inner(c, rank, &gap));
        before = now;
    }
    let rest = xor(c, &[nu, last[0], last[1], last[2]]);
    last.push(rest);
    last
}

/// The vector on eight places, from the place inside the group and the bit high, which marks the second group.
fn halves<C: Gates>(c: &mut C, last: &[Bit<C::Wire>], high: Bit<C::Wire>) -> Vec<Bit<C::Wire>> {
    let mut upper = vec![Bit::Zero];
    for t in 1..4 {
        upper.push(mul(c, high, last[t]));
    }
    let upper = fill(c, high, upper);
    let mut out = gaps(c, last, &upper);
    out.extend_from_slice(&upper);
    out
}

/// Step 7: the one-hot vector of the flag with the rank rho among eight flags.
fn within<C: Gates>(
    c: &mut C,
    f: &[Bit<C::Wire>],
    rho: &[Bit<C::Wire>],
    nu: Bit<C::Wire>,
) -> Vec<Bit<C::Wire>> {
    let (a, b) =
        (both(c, &[Bit::One, f[0]], &[Bit::One, f[1]]), both(c, &[Bit::One, f[2]], &[Bit::One, f[3]]));
    let e = both(c, &a, &b);
    let first = hot(c, &e);
    let more = above(c, &first);
    let low = inner(c, rho, &more);
    let high = xor(c, &[nu, low]);
    let (rank, g) = group(c, f, rho, &first, (low, high));
    let rank = fill(c, nu, rank);
    let last = in_group(c, &rank, &g, nu);
    halves(c, &last, high)
}

/// Step 9: nu' and the mark of the lone point.
fn trim<C: Gates>(
    c: &mut C,
    kind: Kind,
    payload: &[Bit<C::Wire>],
    nu: Bit<C::Wire>,
    ok: Bit<C::Wire>,
) -> (Bit<C::Wire>, Bit<C::Wire>) {
    let mut factors = vec![ok];
    for i in 2..9 {
        factors.push(no(c, payload[i]));
    }
    let (zero, pair) = (gates::every(c, &factors), mul(c, payload[0], payload[1]));
    let (under, none) = (no(c, pair), xor(c, &[Bit::One, payload[0], payload[1], pair]));
    let lowest = mul(c, payload[payload.len() - 1], under);
    let (cut, mut lone) = (mul(c, zero, lowest), Bit::Zero);
    if kind == Kind::Low {
        let borrow = mul(c, payload[9], none);
        lone = mul(c, zero, borrow);
    }
    (xor(c, &[nu, cut, lone]), lone)
}

/// Step 5: the ranks inside the blocks. It also gives zeros on the lanes of all slots.
fn ranks<C: Gates>(
    c: &mut C,
    shape: &Shape,
    count: usize,
    counts: &[Bit<C::Wire>],
    from: C::Wire,
    nu: Bit<C::Wire>,
) -> (Vec<Bit<C::Wire>>, C::Wire) {
    let (slots, inner, cap) = (shape.slots, shape.places / BLOCK, shape.caps[0]);
    let (more, row) = (above(c, counts), inner as isize);
    let left = Side { wire: join(c, &more[1..], inner * count), start: 0, row, step: 1 };
    let right = Side { wire: from, start: 0, row, step: 1 };
    let all = c.dot(left, right, Sizes { outer: count, rows: cap - 1, cols: slots - 1, inner });
    let (zeros, mut rho) = (c.zeros(slots * count), vec![Bit::Zero]);
    for r in 1..cap {
        let first = (r - 1) * (slots - 1) * count;
        rho.push(Bit::Is(c.concat(&[(zeros, 0, r * count), (all, first, (slots - r) * count)])));
    }
    (fill(c, nu, rho), zeros)
}

/// The flags and then the bits of the payload, each on len lanes.
fn rows<W: Copy>(flags: W, payload: &[W], len: usize) -> Vec<Run<W>> {
    let mut out = vec![(flags, 0, len)];
    for i in 0..payload.len() {
        out.push((payload[i], 0, len));
    }
    out
}

/// Step 6: the flags and payloads of the block of each slot.
fn gather<C: Gates>(
    c: &mut C,
    shape: &Shape,
    count: usize,
    (flags, chosen): (C::Wire, C::Wire),
    payload: &[C::Wire],
) -> C::Wire {
    let inner = shape.places / BLOCK;
    let (all, row) = (rows(flags, payload, BLOCK * (inner * count)), inner as isize);
    let left = Side { wire: c.concat(&all), start: 0, row, step: 1 };
    let right = Side { wire: chosen, start: 0, row, step: 1 };
    c.dot(left, right, Sizes { outer: count, rows: BLOCK * all.len(), cols: shape.slots, inner })
}

/// The entries whose number holds a bit, and zeros.
fn with_bit<W: Copy>(one: &[Bit<W>], bit: usize) -> Vec<Bit<W>> {
    let mut out = Vec::new();
    for t in 0..BLOCK {
        let entry = if (t >> bit) & 1 == 1 { one[t] } else { Bit::Zero };
        out.push(entry);
    }
    out
}

/// Step 8: the bits of the place.
fn place_bits<C: Gates>(
    c: &mut C,
    shape: &Shape,
    each: usize,
    one: &[Bit<C::Wire>],
    chosen: C::Wire,
) -> Vec<C::Wire> {
    let mut out = Vec::new();
    for bit in 0..3 {
        let sum = xor(c, &with_bit(one, bit));
        out.push(gates::wire(c, sum, each));
    }
    out.extend_from_slice(&block_bits(c, shape, chosen));
    out
}

/// The size bits of the payload of each slot.
fn pick<C: Gates>(
    c: &mut C,
    each: usize,
    one: &[Bit<C::Wire>],
    got: C::Wire,
    size: usize,
) -> Vec<Bit<C::Wire>> {
    let left = Side { wire: join(c, one, each), start: 0, row: 0, step: 1 };
    let right = Side { wire: got, start: BLOCK as isize, row: BLOCK as isize, step: 1 };
    let last = c.dot(left, right, Sizes { outer: each, rows: 1, cols: size, inner: BLOCK });
    cuts(c, last, size, each)
}

/// lambda, from the mark of the lone point and 1 + ok.
fn marked<C: Gates>(
    c: &mut C,
    (lone, over): (Bit<C::Wire>, Bit<C::Wire>),
    zeros: C::Wire,
    count: usize,
    each: usize,
) -> Bit<C::Wire> {
    let over = gates::wire(c, over, count);
    let mark = Bit::Is(c.concat(&[(over, 0, count), (zeros, 0, each - count)]));
    xor(c, &[lone, mark])
}

/// Algorithm 4, on count parts of one kind.
pub fn sort<C: Gates>(c: &mut C, kind: Kind, count: usize, flags: C::Wire, payload: &[C::Wire]) -> Sorted<C> {
    let shape = kind.shape();
    let (slots, cap) = (shape.slots, shape.caps[0]);
    let (lanes, each) = (shape.places / BLOCK * count, slots * count);
    let counts = blocks(c, flags, lanes, cap);
    let joined = Counts::whole(join(c, &counts, lanes), lanes, cap + 1);
    let (total, from, gaps) = offsets(c, &shape, joined);
    let (entries, steps) = (cuts(c, total.wire, slots + 1, count), cuts(c, gaps, slots, lanes));
    let (filled, chosen) = (above(c, &entries), sums(c, &steps));
    let ok = xor(c, &[entries[0], filled[0]]);
    let (nu, chosen) = (Bit::Is(join(c, &filled, count)), join(c, &chosen, lanes));
    let (rho, zeros) = ranks(c, &shape, count, &counts, from, nu);
    let got = gather(c, &shape, count, (flags, chosen), payload);
    let f = cuts(c, got, BLOCK, each);
    let one = within(c, &f, &rho, nu);
    let place = place_bits(c, &shape, each, &one, chosen);
    let picked = pick(c, each, &one, got, payload.len());
    let (everywhere, over) = (join(c, &vec![ok; slots], count), no(c, ok));
    let (live, lone) = trim(c, kind, &picked, nu, Bit::Is(everywhere));
    let lambda = marked(c, (lone, over), zeros, count, each);
    let payload = gates::wires(c, &picked, each);
    Sorted { place, payload, live: gates::wire(c, live, each), lambda: gates::wire(c, lambda, each) }
}

/// Vectors as members of sums and products.
fn members<W: Copy>(list: &[W]) -> Vec<Bit<W>> {
    let mut out = Vec::with_capacity(list.len());
    for i in 0..list.len() {
        out.push(Bit::Is(list[i]));
    }
    out
}

/// The 34 entries of A and the 32 entries of B, from the 11 digits of n and nu'.
pub fn tables<C: Gates>(c: &mut C, n: &[C::Wire], live: C::Wire) -> (Vec<C::Wire>, Vec<C::Wire>) {
    let (lanes, root, digits) = (c.count(live), Bit::Is(live), members(n));
    let (low, mut high) = (gates::onehot(c, &digits[..5], Bit::One), gates::onehot(c, &digits[5..10], root));
    let top = mul(c, root, digits[10]);
    let odd = mul(c, top, digits[5]);
    let even = xor(c, &[top, odd]);
    (high[0], high[1]) = (xor(c, &[high[0], even]), xor(c, &[high[1], odd]));
    high.extend_from_slice(&[even, odd]);
    (gates::wires(c, &high, lanes), gates::wires(c, &low, lanes))
}
