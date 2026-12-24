//! The check ring Lambda of each ring of values, and Lambda tensor the ring of points, whose elements have one lane for
//! each coordinate of a point.
use crate::base::Base;
use crate::base::Bit;
use crate::base::Held;
use crate::base::Planes;
use crate::base::Q;
use crate::base::Small;
use crate::base::Wide;
use crate::base::mask;
use crate::points::Element;
use crate::poly;
use crate::poly::Poly;
use crate::poly::Word;
use crate::poly::eight;
use crate::poly::eight::Eight;
use crate::poly::eight::Lanes;
use crate::poly::eight::Long;
use crate::poly::eight::Room;
use mldsa::keccak::Stream;
use mldsa::ring;
use seed_engine::fq;
use seed_engine::fq::F;
use seed_engine::k;
use seed_engine::k::K;
use zeroize::Zeroize;

macro_rules! kind {
    ($name:ident, $($bound:tt)+) => {
        pub(crate) trait $name: $($bound)+ {}
        impl<X: $($bound)+> $name for X {}
    };
}

kind!(Single, Copy + Zeroize);
kind!(Tensor, Copy + Zeroize);
kind!(Summed, Zeroize);
kind!(Grouped, Zeroize);
kind!(Turned, Zeroize);

/// Arithmetic of the check. A group holds the points of up to degree lanes, and stands for the element of the tensor
/// product whose coefficient t is the point in lane t.
pub(crate) trait Check: Held {
    /// An element of Lambda.
    type L: Single;
    /// An element of the tensor product.
    type T: Tensor;
    /// A sum of products lane by lane, before its reduction.
    type Sum: Summed;
    type Group: Grouped;
    /// A group times 1, z, ..., z^7.
    type Turns: Turned;
    /// Scratch memory.
    type Room;
    const ZERO: Self::L;
    const NONE: Self::T;

    fn room() -> Self::Room;
    fn plus(a: &Self::L, b: &Self::L) -> Self::L;
    fn times(a: &Self::L, b: &Self::L) -> Self::L;
    /// Adds a times the value s, which may be secret.
    fn add_value(to: &mut Self::L, a: &Self::L, s: u64);
    /// 1 / a for a public unit.
    fn invert(a: &Self::L) -> Self::L;
    fn draw_one(s: &mut Stream) -> Self::L;
    /// Node m, under 16.
    fn node(m: usize) -> Self::L;
    /// Whether a public element meets one of the nodes 0 to 15 in the residue field.
    fn is_node(a: &Self::L) -> bool;
    /// The coefficients from lane at on of a plane, and back.
    fn read(plane: &[Self::Word], at: usize) -> Self::L;
    fn write(plane: &mut [Self::Word], at: usize, a: &Self::L);
    /// The images of the powers of z, one in each lane.
    fn powers() -> Self::T;
    fn lane(a: &Self::T, c: usize) -> Self::L;
    fn set_lane(to: &mut Self::T, c: usize, a: &Self::L);
    fn add_to(to: &mut Self::T, a: &Self::T);
    /// a times x^t, for a public t under the degree.
    fn shift(a: &Self::T, t: usize) -> Self::T;
    fn sum() -> Self::Sum;
    /// Adds a b, lane by lane.
    fn add_lanewise(to: &mut Self::Sum, a: &Self::T, b: &Self::T, room: &mut Self::Room);
    /// Adds a b, for a in all lanes.
    fn add_scaled_by(to: &mut Self::Sum, a: &Self::L, b: &Self::T, room: &mut Self::Room);
    /// The element, and zero in the sum.
    fn take(from: &mut Self::Sum) -> Self::T;
    /// The sum of all lanes, and zero in the sum.
    fn total(from: &mut Self::Sum) -> Self::L;
    /// Adds a tensor the point.
    fn add_outer(to: &mut Self::T, a: &Self::L, point: &Element);
    /// Lane from + i of the planes at coefficient first + step i, for i under count, in a group of width lanes.
    fn group(
        x: &Planes<Self>,
        from: usize,
        count: usize,
        first: usize,
        step: usize,
        width: usize,
    ) -> Self::Group;
    fn whole(x: &Self::Group) -> Self::T;
    fn point(x: &Self::Group, t: usize) -> Element;
    fn turns(x: &Self::Group) -> Self::Turns;
    /// The products of the points, lane by lane.
    fn product(x: &Self::Group, y: &Self::Turns, out: &mut Self::Group);
    /// Adds a times the group.
    fn add_group(to: &mut Self::Sum, a: &Self::L, x: &Self::Group, room: &mut Self::Room);
    /// The turns of a run of period lanes, followed by minus itself.
    fn run(x: &Planes<Self>, from: usize, period: usize) -> Self::Turns;
    /// Adds the run from lane i on, times a point.
    fn add_run(to: &mut Self::T, run: &Self::Turns, i: usize, period: usize, point: &Element);
    /// The run from lane i on.
    fn run_at(run: &Self::Turns, i: usize, period: usize) -> Self::T;
}

/// All ones if the low bit is set.
fn all(bit: u64) -> u64 {
    core::hint::black_box(0u64.wrapping_sub(bit & 1))
}

fn and(a: &K, m: u64) -> K {
    K([a.0[0] & m, a.0[1] & m, a.0[2] & m, a.0[3] & m])
}

/// z times eight planes.
fn double_bits<const N: usize>(x: &[[u64; N]; 8]) -> [[u64; N]; 8] {
    let mut out = [x[7], x[0], x[1], x[2], x[3], x[4], x[5], x[6]];
    for i in 0..N {
        out[1][i] ^= x[7][i];
        out[3][i] ^= x[7][i];
        out[4][i] ^= x[7][i];
    }
    out
}

/// The period bits from bit i on.
fn window(x: &[u64; 9], i: usize, period: usize) -> K {
    let (mut out, w, s) = ([0; 4], i / 64, i % 64);
    for k in 0..period / 64 {
        out[k] = x[w + k] >> s | (x[w + k + 1] << 1) << (63 - s);
    }
    K(out)
}

/// Lane from + i of a plane at bit first + step i, for i under count.
fn spaced(plane: &[u64], from: usize, count: usize, first: usize, step: usize) -> K {
    let mut out = [0; 4];
    if step == 1 {
        Bit::add_lanes(&mut out, first, plane, from, count);
    }
    for i in 0..if step == 1 { 0 } else { count } {
        Bit::put(&mut out, first + step * i, Bit::get(plane, from + i));
    }
    K(out)
}

/// Adds x and y, plane by plane.
#[inline(always)]
fn add_and(out: &mut [K; 8], x: &K, y: &[[u64; 9]; 8]) {
    for d in 0..8 {
        out[d] = out[d].plus(&K([x.0[0] & y[d][0], x.0[1] & y[d][1], x.0[2] & y[d][2], x.0[3] & y[d][3]]));
    }
}

/// Adds the windows of eight planes under a mask.
#[inline(always)]
fn add_windows(to: &mut [K; 8], x: &[[u64; 9]; 8], i: usize, period: usize, m: u64) {
    for d in 0..8 {
        to[d] = to[d].plus(&and(&window(&x[d], i, period), m));
    }
}

impl Check for Bit {
    type L = K;
    type T = [K; 8];
    type Sum = [k::Wide; 8];
    type Group = [K; 8];
    type Turns = [[[u64; 9]; 8]; 8];
    type Room = ();
    const ZERO: K = K::ZERO;
    const NONE: [K; 8] = [K::ZERO; 8];

    fn room() {}

    fn plus(a: &K, b: &K) -> K {
        a.plus(b)
    }

    fn times(a: &K, b: &K) -> K {
        a.times(b)
    }

    fn add_value(to: &mut K, a: &K, s: u64) {
        *to = to.plus(&and(a, all(s)));
    }

    fn invert(a: &K) -> K {
        a.inverse()
    }

    fn draw_one(s: &mut Stream) -> K {
        K::draw(s)
    }

    fn node(m: usize) -> K {
        K::node(m)
    }

    fn is_node(a: &K) -> bool {
        a.0[0] < 16 && a.0[1] | a.0[2] | a.0[3] == 0
    }

    fn read(plane: &[u64], at: usize) -> K {
        let mut out = K::ZERO;
        Bit::add_lanes(&mut out.0, 0, plane, at, 256);
        out
    }

    fn write(plane: &mut [u64], at: usize, a: &K) {
        Bit::add_lanes(plane, at, &a.0, 0, 256);
    }

    fn powers() -> [K; 8] {
        K::powers(seed_engine::small::Small::of(16))
    }

    fn lane(a: &[K; 8], c: usize) -> K {
        a[c]
    }

    fn set_lane(to: &mut [K; 8], c: usize, a: &K) {
        to[c] = *a;
    }

    fn add_to(to: &mut [K; 8], a: &[K; 8]) {
        for c in 0..8 {
            to[c] = to[c].plus(&a[c]);
        }
    }

    fn shift(a: &[K; 8], t: usize) -> [K; 8] {
        let (mut out, mut by) = (*a, K::ZERO);
        by.0[t / 64] = 1 << (t % 64);
        k::times_each(&mut out, &[by; 8]);
        out
    }

    fn sum() -> [k::Wide; 8] {
        [k::Wide::default(); 8]
    }

    fn add_lanewise(to: &mut [k::Wide; 8], a: &[K; 8], b: &[K; 8], _: &mut ()) {
        for c in 0..8 {
            to[c].add_product(&a[c], &b[c]);
        }
    }

    fn add_scaled_by(to: &mut [k::Wide; 8], a: &K, b: &[K; 8], _: &mut ()) {
        for c in 0..8 {
            to[c].add_product(a, &b[c]);
        }
    }

    fn take(from: &mut [k::Wide; 8]) -> [K; 8] {
        let mut out = [K::ZERO; 8];
        for c in 0..8 {
            out[c] = from[c].reduce();
        }
        from.zeroize();
        out
    }

    fn total(from: &mut [k::Wide; 8]) -> K {
        let (each, mut out) = (Bit::take(from), K::ZERO);
        for c in 0..8 {
            out = out.plus(&each[c]);
        }
        out
    }

    fn add_outer(to: &mut [K; 8], a: &K, point: &Element) {
        for c in 0..8 {
            to[c] = to[c].plus(&and(a, all(point[c])));
        }
    }

    fn group(x: &Planes<Bit>, from: usize, count: usize, first: usize, step: usize, _: usize) -> [K; 8] {
        let mut out = [K::ZERO; 8];
        for c in 0..8 {
            out[c] = spaced(x.plane(c), from, count, first, step);
        }
        out
    }

    fn whole(x: &[K; 8]) -> [K; 8] {
        *x
    }

    fn point(x: &[K; 8], t: usize) -> Element {
        let mut out = [0; 8];
        for c in 0..8 {
            out[c] = Bit::get(&x[c].0, t);
        }
        out
    }

    fn turns(x: &[K; 8]) -> [[[u64; 9]; 8]; 8] {
        let mut out = [[[0; 9]; 8]; 8];
        for c in 0..8 {
            out[0][c][..4].copy_from_slice(&x[c].0);
        }
        for c in 1..8 {
            out[c] = double_bits(&out[c - 1]);
        }
        out
    }

    fn product(x: &[K; 8], y: &[[[u64; 9]; 8]; 8], out: &mut [K; 8]) {
        *out = [K::ZERO; 8];
        for c in 0..8 {
            add_and(out, &x[c], &y[c]);
        }
    }

    fn add_group(to: &mut [k::Wide; 8], a: &K, x: &[K; 8], _: &mut ()) {
        Bit::add_scaled_by(to, a, x, &mut ());
    }

    fn run(x: &Planes<Bit>, from: usize, period: usize) -> [[[u64; 9]; 8]; 8] {
        let mut out = [[[0; 9]; 8]; 8];
        for c in 0..8 {
            Bit::add_lanes(&mut out[0][c], 0, x.plane(c), from, period);
            Bit::add_lanes(&mut out[0][c], period, x.plane(c), from, period);
        }
        for c in 1..8 {
            out[c] = double_bits(&out[c - 1]);
        }
        out
    }

    fn add_run(to: &mut [K; 8], run: &[[[u64; 9]; 8]; 8], i: usize, period: usize, point: &Element) {
        for c in 0..8 {
            add_windows(to, &run[c], i, period, all(point[c]));
        }
    }

    fn run_at(run: &[[[u64; 9]; 8]; 8], i: usize, period: usize) -> [K; 8] {
        let mut out = [K::ZERO; 8];
        for d in 0..8 {
            out[d] = window(&run[0][d], i, period);
        }
        out
    }
}

/// Groups up to this width meet their weights term by term.
const SPARSE: usize = 48;

/// z times a point.
#[inline(always)]
fn double<W: Word>(x: &Lanes<W>) -> Lanes<W> {
    let (a, top) = (&x.0, W::default().sub(x.0[7]));
    Lanes([top, a[0].add(top), a[1], a[2].add(top), a[3].add(top), a[4], a[5], a[6]])
}

/// The list, and then z times it, and so on.
fn turned<W: Word>(mut out: Vec<Lanes<W>>) -> Vec<Lanes<W>> {
    for i in 0..7 * out.len() {
        let next = double(&out[i]);
        out.push(next);
    }
    out
}

fn lanes<W: Word>(point: &Element) -> Lanes<W> {
    let mut out = [W::default(); 8];
    for c in 0..8 {
        out[c] = W::of(point[c]);
    }
    Lanes(out)
}

/// Writes a polynomial into all lanes.
#[inline(always)]
fn copies<W: Word>(to: &mut Eight<W>, a: &Poly<W>) {
    for i in 0..256 {
        to[i] = Lanes([a[i]; 8]);
    }
}

/// Adds a polynomial times a point to 256 entries.
#[inline(always)]
fn add_point<W: Word>(to: &mut [Lanes<W>], a: &Poly<W>, point: Lanes<W>) {
    for i in 0..256 {
        to[i] = to[i].add(point.mul(Lanes([a[i]; 8])));
    }
}

/// Writes value i into lane c of entry first + step i.
#[inline(always)]
fn lay<W: Word>(to: &mut [Lanes<W>], c: usize, values: &[W], first: usize, step: usize) {
    for i in 0..values.len() {
        to[first + step * i].0[c] = values[i];
    }
}

/// Writes the values, and then minus them, into lane c.
#[inline(always)]
fn lay_twice<W: Word>(to: &mut [Lanes<W>], c: usize, values: &[W]) {
    for i in 0..values.len() {
        to[i].0[c] = values[i];
        to[values.len() + i].0[c] = W::default().sub(values[i]);
    }
}

/// The sum plus the entries at, at + step and so on of the turns, each times its factor.
#[inline(always)]
fn add_turns<W: Word>(
    mut sum: Lanes<W>,
    turns: &[Lanes<W>],
    (at, step): (usize, usize),
    by: &[Lanes<W>; 8],
) -> Lanes<W> {
    for c in 0..8 {
        sum = sum.add(turns[step * c + at].mul(by[c]));
    }
    sum
}

/// The product of point t of x with that of the turns y.
#[inline(always)]
fn point_product<W: Word>(x: &[Lanes<W>], y: &[Lanes<W>], t: usize) -> Lanes<W> {
    let mut sum = y[t].mul(Lanes([x[t].0[0]; 8]));
    for c in 1..8 {
        sum = sum.add(y[c * x.len() + t].mul(Lanes([x[t].0[c]; 8])));
    }
    sum
}

/// Scratch memory for products.
pub(crate) struct Scratch<W: Word> {
    room: Room<W>,
    left: Box<Eight<W>>,
    right: Box<Eight<W>>,
}

impl<W: Word> Drop for Scratch<W> {
    fn drop(&mut self) {
        self.left.zeroize();
        self.right.zeroize();
    }
}

macro_rules! power {
    ($name:ident, $word:ty, $bits:expr) => {
        impl Check for $name {
            type L = Poly<$word>;
            type T = Eight<$word>;
            type Sum = Vec<Long<$word>>;
            type Group = Vec<Lanes<$word>>;
            type Turns = Vec<Lanes<$word>>;
            type Room = Scratch<$word>;
            const ZERO: Poly<$word> = [0; 256];
            const NONE: Eight<$word> = [Lanes([0; 8]); 256];

            fn room() -> Scratch<$word> {
                Scratch { room: Room::new(), left: Box::new(Self::NONE), right: Box::new(Self::NONE) }
            }

            fn plus(a: &Self::L, b: &Self::L) -> Self::L {
                poly::plus(a, b)
            }

            fn times(a: &Self::L, b: &Self::L) -> Self::L {
                poly::times(a, b)
            }

            fn add_value(to: &mut Self::L, a: &Self::L, s: u64) {
                poly::add_scaled(to, a, s as $word);
            }

            fn invert(a: &Self::L) -> Self::L {
                poly::inverse(a, $bits)
            }

            fn draw_one(s: &mut Stream) -> Self::L {
                let mut out = Self::ZERO;
                <$name as Base>::draw(s, &mut out, 256, Self::RING.bits());
                out
            }

            fn node(m: usize) -> Self::L {
                let mut out = Self::ZERO;
                for i in 0..4 {
                    out[i] = (m as $word >> i) & 1;
                }
                out
            }

            fn is_node(a: &Self::L) -> bool {
                Bit::is_node(&poly::low(a))
            }

            fn read(plane: &[$word], at: usize) -> Self::L {
                let mut out = Self::ZERO;
                out.copy_from_slice(&plane[at..at + 256]);
                out
            }

            fn write(plane: &mut [$word], at: usize, a: &Self::L) {
                <$name as Base>::add_lanes(plane, at, a, 0, 256);
            }

            fn powers() -> Self::T {
                let (each, mut out) = (poly::powers(seed_engine::small::Small::of(16), $bits), Self::NONE);
                for c in 0..8 {
                    eight::put(&mut out, c, &each[c]);
                }
                out
            }

            fn lane(a: &Self::T, c: usize) -> Self::L {
                eight::take(a, c)
            }

            fn set_lane(to: &mut Self::T, c: usize, a: &Self::L) {
                eight::put(to, c, a);
            }

            fn add_to(to: &mut Self::T, a: &Self::T) {
                for i in 0..256 {
                    to[i] = to[i].add(a[i]);
                }
            }

            fn shift(a: &Self::T, t: usize) -> Self::T {
                let mut wide = [Lanes::default(); 512];
                wide[t..t + 256].copy_from_slice(a);
                poly::reduce(&wide)
            }

            fn sum() -> Self::Sum {
                vec![[Lanes::default(); 512]; 1]
            }

            fn add_lanewise(to: &mut Self::Sum, a: &Self::T, b: &Self::T, room: &mut Self::Room) {
                room.room.add(&mut to[0], a, b);
            }

            fn add_scaled_by(to: &mut Self::Sum, a: &Self::L, b: &Self::T, room: &mut Self::Room) {
                copies(&mut room.left, a);
                room.room.add(&mut to[0], &room.left, b);
            }

            fn take(from: &mut Self::Sum) -> Self::T {
                let out = poly::reduce(&from[0]);
                from[0][..].zeroize();
                out
            }

            fn total(from: &mut Self::Sum) -> Self::L {
                let out = eight::total(&from[0]);
                from[0][..].zeroize();
                out
            }

            fn add_outer(to: &mut Self::T, a: &Self::L, point: &Element) {
                add_point(to, a, lanes::<$word>(point));
            }

            fn group(
                x: &Planes<Self>,
                from: usize,
                count: usize,
                first: usize,
                step: usize,
                width: usize,
            ) -> Self::Group {
                let mut out = vec![Lanes::default(); width];
                for c in 0..8 {
                    lay(&mut out, c, &x.plane(c)[from..from + count], first, step);
                }
                out
            }

            fn whole(x: &Self::Group) -> Self::T {
                let mut out = Self::NONE;
                out[..x.len()].copy_from_slice(x);
                out
            }

            fn point(x: &Self::Group, t: usize) -> Element {
                let mut out = [0; 8];
                for c in 0..8 {
                    out[c] = x[t].0[c] as u64;
                }
                out
            }

            fn turns(x: &Self::Group) -> Self::Turns {
                let mut out = Vec::with_capacity(8 * x.len());
                out.extend_from_slice(x);
                turned(out)
            }

            fn product(x: &Self::Group, y: &Self::Turns, out: &mut Self::Group) {
                for t in 0..x.len() {
                    out[t] = point_product(x, y, t);
                }
            }

            fn add_group(to: &mut Self::Sum, a: &Self::L, x: &Self::Group, room: &mut Self::Room) {
                if x.len() <= SPARSE {
                    for t in 0..x.len() {
                        add_point(&mut to[0][t..t + 256], a, x[t]);
                    }
                } else {
                    copies(&mut room.left, a);
                    room.right[..x.len()].copy_from_slice(x);
                    room.right[x.len()..].fill(Lanes::default());
                    room.room.add(&mut to[0], &room.left, &room.right);
                }
            }

            fn run(x: &Planes<Self>, from: usize, period: usize) -> Self::Turns {
                let mut out = Vec::with_capacity(16 * period);
                out.resize(2 * period, Lanes::default());
                for c in 0..8 {
                    lay_twice(&mut out, c, &x.plane(c)[from..from + period]);
                }
                turned(out)
            }

            fn add_run(to: &mut Self::T, run: &Self::Turns, i: usize, period: usize, point: &Element) {
                let mut by = [Lanes::default(); 8];
                for c in 0..8 {
                    by[c] = Lanes([point[c] as $word; 8]);
                }
                for t in 0..period {
                    to[t] = add_turns(to[t], run, (i + t, 2 * period), &by);
                }
            }

            fn run_at(run: &Self::Turns, i: usize, period: usize) -> Self::T {
                let mut out = Self::NONE;
                out[..period].copy_from_slice(&run[i..i + period]);
                out
            }
        }
    };
}

power!(Small, u32, 32);
power!(Wide, u64, 64);

/// Points modulo q have one coordinate, and stars do not arise.
impl Check for Q {
    type L = F;
    type T = F;
    type Sum = F;
    type Group = F;
    type Turns = F;
    type Room = ();
    const ZERO: F = F::ZERO;
    const NONE: F = F::ZERO;

    fn room() {}

    fn plus(a: &F, b: &F) -> F {
        a.plus(b)
    }

    fn times(a: &F, b: &F) -> F {
        a.times(b)
    }

    fn add_value(to: &mut F, a: &F, s: u64) {
        *to = to.plus(&a.scale(s as u32));
    }

    /// Only residues are inverted.
    fn invert(a: &F) -> F {
        F::embed(fq::inverse(a.0[0]))
    }

    fn draw_one(s: &mut Stream) -> F {
        F::draw(s)
    }

    fn node(m: usize) -> F {
        F::embed(m as u32)
    }

    fn is_node(a: &F) -> bool {
        a.0[0] < 16 && *a == F::embed(a.0[0])
    }

    fn read(plane: &[u32], at: usize) -> F {
        let mut out = F::ZERO;
        out.0.copy_from_slice(&plane[at..at + fq::DEGREE]);
        out
    }

    fn write(plane: &mut [u32], at: usize, a: &F) {
        Q::add_lanes(plane, at, &a.0, 0, fq::DEGREE);
    }

    fn powers() -> F {
        F::embed(1)
    }

    fn lane(a: &F, _: usize) -> F {
        *a
    }

    fn set_lane(to: &mut F, _: usize, a: &F) {
        *to = *a;
    }

    fn add_to(to: &mut F, a: &F) {
        *to = to.plus(a);
    }

    fn shift(a: &F, t: usize) -> F {
        let mut by = F::ZERO;
        by.0[t] = 1;
        a.times(&by)
    }

    fn sum() -> F {
        F::ZERO
    }

    fn add_lanewise(to: &mut F, a: &F, b: &F, _: &mut ()) {
        *to = to.plus(&a.times(b));
    }

    fn add_scaled_by(to: &mut F, a: &F, b: &F, _: &mut ()) {
        *to = to.plus(&a.times(b));
    }

    fn take(from: &mut F) -> F {
        core::mem::take(from)
    }

    fn total(from: &mut F) -> F {
        core::mem::take(from)
    }

    fn add_outer(to: &mut F, a: &F, point: &Element) {
        *to = to.plus(&a.scale(point[0] as u32));
    }

    fn group(x: &Planes<Q>, from: usize, count: usize, first: usize, step: usize, _: usize) -> F {
        let mut out = [0; fq::DEGREE];
        for i in 0..count {
            out[first + step * i] = x.data[from + i];
        }
        F(out)
    }

    fn whole(x: &F) -> F {
        *x
    }

    fn point(x: &F, t: usize) -> Element {
        crate::points::constant(x.0[t] as u64)
    }

    fn turns(x: &F) -> F {
        *x
    }

    fn product(x: &F, y: &F, out: &mut F) {
        let mut all = [0; fq::DEGREE];
        for t in 0..fq::DEGREE {
            all[t] = ring::mul(x.0[t], y.0[t]);
        }
        *out = F(all);
    }

    fn add_group(to: &mut F, a: &F, x: &F, _: &mut ()) {
        *to = to.plus(&a.times(x));
    }

    fn run(_: &Planes<Q>, _: usize, _: usize) -> F {
        F::ZERO
    }

    fn add_run(_: &mut F, _: &F, _: usize, _: usize, _: &Element) {}

    fn run_at(_: &F, _: usize, _: usize) -> F {
        F::ZERO
    }
}

/// a - b.
pub(crate) fn minus<B: Check>(a: &B::L, b: &B::L) -> B::L {
    let mut out = *a;
    B::add_value(&mut out, b, B::neg(1));
    out
}

/// The image of a public point.
pub(crate) fn embed<B: Check>(z: &B::T, a: &Element) -> B::L {
    let mut out = B::ZERO;
    for c in 0..B::RING.planes() {
        B::add_value(&mut out, &B::lane(z, c), a[c]);
    }
    out
}

/// a times 1 tensor a public point.
pub(crate) fn scale<B: Check>(a: &B::T, by: &Element) -> B::T {
    let (mut out, mut column) = (B::NONE, *by);
    for c in 0..B::RING.planes() {
        B::add_outer(&mut out, &B::lane(a, c), &column);
        column = crate::points::double::<B>(&column);
    }
    out
}

/// The element of Lambda whose coordinates over the ring of points are the coefficients of a.
pub(crate) fn join<B: Check>(z: &B::T, a: &B::T, room: &mut B::Room) -> B::L {
    let mut sum = B::sum();
    B::add_lanewise(&mut sum, z, a, room);
    B::total(&mut sum)
}

/// Adds x times a point to lane at.
fn add_times<B: Base>(all: &mut Planes<B>, at: usize, x: u64, point: &Element) {
    for d in 0..8 {
        B::put(all.plane_mut(d), at, B::mul(x, point[d]));
    }
}

/// Adds the point in lane top times coefficient i of the polynomial of x to lane at.
fn add_minimal<B: Base>(all: &mut Planes<B>, top: usize, at: usize, i: usize) {
    let mut column = [0; 8];
    for c in 0..8 {
        column[c] = B::of(poly::MINIMAL[i][c]);
    }
    for c in 0..8 {
        let x = B::get(all.plane(c), top);
        add_times(all, at, x, &column);
        column = crate::points::double::<B>(&column);
    }
}

/// Takes the lanes from low on down, from the top one on, by the polynomial of x.
fn lower<B: Base>(all: &mut Planes<B>, low: usize) {
    let n = all.count;
    for k in 0..n - low {
        let top = n - 1 - k;
        for i in 0..low {
            add_minimal(all, top, top - low + i, i);
        }
    }
}

/// The coordinates of a over the ring of points, one in each lane: a modulo the polynomial of x.
pub(crate) fn split<B: Check>(a: &B::L) -> Planes<B> {
    let (w, n) = (B::RING.planes(), B::RING.degree());
    let (mut all, low) = (Planes::<B>::new(w, n), n / w);
    B::write(all.plane_mut(0), 0, a);
    lower(&mut all, low);
    all.part(0, low)
}

/// Whether all values of the first plane are zero.
fn is_zero<B: Base>(x: &Planes<B>) -> bool {
    let mut any = 0;
    for i in 0..x.count {
        any |= B::get(&x.data, i) & mask(B::RING.bits());
    }
    any == 0
}

/// Whether a public element is zero modulo 2^bits or q.
pub(crate) fn vanishes<B: Check>(a: &B::L) -> bool {
    let mut plane = Planes::<B>::new(1, B::RING.degree());
    B::write(&mut plane.data, 0, a);
    is_zero(&plane)
}

/// The weights of the nodes 0 to n - 1 at a public element, from the inverses of their denominators.
pub(crate) fn basis<B: Check>(below: &[B::L], at: &B::L) -> Vec<B::L> {
    let (n, mut after) = (below.len(), vec![B::node(1); below.len() + 1]);
    for k in 0..n {
        after[n - 1 - k] = B::times(&after[n - k], &minus::<B>(at, &B::node(n - 1 - k)));
    }
    let (mut out, mut before) = (Vec::with_capacity(n), B::node(1));
    for i in 0..n {
        out.push(B::times(&below[i], &B::times(&before, &after[i + 1])));
        before = B::times(&before, &minus::<B>(at, &B::node(i)));
    }
    out
}

/// These inverses, by one inversion.
pub(crate) fn denominators<B: Check>(n: usize) -> Vec<B::L> {
    let (mut out, mut before) = (vec![B::node(1); n], vec![B::node(1); n + 1]);
    for i in 0..n {
        for m in 0..n {
            if m != i {
                out[i] = B::times(&out[i], &minus::<B>(&B::node(i), &B::node(m)));
            }
        }
        before[i + 1] = B::times(&before[i], &out[i]);
    }
    let mut rest = B::invert(&before[n]);
    for k in 0..n {
        let (i, own) = (n - 1 - k, out[n - 1 - k]);
        out[i] = B::times(&rest, &before[i]);
        rest = B::times(&rest, &own);
    }
    out
}
