//! Sizes and places of a packed batch. A plain value is a polynomial of degree d = f + k - 1 with k slots, a kept value
//! has degree f on the holders, and a cover has degree m - 1 on all m parties.
use core::ops::{Add, Sub};

use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Scalar};
use moulin_core::ntt::N;
use moulin_core::pack::Vector;

use crate::coins::{COIN_BITS, STEPS, TIED};
use crate::committee::Task;
use crate::deal::per;
use crate::fold::pieces;
use crate::group::{Group, position};
use crate::plain::RUNS;
use crate::rounding::candidates;
use crate::suite::{D, DQ};
use crate::wire::{Field, Route};

/// The sizes that follow from the task.
#[derive(Clone, Copy)]
pub struct Layout {
    /// The slots, and the degree of plain values.
    pub k: usize,
    /// See k.
    pub d: usize,
    /// The polynomials that hold 256 values, the groups of k coins, and the polynomials that hold one value of each
    /// coordinate of all nonces.
    pub c: usize,
    /// See c.
    pub groups: usize,
    /// See c.
    pub b: usize,
    /// The values that one dealing gives.
    pub width: usize,
    /// The values whose squares open.
    pub roots: usize,
    /// The dealings of covers that are tied to plain masks, and of those that are tied to kept values.
    pub mixing: usize,
    /// See mixing.
    pub tied: usize,
    /// All candidates of the rounding.
    pub candidates: usize,
    /// The count and the length of the pieces of the check.
    pub pieces: [usize; 2],
    /// The dealt values: plain mod P, kept mod P and kept mod q.
    pub counts: [usize; 3],
}

impl Layout {
    /// The layout of a task with k >= 2. A polynomial of coordinates takes 44 products for roots and 22, 15 and 1 in
    /// rounds 4 to 6. A group of coins takes three for each of 764 bits, and 1,165 in its steps.
    pub fn of(task: &Task) -> Self {
        let (k, attempts, candidates) = (task.group.k, task.attempts, candidates(task));
        let (c, groups, width) = (per(N, k), per(attempts, k), task.group.old.len() - task.group.f);
        let b = 11 * c * attempts;
        let (roots, mixing) = (RUNS * b + COIN_BITS * groups, c * per(11 * attempts, width));
        let tied = per(11 * c * candidates + 2 * TIED * groups, width);
        let (first, second) = (82 * b + 3_457 * groups + c + 1, COORDINATES * attempts);
        let pieces = pieces(if first > second { first } else { second });
        let d = task.group.f + k - 1;
        let mut l =
            Self { k, d, c, groups, b, width, roots, mixing, tied, candidates, pieces, counts: [0; 3] };
        let check = D * (4 + 2 * pieces[0] + 2 * pieces[1]);
        let kept = l.rest(true) + COORDINATES + N * attempts + check + task.extra[0] + D;
        l.counts =
            [l.rest(false) + l.start(11) + 3 * D, kept, COORDINATES * candidates + task.extra[1] + 2 * DQ];
        l
    }

    /// The place of polynomial p of the masks of mixed values, and of its cover.
    pub fn mix_at(&self, p: usize) -> usize {
        let u = p / self.c;
        self.width * (self.c * (u / self.width) + p % self.c) + u % self.width
    }

    /// The kept place of slot s of tied cover n.
    pub fn tie_at(&self, n: usize, s: usize) -> usize {
        self.width * (self.k * (n / self.width) + s) + n % self.width
    }

    /// The first place past these in the plain or the kept deal.
    pub fn rest(&self, kept: bool) -> usize {
        self.width * if kept { self.k * self.tied } else { self.mixing }
    }

    /// The values that round n, from 3 to 11, opens under covers with the tie 0.
    pub fn zeroed(&self, n: usize) -> usize {
        match n {
            3 => self.roots,
            4 => 3 * self.b + COIN_BITS * self.groups,
            11 => 2 * self.groups,
            _ => STEPS[n - 5] * self.groups,
        }
    }

    /// Those of the rounds before n.
    pub fn start(&self, n: usize) -> usize {
        let mut sum = 0;
        for e in 3..n {
            sum += self.zeroed(e);
        }
        sum
    }

    /// The values under tied covers that lead round n.
    pub fn ahead(&self, n: usize) -> usize {
        if n == 5 || n == 6 { self.b } else { 0 }
    }

    /// All values that round n opens.
    pub fn shown(&self, n: usize) -> usize {
        self.ahead(n) + self.zeroed(n) + if n == 11 { 2 * TIED * self.groups } else { 0 }
    }

    /// The dealings of covers.
    pub fn coverings(&self) -> usize {
        self.mixing + self.tied + per(self.start(12), self.width)
    }

    /// The tied cover of value j in round 6, which is a live candidate, or of a tie in round 11.
    pub fn tied_of(&self, live: &[usize], n: usize, j: usize) -> usize {
        let e = 11 * self.c;
        if n == 6 { e * live[j / e] + j % e } else { e * self.candidates + j - 2 * self.groups }
    }

    /// The cover of value j in round n, where start is the count of values under plain covers before that round.
    pub fn cover_of(&self, live: &[usize], n: usize, start: usize, j: usize) -> usize {
        if n == 5 && j < self.b {
            self.mix_at(j)
        } else if j < self.ahead(n) || (n == 11 && 2 * self.groups <= j) {
            self.width * self.mixing + self.tied_of(live, n, j)
        } else {
            self.width * (self.mixing + self.tied) + start + j - self.ahead(n)
        }
    }

    /// The polynomial and the slot that hold coordinate g of vector number v.
    pub fn coordinate(&self, v: usize, g: usize) -> [usize; 2] {
        [self.c * (11 * v + g / N) + g % N % self.c, g % N / self.c]
    }

    /// The values of vector v, in the order of counts, that reply n gives.
    pub fn gives(&self, n: usize, v: usize) -> usize {
        if n == 2 {
            self.counts[v]
        } else if v > 0 {
            if n == 6 && v == 1 { self.k * self.b } else { 0 }
        } else if n == 3 {
            2 * self.roots
        } else if n <= 10 {
            self.zeroed(n) + if n == 5 { self.b } else { 0 }
        } else {
            0
        }
    }

    /// The parties that hold vector v, and the count of those that take a sum from the coordinator in each dealing.
    pub fn side(&self, group: &Group, v: usize) -> (Vec<usize>, usize) {
        let (side, degree) = if v == 0 { (group.olds(), self.d) } else { (group.holders.clone(), group.f) };
        let open = side.len() - degree - 1;
        (side, open)
    }

    /// The places of vector v for which the party at place j takes a value from reply n.
    pub fn got(&self, group: &Group, n: usize, v: usize, j: usize) -> Vec<usize> {
        let ((side, open), mut places) = (self.side(group, v), Vec::new());
        let at = position(&side, j);
        for g in 0..if at < side.len() { self.gives(n, v) } else { 0 } {
            if if n == 2 {
                rank(at, g / self.width, side.len()) < open
            } else {
                rank(at, g, side.len()) >= group.f
            } {
                places.push(g);
            }
        }
        places
    }

    /// The count of these places.
    fn got_count(&self, group: &Group, n: usize, v: usize, j: usize) -> usize {
        let ((side, open), all, mut count) = (self.side(group, v), self.gives(n, v), 0);
        let (at, m, unit) = (position(&side, j), side.len(), if n == 2 { self.width } else { 1 });
        let whole = all / unit;
        for class in 0..if at < m { m } else { 0 } {
            if if n == 2 { rank(at, class, m) < open } else { rank(at, class, m) >= group.f } {
                count +=
                    unit * ((whole + m - 1 - class) / m) + if whole % m == class { all % unit } else { 0 };
            }
        }
        count
    }

    /// The field of the deal in round 2, or of the opened values in a later round.
    pub fn field(&self, group: &Group, n: usize) -> Field {
        let form = [Vector::values(if n == 2 { 0 } else { self.shown(n) })];
        let mut field = Field::plain(group, Route::Give, &group.olds(), &form[..if n == 2 { 0 } else { 1 }]);
        for i in 0..group.old.len() {
            for v in 0..3 {
                let (side, open) = self.side(group, v);
                let told =
                    per(self.counts[v], self.width) * (open - (position(&side, i) < side.len()) as usize);
                if n == 2 {
                    field.entry[i].push(vector(v, told));
                }
                field.given[i].push(vector(v, self.got_count(group, n, v, i)));
            }
            if n == 2 {
                field.entry[i].push(Vector::values((self.k - 1) * self.coverings()));
            }
        }
        field
    }
}

fn vector(v: usize, count: usize) -> Vector {
    if v < 2 { Vector::values(count) } else { Vector::values_q(count) }
}

/// The rank of position at in a side of m parties that is rotated by g.
pub fn rank(at: usize, g: usize, m: usize) -> usize {
    (at + m - g % m) % m
}

/// Whether dealer i tells an entry for j in dealing g. Both are positions in the side, and i = m if the dealer is outside.
pub fn tells(i: usize, j: usize, g: usize, m: usize, open: usize) -> bool {
    let dropped = i < m && rank(i, g, m) >= open && rank(j, g, m) == 0;
    rank(j, g, m) < open && i != j && !dropped
}

/// The points of the slots from first to k.
pub fn slots<F: Scalar>(first: usize, k: usize) -> Vec<F> {
    let mut out = Vec::with_capacity(k);
    for s in first..k {
        out.push(F::small(if s == 0 { 0 } else { 128 + s as i64 }));
    }
    out
}

/// The Lagrange weights of the first count nodes at each target.
pub fn weights<F: Scalar>(nodes: &[F], count: usize, targets: &[F]) -> Vec<Vec<F>> {
    let (mut below, mut out) = (vec![F::ONE; count], Vec::with_capacity(targets.len()));
    for a in 0..count {
        for b in 0..nodes.len() {
            below[a] = below[a] * if a == b { F::ONE } else { nodes[a] - nodes[b] };
        }
        below[a] = below[a].inv();
    }
    for t in 0..targets.len() {
        out.push(weights_at(nodes, &below, targets[t]));
    }
    out
}

/// One row of them, from the inverses of the products of differences between nodes.
fn weights_at<F: Scalar>(nodes: &[F], below: &[F], x: F) -> Vec<F> {
    let (mut row, mut product) = (below.to_vec(), F::ONE);
    for a in 0..row.len() {
        row[a] = row[a] * product;
        product = product * (x - nodes[a]);
    }
    product = F::ONE;
    for back in 0..nodes.len() {
        let a = nodes.len() - 1 - back;
        if a < row.len() {
            row[a] = row[a] * product;
        }
        product = product * (x - nodes[a]);
    }
    row
}

/// Sylvester's matrix on the first 256 values. Further values stay.
pub fn sylvester<T: Copy + Add<Output = T> + Sub<Output = T>>(x: &mut [T]) {
    for n in 0..8 * N {
        let (bit, p) = (1 << (n / N), n % N);
        if p & bit == 0 {
            (x[p], x[p | bit]) = (x[p] + x[p | bit], x[p] - x[p | bit]);
        }
    }
}

/// 1/256 mod P, which turns Sylvester's matrix into its inverse.
pub fn over_256() -> Fp {
    Fp::from_i64(N as i64).inv()
}
