//! Sizes and places of a packed batch of lines. Slot s of each polynomial serves block s. A plain value has degree
//! d = f + k - 1 on all parties, a kept value degree f on the holders, and a cover degree m - 1.
use moulin_core::dist::COORDINATES;
use moulin_core::field::Scalar;
use moulin_core::ntt::N;
use moulin_core::pack::Vector;
use moulin_majority::coins::{COIN_BITS, STEPS, TIED};
use moulin_majority::committee::Task;
use moulin_majority::deal::per;
use moulin_majority::fold::pieces;
use moulin_majority::group::{Group, position};
use moulin_majority::rounding::candidates;
use moulin_majority::suite::{D, DQ};
use moulin_majority::wire::{Field, Route};

use crate::profile::Profile;

/// The round in which the nonces open, and the last round before the check.
pub const NONCES: usize = 7;
/// See NONCES.
pub const RESULTS: usize = 11;

/// The sizes that follow from the task and the profile.
#[derive(Clone, Copy)]
pub struct Layout {
    /// The slots.
    pub k: usize,
    /// The degree of plain values.
    pub d: usize,
    /// The attempts of one block, its lines and its coordinates.
    pub groups: usize,
    /// See groups.
    pub lines: usize,
    /// See groups.
    pub b: usize,
    /// The values that one dealing gives.
    pub width: usize,
    /// The values whose squares open.
    pub roots: usize,
    /// The dealings of covers for the values of round 11, and the dealings that one rounding pair fills.
    pub tied: usize,
    /// See tied.
    pub each: usize,
    /// All rounding pairs.
    pub candidates: usize,
    /// The count and the length of the pieces of the check.
    pub pieces: [usize; 2],
    /// The dealt values: plain mod P, kept mod P and kept mod q.
    pub counts: [usize; 3],
}

impl Layout {
    /// The layout of a task with k >= 2.
    pub fn of(task: &Task, profile: &Profile) -> Self {
        let (k, groups, width) = (task.group.k, profile.attempts, task.group.old.len() - task.group.f);
        let (lines, b, candidates) = (profile.lines(), COORDINATES * groups, candidates(task));
        let roots = profile.signs() + COIN_BITS * groups;
        let (tied, each) = (per(2 * TIED * groups, width), per(COORDINATES, width));
        let steps = STEPS[0] + STEPS[1] + STEPS[2] + STEPS[3] + STEPS[4] + STEPS[5];
        let first = roots + 2 * b + lines + (COIN_BITS + steps) * groups + k + 1;
        let pieces = pieces(first.max(k * b));
        let d = task.group.f + k - 1;
        let mut l =
            Self { k, d, groups, lines, b, width, roots, tied, each, candidates, pieces, counts: [0; 3] };
        let check = D * (4 + 2 * pieces[0] + 2 * pieces[1]);
        let kept = l.rest() + COORDINATES + N * k * groups + check + task.extra[0] + D;
        l.counts = [l.start(RESULTS) + 3 * D, kept, COORDINATES * candidates + task.extra[1] + 2 * DQ];
        l
    }

    /// The kept place of slot s of tied cover n.
    pub fn tie_at(&self, n: usize, s: usize) -> usize {
        self.width * (self.k * (n / self.width) + s) + n % self.width
    }

    /// The first kept place of rounding pair c. A pair fills whole dealings, so a coordinate is the same output in all.
    pub fn pair_at(&self, c: usize) -> usize {
        self.width * (self.k * self.tied + self.each * c)
    }

    /// The first kept place past the pairs.
    pub fn rest(&self) -> usize {
        self.pair_at(self.candidates)
    }

    /// The values that round n, from 3 to 11, opens under covers with the tie 0.
    pub fn zeroed(&self, n: usize) -> usize {
        match n {
            3 => self.roots,
            4 => self.b + COIN_BITS * self.groups,
            5 => 2 * self.lines + STEPS[0] * self.groups,
            6 => self.lines + STEPS[1] * self.groups,
            RESULTS => 2 * self.groups,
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

    /// The nonces, which lead their round under the covers of round 4.
    pub fn ahead(&self, n: usize) -> usize {
        if n == NONCES { self.b } else { 0 }
    }

    /// All values that round n opens.
    pub fn shown(&self, n: usize) -> usize {
        self.ahead(n) + self.zeroed(n) + if n == RESULTS { 2 * TIED * self.groups } else { 0 }
    }

    /// The dealings of covers in round 2, and in round 4.
    pub fn coverings(&self) -> [usize; 2] {
        [self.tied + per(self.start(RESULTS + 1), self.width), self.each * self.groups]
    }

    /// The cover of value j in round n, as the deal and the place in it. start is the count of values under covers
    /// with the tie 0 before that round.
    pub fn cover_of(&self, n: usize, start: usize, j: usize) -> [usize; 2] {
        if j < self.ahead(n) {
            [1, self.width * self.each * (j / COORDINATES) + j % COORDINATES]
        } else if n == RESULTS && 2 * self.groups <= j {
            [0, j - 2 * self.groups]
        } else {
            [0, self.width * self.tied + start + j - self.ahead(n)]
        }
    }

    /// The values of vector v, in the order of counts, that reply n gives in private parts.
    pub fn gives(&self, n: usize, v: usize) -> usize {
        if n == 2 {
            self.counts[v]
        } else if v == 0 && n >= 4 && n < RESULTS {
            self.zeroed(n)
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
                field.entry[i].push(Vector::values((self.k - 1) * self.coverings()[0]));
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
