//! What a program on packed shares asks of the engine in a round, and what it gets back.
//!
//! A program runs alike at each helper, on that helper's points, and in the clear on one lane's values. It
//! sees a value as one field element: its point, or in the clear the value itself. Sums and products by public
//! constants act on points directly. A product of two shared values, or of a shared value and a public value that
//! differs by lane, has a higher degree, so it must be *shown*: the helpers send its points under masks, and the
//! coordinator reads its lanes. A kept show comes back as a fresh sharing of degree d with the same lanes. An
//! opened show comes back as its lanes. The batch check later tests every show.
use crate::field::add;
use alloc::vec::Vec;
use mldsa::ring::Matrix;
use zeroize::Zeroize;

/// Makes room for more entries in a list of secrets. A list that must grow is copied into a new buffer, whose size is
/// not below least, and its old buffer is wiped before it is freed.
pub(crate) fn make_room<T: Copy + Zeroize>(list: &mut Vec<T>, more: usize, least: usize) {
    if list.capacity() - list.len() < more {
        let mut wider = Vec::with_capacity(least.max(list.len() + more));
        wider.extend_from_slice(list);
        list.zeroize();
        *list = wider;
    }
}

/// Empties a list and wipes its whole buffer, with the bytes that its entries leave unset.
pub(crate) fn wipe_whole<T>(list: &mut Vec<T>) {
    list.clear();
    list.spare_capacity_mut().zeroize();
}

/// What becomes of a show.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// Its lanes open to all.
    Open,
    /// It comes back shared at degree d.
    Keep,
}

/// sum_j x_j y_j + lin, at this helper's place.
pub struct Show {
    /// Factors whose product has a degree above d.
    pub pairs: Vec<(u32, u32)>,
    /// A part of degree at most d.
    pub lin: u32,
    /// Opened or kept.
    pub kind: Kind,
}

impl Drop for Show {
    fn drop(&mut self) {
        // The pairs are points of secret sharings; they are wiped where they lie before the memory is freed.
        self.pairs.zeroize();
        self.lin.zeroize();
    }
}

impl Show {
    /// An empty show of this kind.
    pub fn new(kind: Kind) -> Show {
        Show { pairs: Vec::new(), lin: 0, kind }
    }

    /// An empty show of this kind, with room for n pairs.
    pub fn sized(kind: Kind, n: usize) -> Show {
        Show { pairs: Vec::with_capacity(n), lin: 0, kind }
    }

    /// A show of x y.
    pub fn product(x: u32, y: u32, kind: Kind) -> Show {
        let mut s = Show::sized(kind, 1);
        s.pair(x, y);
        s
    }

    /// Adds x y.
    pub fn pair(&mut self, x: u32, y: u32) {
        let twice = 2 * self.pairs.len() + 4;
        make_room(&mut self.pairs, 1, twice);
        self.pairs.push((x, y));
    }

    /// Adds v to the part of low degree.
    pub fn plus(&mut self, v: u32) {
        self.lin = add(self.lin, v);
    }

    /// The value at this helper's place.
    pub fn value(&self) -> u32 {
        let mut sum: u64 = self.lin as u64;
        for i in 0..self.pairs.len() {
            sum += self.pairs[i].0 as u64 * self.pairs[i].1 as u64;
            if i % 32 == 31 {
                sum = crate::field::reduce(sum) as u64;
            }
        }
        crate::field::reduce(sum)
    }
}

/// What a show gives back.
#[derive(Clone, PartialEq, Eq)]
pub enum Out {
    /// This helper's point of a fresh sharing at degree d with the show's lanes.
    Kept(u32),
    /// The lanes, and this helper's point of the polynomial of degree k - 1 through them.
    Opened(Vec<u32>, u32),
}

impl Drop for Out {
    fn drop(&mut self) {
        match self {
            Out::Kept(point) => point.zeroize(),
            Out::Opened(_, point) => point.zeroize(),
        }
    }
}

impl Out {
    /// The point that the show leaves at this helper.
    pub fn point(&self) -> u32 {
        match self {
            Out::Kept(p) => *p,
            Out::Opened(_, p) => *p,
        }
    }

    /// A copy of the opened lanes, or an empty list for a kept show.
    pub fn lanes(&self) -> Vec<u32> {
        match self {
            Out::Kept(_) => Vec::new(),
            Out::Opened(l, _) => l.clone(),
        }
    }
}

/// How this helper turns public lanes into its point. In the clear there is one lane and the weight is 1.
#[derive(Clone)]
pub struct View {
    row: Vec<u32>,
}

impl View {
    /// The view of one lane in the clear.
    #[cfg(test)]
    pub(crate) fn clear() -> View {
        View { row: alloc::vec![1] }
    }

    /// The view of a helper whose point of a polynomial of degree k - 1 is sum_s row_s lane_s.
    pub fn of(row: Vec<u32>) -> View {
        View { row }
    }

    /// The number of lanes.
    pub fn lanes(&self) -> usize {
        self.row.len()
    }

    /// This helper's point of the public polynomial of degree k - 1 through the lanes.
    pub fn at(&self, lanes: &[u32]) -> u32 {
        crate::pack::dot(&self.row, lanes)
    }
}

/// Fresh sharings of degree d, uniform on their lanes, taken in order.
pub struct Fresh {
    values: Vec<u32>,
    next: usize,
}

impl Fresh {
    /// The given points.
    pub fn of(values: Vec<u32>) -> Fresh {
        Fresh { values, next: 0 }
    }

    /// The next point. A program takes no more than it declared, and zero past the end.
    pub fn take(&mut self) -> u32 {
        let v = if self.next < self.values.len() { self.values[self.next] } else { 0 };
        self.next += 1;
        v
    }

    /// How many have been taken.
    pub fn taken(&self) -> usize {
        self.next
    }
}

impl Drop for Fresh {
    fn drop(&mut self) {
        self.values.zeroize();
    }
}

/// A program on packed shares, driven round by round.
pub trait Program {
    /// The fresh values that the whole run takes.
    fn fresh(&self) -> usize;
    /// The kept and the opened shows that the whole run makes, so that the engine deals their masks first.
    fn shows(&self) -> [usize; 2];
    /// The shows of the next round, or none once the program is done.
    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show>;
    /// The results of the last round's shows, in order.
    fn take(&mut self, outs: &[Out]);
}

/// Several programs run side by side in one batch, so that its rounds, echoes and check serve them all. Each
/// round asks every part and hands each its own results.
pub struct Many<P: Program> {
    /// The parts, in order.
    pub parts: Vec<P>,
    counts: Vec<usize>,
}

impl<P: Program> Many<P> {
    /// The parts.
    pub fn of(parts: Vec<P>) -> Many<P> {
        Many { parts, counts: Vec::new() }
    }
}

impl<P: Program> Program for Many<P> {
    fn fresh(&self) -> usize {
        let mut n = 0;
        for i in 0..self.parts.len() {
            n += self.parts[i].fresh();
        }
        n
    }

    fn shows(&self) -> [usize; 2] {
        let mut n = [0, 0];
        for i in 0..self.parts.len() {
            let s = self.parts[i].shows();
            n[0] += s[0];
            n[1] += s[1];
        }
        n
    }

    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        let (mut asked, mut total) = (Vec::with_capacity(self.parts.len()), 0);
        self.counts = Vec::with_capacity(self.parts.len());
        for i in 0..self.parts.len() {
            let shows = self.parts[i].ask(fresh);
            self.counts.push(shows.len());
            total += shows.len();
            asked.push(shows);
        }
        // The list has its full length at once, so that it leaves no copy behind as it grows.
        let mut out = Vec::with_capacity(total);
        for i in 0..asked.len() {
            move_onto(&mut out, core::mem::take(&mut asked[i]));
        }
        out
    }

    fn take(&mut self, outs: &[Out]) {
        let mut at = 0;
        for i in 0..self.parts.len() {
            let n = self.counts[i];
            if n > 0 {
                self.parts[i].take(&outs[at..at + n]);
            }
            at += n;
        }
    }
}

/// Moves shows onto the end of out, in their order. What stays in the old list is wiped as it drops.
fn move_onto(out: &mut Vec<Show>, mut shows: Vec<Show>) {
    for i in 0..shows.len() {
        let pairs = core::mem::take(&mut shows[i].pairs);
        out.push(Show { pairs, lin: shows[i].lin, kind: shows[i].kind });
    }
}

/// Runs a program in the clear on one lane, with fresh values from the stream. It returns the rounds.
#[cfg(test)]
pub(crate) fn run_clear<P: Program>(program: &mut P, stream: &mut crate::hash::Stream) -> usize {
    let mut values = Vec::with_capacity(program.fresh());
    for _ in 0..program.fresh() {
        values.push(crate::hash::uniform(stream));
    }
    let mut fresh = Fresh::of(values);
    let mut rounds = 0;
    let mut shows = program.ask(&mut fresh);
    while !shows.is_empty() {
        rounds += 1;
        let mut outs = Vec::with_capacity(shows.len());
        for i in 0..shows.len() {
            let v = shows[i].value();
            outs.push(if shows[i].kind == Kind::Keep {
                Out::Kept(v)
            } else {
                Out::Opened(alloc::vec![v], v)
            });
        }
        program.take(&outs);
        shows = program.ask(&mut fresh);
    }
    rounds
}

/// The product A v for a flat vector of 1280 values, as 1536 values. It is linear with public coefficients, so it
/// acts on points.
pub fn apply(a: &Matrix, v: &[u32]) -> Vec<u32> {
    let mut input = [[0u32; 256]; 5];
    for c in 0..1280 {
        input[c / 256][c % 256] = v[c];
    }
    let mut output = [[0u32; 256]; 6];
    a.times(&input, &mut output);
    let mut out = Vec::with_capacity(1536);
    for c in 0..1536 {
        out.push(output[c / 256][c % 256]);
    }
    input.zeroize();
    output.zeroize();
    out
}
