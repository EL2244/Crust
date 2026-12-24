//! Rests in integers. The copies of small sets give a polynomial of degree two in the set of idle parties, and those of
//! large sets a sum over its subsets. One program forms a single rest, and a second one walks through all sets.
use crate::class::BITS;
use crate::class::Class;
use crate::class::GRID;
use crate::class::Weights;
use crate::copies::Seeds;
use crate::copies::Source;
use crate::sets;
use crate::sets::choose;
use gauss::Poly;
use glaze::draw::Draw;
use glaze::key;
use glaze::key::Rest;
use glaze::params::Derived;
use glaze_joined::keys;
use glaze_joined::rows;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Why a rest was not formed or did not pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fail {
    /// The request does not fit the class.
    Form,
    /// The draw of a copy failed.
    Draw,
    /// A rest failed the key check or is too short.
    Check,
    /// The allocator refused a line of the walk. It is no fault, and a greater depth takes less.
    Memory,
}

/// One piece of the check of a party: a single set, or all sets of T whose lowest idle parties are these.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Job {
    /// The signer set.
    Set(u32),
    /// The lowest idle parties.
    From(u32),
}

/// A piece that passed, for one key and party. Only Table::check makes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pass {
    owner: ([u8; 64], usize),
    job: Job,
    count: u64,
}

impl Pass {
    /// The count of its rests.
    pub fn count(&self) -> u64 {
        self.count
    }
}

/// Whether the passes of party i under this source and these seeds hold each of its rests: their pieces differ, those of the walk
/// have one depth, and the counts add up.
pub fn covers(source: &Source, i: usize, seeds: &Seeds, passes: &[Pass]) -> bool {
    let (owner, mut keys, mut sum, mut depths) = ((source.name(seeds), i), Vec::new(), 0, 0u64);
    for x in 0..passes.len() {
        if passes[x].owner == owner {
            sum += passes[x].count;
            let job = passes[x].job;
            match job {
                Job::Set(set) => keys.push(set as u64),
                Job::From(first) => {
                    keys.push(1 << 32 | first as u64);
                    depths |= 1 << first.count_ones();
                }
            }
        }
    }
    let all = keys.len();
    keys.sort_unstable();
    keys.dedup();
    keys.len() == all && depths.count_ones() <= 1 && sum == count(source.class(), i)
}

/// The pieces of the check of party i. A piece of the walk fixes depth idle parties: a greater depth takes less
/// memory and more draws. At 17 of 25 a piece holds up to 8.2, 2.2, 0.54 and 0.12 GB at the depths 1 to 4.
pub fn jobs(class: &Class, i: usize, depth: usize) -> Vec<Job> {
    let (listed, all, mut out) = (class.list().sets(), sets::all(class.n()), Vec::new());
    if i >= class.n() {
        return out;
    }
    for x in 0..listed.len() {
        if listed[x] >> i & 1 == 1 {
            out.push(Job::Set(listed[x]));
        }
    }
    if listed.is_empty() && class.signs(class.n()) {
        out.push(Job::Set(all));
    }
    if listed.is_empty() && class.signs(class.t()) {
        let depth = depth.clamp(1, class.m() - 1);
        let first = sets::subsets(all ^ 1 << i, depth);
        for x in 0..first.len() {
            if above(class, i, first[x]).count_ones() as usize + depth >= class.m() - 1 {
                out.push(Job::From(first[x]));
            }
        }
    }
    out
}

/// The count of rests that all pieces of party i hold.
pub fn count(class: &Class, i: usize) -> u64 {
    if class.list().sets().is_empty() && i < class.n() {
        let sets = class.signs(class.t()) as usize * choose(class.n() - 1, class.t() - 1);
        (sets + class.signs(class.n()) as usize) as u64
    } else {
        jobs(class, i, 1).len() as u64
    }
}

/// The parties but i above all members of a set that is not empty.
fn above(class: &Class, i: usize, set: u32) -> u32 {
    sets::all(class.n()) & !sets::all(32 - set.leading_zeros() as usize) & !(1 << i)
}

fn add(sum: &mut [i64], weight: i64, x: &[Poly]) {
    for c in 0..sum.len() {
        sum[c] = sum[c].wrapping_add(weight.wrapping_mul(x[c / 256][c % 256] as i64));
    }
}

/// The weighted sums of small sets for signer sets of one size: with nobody idle, and what each idle party and each
/// idle pair add.
struct Small {
    base: Vec<i64>,
    one: Vec<i64>,
    two: Vec<i64>,
}

impl Drop for Small {
    fn drop(&mut self) {
        self.base.zeroize();
        self.one.zeroize();
        self.two.zeroize();
    }
}

/// The sums of small sets of party i: for sets of T, and for all N.
struct Sums {
    i: usize,
    small: Small,
    whole: Zeroizing<Vec<i64>>,
}

/// What a party draws once for many sets. It is wiped when it is dropped.
pub struct Table<'a> {
    source: &'a Source,
    seeds: &'a Seeds,
    sums: Sums,
}

impl<'a> Table<'a> {
    /// The table of party i, from the copies of all small sets that hold it.
    pub fn new(source: &'a Source, i: usize, seeds: &'a Seeds) -> Result<Table<'a>, Fail> {
        ct::wiped!(1 << 14, { Ok(Table { source, seeds, sums: Sums::gather(source, i, seeds)? }) })
    }

    /// The rest for a signer set of T or N parties that holds i.
    pub fn rest(&self, set: u32) -> Result<Rest, Fail> {
        ct::wiped!(1 << 14, { self.sums.single(self.source, self.seeds, set) })
    }

    /// Writes the digest of all sums of party i and of rests from this table: for all N, and for sets of T that leave
    /// each other party idle once or more. It shows a build or a store that gives other values, and is as secret as they are.
    pub fn drawn(&self, out: &mut [u8; 64]) -> Result<(), Fail> {
        ct::wiped!(1 << 15, { self.sums.drawn(self.source, self.seeds, out) })
    }

    /// A pass for a piece, if each of its rests passes at each listed row of its size. The verdicts are opened.
    pub fn check(&self, job: Job) -> Result<Pass, Fail> {
        self.sums.check(self.source, self.seeds, job)
    }

    /// For tests: the first values of the four sums of small sets.
    #[cfg(feature = "lab")]
    pub fn view(&self) -> [Vec<i64>; 4] {
        let s = &self.sums;
        [&s.small.base, &s.small.one, &s.small.two, &*s.whole].map(|x| x[..4].to_vec())
    }

    /// For tests: each rest of a piece of the walk, with its idle parties.
    #[cfg(feature = "lab")]
    pub fn visit(&self, first: u32, see: &mut dyn FnMut(u32, &Rest)) -> Result<u64, Fail> {
        struct Show<'b>(&'b mut dyn FnMut(u32, &Rest));
        impl Visitor for Show<'_> {
            fn see(&mut self, idle: u32, rest: &Rest) -> Result<u64, Fail> {
                (self.0)(idle, rest);
                Ok(1)
            }
        }
        self.sums.each(self.source, self.seeds, first, &mut Show(see))
    }
}

impl Sums {
    fn gather(source: &Source, i: usize, seeds: &Seeds) -> Result<Sums, Fail> {
        let class = source.class();
        if i >= class.n() || seeds.shared.len() != class.seeds() {
            return Err(Fail::Form);
        }
        let (n, size) = (class.n(), 256 * class.polys());
        let (w, all) = (class.weights(class.t()).ok_or(Fail::Form)?, class.weights(n).ok_or(Fail::Form)?);
        let (others, pairs) = (sets::all(n) ^ 1 << i, if class.small() == 3 { choose(n - 1, 2) } else { 0 });
        let mut s = Small { base: vec![0; size], one: vec![0; size * n], two: vec![0; size * pairs] };
        let mut whole = Zeroizing::new(vec![0; size]);
        let (mut x, mut good) = (Zeroizing::new(vec![[0; 256]; class.polys()]), true);
        for z in 1..class.small() + 1 {
            let more = sets::subsets(others, z - 1);
            for at in 0..more.len() {
                let (set, idle) = (more[at] | 1 << i, sets::members(more[at]));
                good &= source.draw(i, seeds, set, set, &mut x);
                add(&mut whole, all[z - 1][z - 1], &x);
                add(&mut s.base, w[z - 1][z - 1], &x);
                for a in 0..idle.len() {
                    let one = &mut s.one[size * idle[a]..size * (idle[a] + 1)];
                    add(one, w[z - 1][z - 2] - w[z - 1][z - 1], &x);
                }
                if z == 3 {
                    add(&mut s.two[size * at..size * (at + 1)], w[2][0] - 2 * w[2][1] + w[2][2], &x);
                }
            }
        }
        if good { Ok(Sums { i, small: s, whole }) } else { Err(Fail::Draw) }
    }

    /// Adds idle party x to a sum of small sets that holds the idle parties before.
    fn more(&self, class: &Class, sum: &mut [i64], before: u32, x: usize) {
        let (size, others) = (sum.len(), sets::all(class.n()) ^ 1 << self.i);
        for c in 0..size {
            sum[c] = sum[c].wrapping_add(self.small.one[size * x + c]);
        }
        let list = if self.small.two.is_empty() { Vec::new() } else { sets::members(before) };
        for a in 0..list.len() {
            let at = size * sets::rank(others, 1 << list[a] | 1 << x);
            for c in 0..size {
                sum[c] = sum[c].wrapping_add(self.small.two[at + c]);
            }
        }
    }

    /// The sum of small sets for these idle parties.
    fn start(&self, class: &Class, idle: u32) -> Zeroizing<Vec<i64>> {
        let (mut sum, list, mut before) = (Zeroizing::new(self.small.base.clone()), sets::members(idle), 0);
        for a in 0..list.len() {
            self.more(class, &mut sum, before, list[a]);
            before |= 1 << list[a];
        }
        sum
    }

    fn single(&self, source: &Source, seeds: &Seeds, set: u32) -> Result<Rest, Fail> {
        let (class, all) = (source.class(), sets::all(source.class().n()));
        let w = class.weights(set.count_ones() as usize).ok_or(Fail::Form)?;
        if set & !all != 0 || set >> self.i & 1 == 0 {
            return Err(Fail::Form);
        }
        let mut large = Zeroizing::new(vec![0i32; self.whole.len()]);
        if set == all {
            return Ok(rounded(class, &self.whole, &large));
        }
        let mut x = Zeroizing::new(vec![[0; 256]; class.polys()]);
        if !larges(source, seeds, w, (self.i, 0, all ^ set), &mut x, &mut large) {
            return Err(Fail::Draw);
        }
        Ok(rounded(class, &self.start(class, all ^ set), &large))
    }

    /// Appends the rest for a set, at four bytes a value.
    fn append(&self, source: &Source, seeds: &Seeds, set: u32, all: &mut Vec<u8>) -> Result<(), Fail> {
        let rest = self.single(source, seeds, set)?;
        for c in 0..self.whole.len() {
            all.extend_from_slice(&(rest.x[c / 256][c % 256] as u32).to_le_bytes());
        }
        Ok(())
    }

    fn drawn(&self, source: &Source, seeds: &Seeds, out: &mut [u8; 64]) -> Result<(), Fail> {
        let (class, i) = (source.class(), self.i);
        let mut all = Zeroizing::new(Vec::with_capacity(4 * self.whole.len() * (class.n() + 5)));
        if !source.sums(i, seeds, &mut all) {
            return Err(Fail::Draw);
        }
        let (others, run) = (sets::members(sets::all(class.n()) ^ 1 << i), class.m() - 1);
        let (count, mut r, mut made) = (others.len().div_ceil(run) + 1, 0, Ok(()));
        while r < count && made.is_ok() {
            let mut set = sets::all(class.n());
            for x in 0..run * (r > 0) as usize {
                set ^= 1 << others[((r - 1) * run + x) % others.len()];
            }
            made = self.append(source, seeds, set, &mut all);
            r += 1;
        }
        made?;
        Draw::new("glaze-groups/drawn", &[&class.digest(), source.salt(), &(i as u16).to_le_bytes(), &all])
            .fill(out);
        Ok(())
    }

    fn check(&self, source: &Source, seeds: &Seeds, job: Job) -> Result<Pass, Fail> {
        let listed = source.class().list().sets();
        let fits = match job {
            Job::Set(set) => {
                listed.contains(&set) || listed.is_empty() && set == sets::all(source.class().n())
            }
            Job::From(_) => listed.is_empty(),
        };
        if !fits {
            return Err(Fail::Form);
        }
        let count = self.run(source, seeds, job)?;
        Ok(Pass { owner: (source.name(seeds), self.i), job, count })
    }

    fn run(&self, source: &Source, seeds: &Seeds, job: Job) -> Result<u64, Fail> {
        ct::wiped!(1 << 18, {
            let class = source.class();
            match job {
                Job::Set(set) => {
                    passes(&checks(class, set.count_ones() as usize), &self.single(source, seeds, set)?)
                }
                Job::From(first) => self.each(source, seeds, first, &mut Checker(checks(class, class.t()))),
            }
        })
    }

    /// Hands each rest of a piece of the walk to the visitor. The table of sums has one line for each set of further
    /// idle parties, by size and then in colexicographic order from the highest party, so that the lines for the
    /// parties above any party come first in each size.
    fn each<V: Visitor>(
        &self,
        source: &Source,
        seeds: &Seeds,
        first: u32,
        visitor: &mut V,
    ) -> Result<u64, Fail> {
        let (class, size) = (source.class(), self.whole.len());
        let (all, count) = (sets::all(class.n()), first.count_ones() as usize);
        if first == 0 || first & !all != 0 || first >> self.i & 1 == 1 || count >= class.m() {
            return Err(Fail::Form);
        }
        let (w, left) = (class.weights(class.t()).ok_or(Fail::Form)?, class.m() - 1 - count);
        let mut free = sets::members(above(class, self.i, first));
        free.reverse();
        let (mut x, mut good) = (Zeroizing::new(vec![[0; 256]; class.polys()]), true);
        let (mut lines, mut fits) = (Vec::with_capacity(left + 1), true);
        for s in 0..left + 1 {
            let mut line = Zeroizing::new(Vec::new());
            fits = fits && zeros(&mut line, size * choose(free.len(), s));
            let mut places = if s == 0 { 0 } else { sets::all(s) };
            for at in 0..if fits { choose(free.len(), s) } else { 0 } {
                let (list, mut with) = (sets::members(places), 0);
                for a in 0..list.len() {
                    with |= 1 << free[list[a]];
                }
                let sum = &mut line[size * at..size * (at + 1)];
                good &= larges(source, seeds, w, (self.i, with, first), &mut x, sum);
                places = next(places);
            }
            lines.push(line);
        }
        if !fits {
            return Err(Fail::Memory);
        }
        if !good {
            return Err(Fail::Draw);
        }
        self.walk(class, first, &free, &lines, &self.start(class, first), visitor)
    }

    /// All sets whose idle parties begin with these. Line s holds the sums for s further parties among free.
    fn walk<V: Visitor>(
        &self,
        class: &Class,
        idle: u32,
        free: &[usize],
        lines: &[Zeroizing<Vec<i32>>],
        small: &[i64],
        visitor: &mut V,
    ) -> Result<u64, Fail> {
        if lines.len() == 1 {
            return visitor.see(idle, &rounded(class, small, &lines[0]));
        }
        self.onward(class, (idle, lines.len() - 2, 0), free, lines, small, visitor)
    }

    /// For (idle, p, seen), those whose next idle party stands at place p or later, counted on from seen.
    fn onward<V: Visitor>(
        &self,
        class: &Class,
        at: (u32, usize, u64),
        free: &[usize],
        lines: &[Zeroizing<Vec<i32>>],
        small: &[i64],
        visitor: &mut V,
    ) -> Result<u64, Fail> {
        let (idle, p, seen) = at;
        if p >= free.len() {
            return Ok(seen);
        }
        let more = self.under(class, idle, &free[..p + 1], lines, small, visitor)?;
        self.onward(class, (idle, p + 1, seen + more), free, lines, small, visitor)
    }

    /// Those whose next idle party is the last of free.
    fn under<V: Visitor>(
        &self,
        class: &Class,
        idle: u32,
        free: &[usize],
        lines: &[Zeroizing<Vec<i32>>],
        small: &[i64],
        visitor: &mut V,
    ) -> Result<u64, Fail> {
        let p = free.len() - 1;
        let (child, mut sum) = (below(lines, small.len(), p)?, Zeroizing::new(small.to_vec()));
        self.more(class, &mut sum, idle, free[p]);
        self.walk(class, idle | 1 << free[p], &free[..p], &child, &sum, visitor)
    }
}

/// Fills an empty line with zeros. False, with the line still empty, if the allocator refuses.
fn zeros(line: &mut Vec<i32>, count: usize) -> bool {
    let fits = line.try_reserve_exact(count).is_ok();
    if fits {
        line.resize(count, 0);
    }
    fits
}

/// The same with these values.
fn copied(line: &mut Vec<i32>, x: &[i32]) -> bool {
    let fits = line.try_reserve_exact(x.len()).is_ok();
    if fits {
        line.extend_from_slice(x);
    }
    fits
}

/// The lines for the parties before place p, once the party at p is idle too.
fn below(lines: &[Zeroizing<Vec<i32>>], size: usize, p: usize) -> Result<Vec<Zeroizing<Vec<i32>>>, Fail> {
    let (mut child, mut fits) = (Vec::with_capacity(lines.len() - 1), true);
    for s in 0..lines.len() - 1 {
        let (count, from) = (size * choose(p, s), size * choose(p, s + 1));
        let mut line = Zeroizing::new(Vec::new());
        fits = fits && copied(&mut line, &lines[s][..count]);
        for c in 0..line.len() {
            line[c] = line[c].wrapping_add(lines[s + 1][from + c]);
        }
        child.push(line);
    }
    if fits { Ok(child) } else { Err(Fail::Memory) }
}

/// Adds the copies of the large set of i and these idle parties, under their weight less its 24 low bits.
fn large(
    source: &Source,
    seeds: &Seeds,
    w: &Weights,
    of: (usize, u32),
    x: &mut [Poly],
    sum: &mut [i32],
) -> bool {
    let (class, (i, idle)) = (source.class(), of);
    let (set, mut good) = (idle | 1 << i, true);
    let z = set.count_ones() as usize;
    if z > class.small() {
        let (list, weight) = (sets::windows(set, class.h()), (w[z - 1][0] >> BITS) as i32);
        for at in 0..list.len() {
            if list[at] >> i & 1 == 1 {
                good &= source.draw(i, seeds, set, list[at], x);
                for c in 0..sum.len() {
                    sum[c] = sum[c].wrapping_add(weight.wrapping_mul(x[c / 256][c % 256]));
                }
            }
        }
    }
    good
}

/// For (i, with, among), adds those of all subsets of the parties in among, each joined with the parties in with.
fn larges(
    source: &Source,
    seeds: &Seeds,
    w: &Weights,
    of: (usize, u32, u32),
    x: &mut [Poly],
    sum: &mut [i32],
) -> bool {
    let (i, with, among) = of;
    let (mut part, mut good) = (among, large(source, seeds, w, (i, with), x, sum));
    while part != 0 {
        good &= large(source, seeds, w, (i, with | part), x, sum);
        part = (part - 1) & among;
    }
    good
}

/// D times the rest: both sums over 2^29 kappa-bar, rounded to the nearest with ties upward. The quotient by
/// kappa-bar is a product, and the lift makes its argument positive and below 2^32.
fn rounded(class: &Class, small: &[i64], large: &[i32]) -> Rest {
    let (bar, shift) = (class.kappa_bar(), BITS + GRID);
    let (inverse, lift) = ((1u128 << 64).div_ceil(bar as u128), bar << 28);
    let mut x = vec![[0i64; 256]; class.polys()];
    for c in 0..small.len() {
        let sum = small[c].wrapping_add((large[c] as i64) << BITS).wrapping_add(bar << (shift - 1));
        let up = (sum >> shift).wrapping_add(lift) as u64 as u128;
        x[c / 256][c % 256] = ((up.wrapping_mul(inverse) >> 64) as i64).wrapping_sub(1 << 28);
    }
    Rest { x, scale: class.scale() }
}

/// The numbers of the key check at each listed row of this size.
fn checks(class: &Class, size: usize) -> Vec<(rows::Row, Derived)> {
    let (listed, mut out) = (class.rows(), Vec::new());
    for x in 0..listed.len() {
        if listed[x].core.signers == size {
            out.push((listed[x], rows::follows(&listed[x]).check));
        }
    }
    out
}

/// The next number with as many ones.
fn next(x: u32) -> u32 {
    if x == 0 {
        return 0;
    }
    let low = x & x.wrapping_neg();
    let up = x + low;
    up | ((x ^ up) / low) >> 2
}

trait Visitor {
    fn see(&mut self, idle: u32, rest: &Rest) -> Result<u64, Fail>;
}

struct Checker(Vec<(rows::Row, Derived)>);

impl Visitor for Checker {
    fn see(&mut self, _idle: u32, rest: &Rest) -> Result<u64, Fail> {
        passes(&self.0, rest)
    }
}

fn passes(checks: &[(rows::Row, Derived)], rest: &Rest) -> Result<u64, Fail> {
    if checks.is_empty() {
        return Err(Fail::Form);
    }
    let mut good = true;
    for x in 0..checks.len() {
        good = good && holds(&checks[x].0, &checks[x].1, rest);
    }
    if good { Ok(1) } else { Err(Fail::Check) }
}

/// Whether the rest passes the key check at this row and is not too short. It keeps a frame of its own, so that the
/// frames of the walk stay small.
#[inline(never)]
fn holds(row: &rows::Row, numbers: &Derived, rest: &Rest) -> bool {
    let Ok((mut kappa, mut gamma)) = key::design(&row.core, numbers, rest) else { return false };
    kappa.zeroize();
    gamma.zeroize();
    !keys::thin(row, rest)
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Until(usize, usize);

    impl Visitor for Until {
        fn see(&mut self, _idle: u32, _rest: &Rest) -> Result<u64, Fail> {
            self.1 += 1;
            if self.1 == self.0 { Err(Fail::Check) } else { Ok(1) }
        }
    }

    /// The first refusal ends the walk and the list of rows, at each place.
    #[test]
    fn the_first_refusal_wins() {
        let class = Class::of(&keys::List::new(&[148], &[]).unwrap()).unwrap();
        let shared = (0..class.seeds()).map(|x| [x as u8 + 1; 32]).collect();
        let (source, seeds) =
            (Source::new(&class, &[1; 64], &[2; 64]), Seeds { own: Box::new([99; 32]), shared });
        let sums = Sums::gather(&source, 0, &seeds).unwrap();
        for place in 1..30 {
            let mut visitor = Until(place, 0);
            let got = sums.each(&source, &seeds, 0b10, &mut visitor);
            assert_eq!((got, visitor.1), if place > 28 { (Ok(28), 28) } else { (Err(Fail::Check), place) });
        }
        let (rest, good) = (sums.single(&source, &seeds, 0b111_1111).unwrap(), checks(&class, 7)[0]);
        let mut bad = good;
        bad.0.groups[1] *= 3;
        assert_eq!(passes(&[good, good, good], &rest), Ok(1));
        for list in [[bad, good, good], [good, bad, good], [good, good, bad]] {
            assert_eq!(passes(&list, &rest), Err(Fail::Check));
        }
    }
}
