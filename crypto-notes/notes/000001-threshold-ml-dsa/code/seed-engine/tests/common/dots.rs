//! A program of dots, with a check of its outputs against the values in the clear.
use super::{End, Play, bit};
use seed_engine::keys::Terms;
use seed_engine::program::{Dot, Family, Form, Parties, Plan, Program, Public, Ring, View, Wire, members};
use seed_engine::run::Run;
use seed_engine::{Abort, Set, fp};

/// outer, rows, cols, inner, the entries of both wires, and start, row and step of both sides.
pub type Shape = ([usize; 4], [usize; 2], [[isize; 3]; 2]);

pub const SHAPES: [Shape; 11] = [
    ([1, 3, 5, 70], [210, 350], [[0, 70, 1], [0, 70, 1]]),
    ([4, 9, 26, 40], [360, 1040], [[0, 40, 1], [0, 1, 26]]),
    ([7, 2, 13, 11], [11, 9], [[0, 0, 1], [0, 1, -1]]),
    ([32, 5, 3, 9], [50, 27], [[3, 9, 1], [26, -9, -1]]),
    ([36, 4, 26, 12], [48, 312], [[0, 12, 1], [0, 12, 1]]),
    ([64, 1, 9, 9], [9, 7], [[0, 0, 1], [0, 1, -1]]),
    ([300, 1, 26, 9], [9, 26], [[0, 0, 1], [0, 1, -1]]),
    ([26, 1, 1, 24], [24, 24], [[0, 0, 1], [0, 0, 1]]),
    ([5, 1, 1, 1], [1, 1], [[0, 0, 0], [0, 0, 0]]),
    ([1, 24, 17, 32], [768, 544], [[0, 32, 1], [0, 32, 1]]),
    ([2, 27, 3, 4], [108, 12], [[0, 4, 1], [0, 4, 1]]),
];
/// Columns that fill more than one word.
pub const WIDE: [Shape; 4] = [
    ([6, 96, 26, 30], [2880, 780], [[0, 30, 1], [0, 30, 1]]),
    ([2, 257, 3, 4], [1028, 12], [[0, 4, 1], [0, 4, 1]]),
    ([3, 2, 200, 5], [10, 1000], [[0, 5, 1], [0, 5, 1]]),
    ([70, 1, 256, 2], [2, 512], [[0, 0, 1], [0, 2, 1]]),
];

pub fn dot(shape: &Shape, left: Wire, right: Wire) -> Dot {
    let ([outer, rows, cols, inner], _, [a, b]) = *shape;
    let view = |wire, [start, row, step]: [isize; 3]| View { wire, start, row, step };
    Dot { left: view(left, a), right: view(right, b), outer, rows, cols, inner }
}

/// A kept dot, and an open one with a linear part.
pub struct Part {
    pub slot: usize,
    pub dot: Dot,
    pub kept: Wire,
    pub linear: Wire,
    pub shown: Public,
}

pub struct Dots {
    pub terms: Terms,
    pub ring: Ring,
    pub plan: Plan,
    pub parts: Vec<Part>,
}

pub fn parties(t: &Terms, folds: bool) -> Parties {
    let preparers = (1 << t.n) - 1;
    Parties { preparers, outsiders: 0, wide: preparers, narrow: (1 << (t.f + 1)) - 1, folds }
}

impl Dots {
    /// Shape i lies in slot i modulo the slots. A plain product of this many lanes stands beside the dots.
    pub fn new(t: &Terms, ring: Ring, folds: bool, shapes: &[Shape], plain: usize) -> Dots {
        let all = parties(t, folds);
        let (mut p, mut parts) = (Program::new(t, all), Vec::new());
        if plain > 0 {
            let [x, y] = [0; 2].map(|_| p.source(Family::All, ring, plain));
            p.keep(Form::product(x, y, None), all.wide, 0);
        }
        for (i, shape) in shapes.iter().enumerate() {
            p.turn_to(i % t.slots);
            let [left, right] = shape.1.map(|count| p.source(Family::All, ring, count * shape.0[0]));
            let dot = dot(shape, left, right);
            let kept = p.keep_dot(dot, all.wide, i % 2);
            let linear = p.source(Family::All, ring, p.count(kept));
            let shown = p.open_dot(dot, Some(linear), all.wide, 0);
            [left, right, kept, linear].iter().for_each(|&w| p.output(w));
            parts.push(Part { slot: i % t.slots, dot, kept, linear, shown });
        }
        Dots { terms: *t, ring, plan: p.finish().unwrap(), parts }
    }

    fn read(&self, end: &End, s: usize, w: Wire, from: Set) -> Vec<u32> {
        let (e, count) = (self.terms.small(), self.plan.count(w));
        if self.ring == Ring::Short {
            let term = |j, i| fp::mul(fp::lagrange_at(from, j, s), end.run(j).residues(w)[i]);
            let sum = |i| members(from).iter().fold(0, |x, &j| fp::add(x, term(j, i)));
            let out: Vec<_> = (0..count).map(sum).collect();
            ct::open_slice(&out);
            return out;
        }
        let (words, mut sum) = (count.div_ceil(64), vec![0; end.run(0).bits(w).len()]);
        for j in members(from) {
            e.add_scaled(&mut sum, end.run(j).bits(w), words, e.lagrange_at(from, j, self.terms.slot(s)));
        }
        ct::open_slice(&sum);
        assert!(sum[words..].iter().all(|&x| x == 0), "a value is no bit");
        (0..count).map(|i| bit(&sum, i)).collect()
    }

    /// The false kept values and the false opened values.
    pub fn wrong(&self, end: &End) -> (usize, usize) {
        let (from, mut out, modulus) = ((1 << (self.terms.f + 1)) - 1, (0, 0), [2, fp::MOD]);
        let modulus = modulus[(self.ring == Ring::Short) as usize];
        for p in &self.parts {
            let (d, read) = (p.dot, |w| self.read(end, p.slot, w, from));
            let (x, y, kept, linear) = (read(d.left.wire), read(d.right.wire), read(p.kept), read(p.linear));
            let at = |v: &[u32], s: View, i: usize, b: usize, o| {
                let entry = usize::try_from(s.start + i as isize * s.row + b as isize * s.step).ok();
                entry.and_then(|e| v.get(e * d.outer + o)).map_or(0, |x| *x)
            };
            for l in 0..kept.len() {
                let (r, c, o) = (l / d.outer / d.cols, l / d.outer % d.cols, l % d.outer);
                let term = |b| at(&x, d.left, r, b, o) * at(&y, d.right, c, b, o);
                let sum = (0..d.inner).fold(0, |s, b| (s + term(b)) % modulus);
                let shown = match self.ring {
                    Ring::Bit => bit(end.run(0).public_bits(p.shown), l),
                    _ => end.run(0).public_residues(p.shown)[l],
                };
                out.0 += (kept[l] != sum) as usize;
                out.1 += (shown != (sum + linear[l]) % modulus) as usize;
            }
        }
        out
    }
}

impl Play for Dots {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, _: usize, _: &mut Run) -> Result<(), Abort> {
        Ok(())
    }
}
