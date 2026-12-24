//! Tools for moves of cheaters.
use super::programs::Products;
use super::{End, Moves, Play, Turn, batch, dealt};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::keccak::Stream;
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::keys::Terms;
use seed_engine::program::{Place, Ring, Wire, members};
use seed_engine::run::Run;
use seed_engine::small::Small;
use seed_engine::wire;

pub const SEEDS: Seeds = Seeds::Fixed("attacks");
pub const NOBODY: fn(usize, &mut Run) = |_, _| {};
pub use super::Hook;

pub fn play(terms: &Terms, play: &dyn Play, number: u64, moves: Moves) -> End {
    batch(&mut Meter::new(terms.n), &dealt(terms, SEEDS), play, SEEDS, number, moves)
}

/// The same move under all rules, where no honest target may pass, and without the dropped rules, where one
/// must pass in some run. It gives that run. The last f preparers cheat.
pub fn pair<'a>(
    terms: &Terms,
    program: &dyn Play,
    dropped: u64,
    runs: u64,
    enter: Hook,
    alter: Option<Hook>,
    lie: &dyn Fn() -> Box<dyn FnMut(Turn) + 'a>,
) -> End {
    let (targets, preparers) = (program.plan().targets(), members(program.plan().parties().preparers));
    let cheaters = &preparers[preparers.len() - terms.f..];
    let honest: Vec<_> = (0..targets.len()).filter(|&r| !cheaters.contains(&targets[r])).collect();
    let with = |rules, number| play(terms, program, number, Moves { rules, enter, alter, lie: &mut lie() });
    assert!((0..runs).all(|number| with(0, number).passed(&honest) == 0), "the move passes under all rules");
    (0..runs).map(|number| with(dropped, number)).find(|end| end.passed(&honest) > 0).expect("the move works")
}

pub fn xor(into: &mut [u8], x: &[u8]) {
    into.iter_mut().zip(x).for_each(|(a, b)| *a ^= b);
}

/// Changes the reply of a place toward one target or toward all that get it.
pub fn change(
    program: &dyn Play,
    place: Place,
    to: Option<usize>,
    by: impl Fn(&mut [u8]),
) -> impl FnMut(Turn) {
    let plan = program.plan();
    move |turn: Turn| {
        for (rank, v) in plan.targets().into_iter().enumerate() {
            if turn.step == plan.round(place)
                && to.is_none_or(|to| to == v)
                && !plan.reply_at(place, v).is_empty()
            {
                by(&mut turn.replies[rank][plan.reply_at(place, v)]);
            }
        }
    }
}

/// Flips bits in the reply that gives a kept wire: two in 1 byte, all in 50 bytes, and else the first 40.
pub fn flips(program: &dyn Play, w: Wire) -> impl FnMut(Turn) {
    change(program, program.plan().place_of(w), None, |b| match b.len() {
        1 => b[0] ^= 3,
        50 => b.iter_mut().for_each(|x| *x = !*x),
        _ => b[..5].iter_mut().for_each(|x| *x = !*x),
    })
}

/// Changes each residue in the reply of a place.
pub fn residues(program: &dyn Play, place: Place, count: usize, by: fn(u32) -> u32) -> impl FnMut(Turn) {
    change(program, place, None, move |b| {
        let (values, mut out) = (wire::take_residues(b, count).unwrap(), Vec::new());
        wire::put_values(&mut out, &values.into_iter().map(by).collect::<Vec<_>>(), 23);
        b.copy_from_slice(&out);
    })
}

/// The coins of round r if they do not read the reply.
pub fn ahead(r: usize, before: &Digest) -> Stream {
    hash::close(hash::chain(r, before)).1
}

/// The weights at holder j of the values at 0 and at two other holders, for polynomials of degree two.
pub fn weights(e: Small, j: usize, others: [usize; 2]) -> [K; 3] {
    let points = [0, others[0] as u8 + 1, others[1] as u8 + 1];
    [0, 1, 2].map(|i| {
        let factor = |m: usize| e.mul((j as u8 + 1) ^ points[m], e.inverse(points[i] ^ points[m]));
        K::embed(e, e.mul(factor((i + 1) % 3), factor((i + 2) % 3)))
    })
}

/// A subset of the rows whose sum over GF(2) is the wanted element, as the bits of an element.
pub fn solve(rows: &[K], want: K) -> Option<K> {
    let top = |x: &K| (0..256).rev().find(|i| x.0[i / 64] >> (i % 64) & 1 == 1);
    let mut base: Vec<Option<(K, K)>> = vec![None; 256];
    for (i, &row) in rows.iter().chain([&want]).enumerate() {
        let (mut row, mut used) = (row, K::ZERO);
        if i < rows.len() {
            used.0[i / 64] |= 1 << (i % 64);
        }
        while let Some((other, more)) = top(&row).and_then(|t| base[t]) {
            (row, used) = (row.plus(&other), used.plus(&more));
        }
        match (top(&row), i < rows.len()) {
            (Some(t), true) => base[t] = Some((row, used)),
            (None, false) => return Some(used),
            _ => {}
        }
    }
    None
}

/// The error of the check of one layer of products with one group, whose first bits were flipped.
pub struct Error<'a> {
    program: &'a Products,
    flip: bool,
    /// The weight of the group, the error after round 1, and after the levels so far.
    pub weight: K,
    pub first: K,
    pub now: K,
    coins: Vec<K>,
}

impl<'a> Error<'a> {
    pub fn new(program: &'a Products) -> Error<'a> {
        Error { program, flip: true, weight: K::ZERO, first: K::ZERO, now: K::ZERO, coins: Vec::new() }
    }

    pub fn honest(self) -> Error<'a> {
        Error { flip: false, ..self }
    }

    /// Flips the products in round 1, and reads the coins of each round from its reply.
    pub fn follow(&mut self, turn: &mut Turn) {
        let (step, blocks) = (turn.step, self.program.plan.levels(Ring::K).1);
        let true_reply = turn.replies[0].clone();
        if step == 1 && self.flip {
            flips(self.program, self.program.z[0])(Turn {
                step,
                sent: turn.sent,
                replies: turn.replies,
                runs: turn.runs,
            });
        }
        if step == 0 || step > blocks.len() + 1 {
            return;
        }
        let before = turn.run(4).digest();
        let coin = K::draw(&mut hash::close(hash::chain(step, &before).with(&turn.replies[0])).1);
        if step == 1 {
            let mut shift = [0; 32];
            xor(&mut shift, &true_reply);
            xor(&mut shift, &turn.replies[0]);
            (self.weight, self.first) = (coin, coin.times(&K::decode(&shift)));
            self.now = self.first;
        } else {
            self.now = self.now.times(&K::basis(2 * blocks[step - 2] - 1, &coin)[0]);
            self.coins.push(coin);
        }
    }

    /// The factor with which lane a of the group enters the last value.
    pub fn folded(&self, a: usize) -> K {
        let blocks = self.program.plan.levels(Ring::K).1;
        let (mut out, mut len, mut at) = (K::basis(8, &self.coins[0])[0], 257usize, a);
        for (b, coin) in blocks.iter().zip(&self.coins).skip(1) {
            len = len.div_ceil(*b);
            out = out.times(&K::basis(*b, coin)[at / len]);
            at %= len;
        }
        out
    }
}
