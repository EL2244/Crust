//! A lock seed from a bad source (specification, section 10, step 3). Setting B at 2 of 3 with three helpers. The
//! seeds that a caller gives to a signer are known to the adversary, or they repeat. The crate hashes the lock seed g
//! from the private seed and the transcript. In the variants g comes from the caller's seed of the last nonce, alone
//! or with the transcript. Each hand-off holds one attempt, so g is drawn anew for each attempt. There is one approved
//! message. Key generation, hand-off and signing are real, and batches are dealt.
#[path = "support/random.rs"]
mod random;
#[path = "support/sides.rs"]
mod sides;
use attacks_gyre_helped::algebra::{divide, from_transform, solve};
use attacks_gyre_helped::dealer::{Batch, Tape, shown_of};
use attacks_gyre_helped::judge::{key, report};
use attacks_gyre_helped::lock::less;
use attacks_gyre_helped::world::{Keys, copy};
use gyre_helped::extension::F11;
use gyre_helped::field::{Q, add, centre, mul, of_signed, sub};
use gyre_helped::finish::unpack_mask;
use gyre_helped::hand_off::{Request, Sender, collect};
use gyre_helped::key::{E_VALUES, N1, N2, Public, V_LEN, inner, poly_of, vector};
use gyre_helped::keygen::Committee;
use gyre_helped::public_test::{offset, response, test, w1_of};
use gyre_helped::shows::apply;
use gyre_helped::sign::{Signer, digits_of, draw, unlocking};
use mldsa::ring::{intt, ntt};
use random::{Opened, open};
use sides::{Side, fit};

const GAMMA2: u32 = 261888;

/// What the coordinator holds after round 3.
struct Ended {
    opened: Opened,
    d_low: Vec<u32>,
    /// V - V*, the true values less the claims.
    error: Vec<F11>,
    /// Whether the true values pass the test.
    passes: bool,
    masked: Vec<u32>,
    locks: Vec<F11>,
}

impl Ended {
    /// The mask that two guesses of the lock seeds give.
    fn mask(&self, seeds: [F11; 2]) -> Vec<u32> {
        let pad = |j: usize| unlocking(&self.opened.session.chain(), j as u32, &seeds[j]);
        let (a, b) = (pad(0), pad(1));
        unpack_mask(&Vec::from_iter((0..a.len()).map(|c| sub(sub(self.masked[c], a[c]), b[c]))))
    }

    /// The guess of the seed of signer j from a known seed of its caller, alone or with the transcript.
    fn seed_from(&self, known: &[u8; 32], j: u32, alone: bool) -> F11 {
        draw(known, &if alone { [0; 64] } else { self.opened.session.chain() }, j)
    }

    /// The seed of signer j, from its lock and its lock key.
    fn seed(&self, j: usize, k: &[F11]) -> F11 {
        self.locks[j].minus(inner(k, &self.error))
    }
}

struct World<'a> {
    public: &'a Public,
    batch: Batch,
    senders: Vec<Sender>,
    signers: Vec<Signer>,
}

impl World<'_> {
    fn new<'a>(keys: &'a Keys, label: &str, groups: usize, count: u64) -> World<'a> {
        let mut batch = keys.dealt_batch(label, groups);
        let senders = keys.senders(&mut batch);
        let signers = keys.holders.iter().map(|k| Signer::resume(copy(&keys.public, k), count)).collect();
        World { public: &keys.public, batch, senders, signers }
    }

    /// One attempt of signers 0 and 1 on group g, with these seeds from their callers. The coordinator adds lie to its
    /// reply in round 1. In round 3 it claims the true values if truly is set, and else central ones, which pass.
    fn attempt(&mut self, g: usize, seeds: [[u8; 32]; 2], lie: &[u32], truly: bool) -> Option<Ended> {
        let (public, s) = (self.public, vec![0, 1]);
        let nonces = (0..2).map(|j| self.signers[j].nonce(&seeds[j]).unwrap()).collect();
        let request =
            Request { groups: vec![g as u32], signers: s.clone(), nonces, level: 1, senders: vec![0, 1, 2] };
        let bytes = request.encode();
        let replies: Vec<_> = self.senders.iter_mut().map(|x| x.hand_off(public, &bytes).unwrap()).collect();
        let handed = collect(public, &self.batch.rid, &shown_of(&self.batch, &[g as u32]), &bytes, &replies);
        let handed = handed.unwrap();
        (0..2).for_each(|j| assert!(self.signers[j].take(public, &handed.takes[j]).is_ok()));
        let mut opened = open(public, &handed, (0, 0), &mut self.signers, lie).unwrap();
        let (d_low, o) = (handed.d_low[0][0].clone(), &opened);
        let passes = test(&d_low, &w1_of(&d_low, &digits_of(&o.e)), &o.psi, &o.psi2, &public.ct0(&o.c_hat));
        let (a, b) =
            if truly { (o.psi.clone(), o.psi2.clone()) } else { (vec![Q / 2; N1], vec![16 * GAMMA2; N2]) };
        let e: Vec<u32> = (0..E_VALUES).map(|c| sub(o.e[c], lie.get(c).copied().unwrap_or(0))).collect();
        let error = less(&vector(&e, &o.psi, &o.psi2), &vector(&o.e, &a, &b));
        let three = opened.session.claim_two(public, &a, &b).unwrap().0;
        let replies: Vec<_> = self.signers[..2].iter_mut().map(|p| p.round3(public, &three)).collect();
        let replies = replies.into_iter().collect::<Result<Vec<_>, _>>().ok()?;
        let (masked, locks) = opened.session.locks(&replies).unwrap();
        Some(Ended { opened, d_low, error, passes, masked, locks })
    }

    /// True attempts from group first on, up to the first pass, at which each lock shows its seed.
    fn pass(&mut self, first: usize, seeds: impl Fn(usize) -> [[u8; 32]; 2]) -> (usize, Ended) {
        (first..).find_map(|g| Some((g, self.attempt(g, seeds(g), &[], true)?))).unwrap()
    }

    /// Runs count attempts from group first on with central claims. The judge counts those whose true values fail the
    /// test, and those among them on which the guess of both seeds gives the true mask.
    fn masks(
        &mut self,
        first: usize,
        count: usize,
        seeds: impl Fn(usize) -> [[u8; 32]; 2],
        guess: impl Fn(usize, &Ended) -> [F11; 2],
    ) -> String {
        let (mut rejected, mut shown) = (0, 0);
        for g in first..first + count {
            let ended = self.attempt(g, seeds(g), &[], false).unwrap();
            if !ended.passes {
                rejected += 1;
                shown += usize::from(ended.mask(guess(g, &ended)) == self.batch.lanes[g][0].m);
            }
        }
        format!("the mask opens on {shown} of {rejected} rejected attempts")
    }
}

fn generate() -> Keys {
    Keys::generate(&Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap(), "lock seed")
}

/// The seed of a named source at its g-th draw.
fn source(name: &str, g: usize) -> [u8; 32] {
    Tape::new(name, g as u64).bytes()
}

/// Whether a known seed alone gives the lock seed of signer 0, as one true pass shows. The probe runs on counts of its
/// own, and only this bit is kept.
fn alone(keys: &Keys) -> bool {
    let (g, ended) = World::new(keys, "probe", 40, 1 << 40).pass(0, |g| [source("probe", g), [0; 32]]);
    ended.locks[0] == ended.seed_from(&source("probe", g), 0, true)
}

/// Holder 1 is corrupt and reads its own seed from its lock. The source of signer 0 is known.
#[test]
fn a_known_source_beside_a_corrupt_signer() {
    let keys = generate();
    let (alone, k1) = (alone(&keys), keys.holders[1].k());
    let outcome = World::new(&keys, "known", 40, 0).masks(
        0,
        40,
        |g| [source("known", g), source("other", g)],
        |g, ended| [ended.seed_from(&source("known", g), 0, alone), ended.seed(1, k1)],
    );
    report("one corrupt, one known source", &outcome, "the mask opens on 0 of 35 rejected attempts");
}

/// The source of signer 0 is stuck on a hidden value. A true pass shows its lock seed, which the coordinator keeps.
#[test]
fn a_stuck_source_beside_a_corrupt_signer() {
    let keys = generate();
    let (mut world, seeds) =
        (World::new(&keys, "stuck", 80, 0), |g| [source("hidden", 0), source("other", g)]);
    let shown = world.pass(0, seeds).1.locks[0];
    let outcome = world.masks(40, 40, seeds, |_, ended| [shown, ended.seed(1, keys.holders[1].k())]);
    report("one corrupt, one stuck source", &outcome, "the mask opens on 0 of 33 rejected attempts");
}

/// The solution of n equations in n unknowns of the field of the locks, if it is fixed.
fn solve_locks(mut rows: Vec<Vec<F11>>, n: usize) -> Option<Vec<F11>> {
    for c in 0..n {
        let p = (c..rows.len()).find(|&r| rows[r][c] != F11::ZERO)?;
        rows.swap(c, p);
        let over = divide(F11::of(1), rows[c][c])?;
        let pivot: Vec<F11> = rows[c][c..].iter().map(|v| v.times(over)).collect();
        for row in rows.iter_mut() {
            let f = row[c];
            row[c..].iter_mut().zip(&pivot).for_each(|(v, p)| *v = v.minus(f.times(*p)));
        }
        rows[c][c..].copy_from_slice(&pivot);
    }
    Some(rows[..n].iter().map(|r| r[n]).collect())
}

/// Nobody is corrupt. Each false report gives one equation on the last n elements of K_j, if the guess of the seed of
/// signer j is right. The first 28 elements stand against E, so only a lie in round 1 reaches them, and only such a
/// lie needs them. It gives the coordinator's guess of K_j, with zeros before the last n elements.
fn lock_key(
    world: &mut World,
    (first, n, j): (usize, usize, usize),
    seeds: impl Fn(usize) -> [[u8; 32]; 2],
    guess: impl Fn(usize, &Ended) -> F11,
) -> Vec<F11> {
    let mut rows = Vec::new();
    for g in first..first + n {
        let lie = Tape::new("lie", g as u64).values(if n > 256 { E_VALUES } else { 0 });
        let ended = world.attempt(g, seeds(g), &lie, false).unwrap();
        rows.push([&ended.error[V_LEN - n..], &[ended.locks[j].minus(guess(g, &ended))]].concat());
    }
    [vec![F11::ZERO; V_LEN - n], solve_locks(rows, n).unwrap()].concat()
}

#[test]
fn lock_keys_show_one_by_one_and_add_up() {
    let keys = generate();
    let (mut world, alone) = (World::new(&keys, "keys", 700, 0), alone(&keys));
    let right = |k: &[F11], j: usize| {
        format!("{} elements are right", (0..V_LEN).filter(|&p| k[p] == keys.holders[j].k()[p]).count())
    };
    let (hidden, none) = (|g| source("hidden", g), "0 elements are right");
    let known = |g, ended: &Ended| ended.seed_from(&source("known", g), 0, alone);
    let k0 = lock_key(&mut world, (0, 284, 0), |g| [source("known", g), hidden(g)], known);
    report("K_0 from 284 false reports, its source known", &right(&k0, 0), none);
    let stuck = |g| [hidden(g), source("stuck", 0)];
    let shown = world.pass(300, stuck).1.locks[1];
    let k1 = lock_key(&mut world, (340, 256, 1), stuck, |_, _| shown);
    report("K_1 from a pass and 256 false reports, its source stuck", &right(&k1, 1), none);
    let good = |g| [hidden(2 * g), hidden(2 * g + 1)];
    let one = world.masks(620, 40, good, |_, ended| [ended.seed(0, &k0), ended.locks[1]]);
    report("two good sources, K_0 alone", &one, "the mask opens on 0 of 36 rejected attempts");
    let both = world.masks(660, 40, good, |_, ended| [ended.seed(0, &k0), ended.seed(1, &k1)]);
    report("two good sources, K_0 and K_1", &both, "the mask opens on 0 of 34 rejected attempts");
}

/// What an open mask shows. If psi has not wrapped, z gives 16 m' + u, and w1 = u - X modulo 16 then tells whether
/// psi' + 16 c s2 has left the window [o, o + q) of X. Near an end of it, this is the side of a known threshold on
/// which a coefficient of c s2 lies. Thresholds beyond 80 say next to nothing and are left out. It gives false, and no
/// side, if 16 m' + u leaves its range: then the mask is false or psi has wrapped.
fn sides_of(public: &Public, ended: &Ended, m: &[u32], out: &mut [Vec<Side>]) -> bool {
    let o = &ended.opened;
    let z: Vec<u32> = response(&o.psi, m).iter().map(|&v| of_signed(v.into())).collect();
    let (az, ct) = (apply(&public.stock().a, &z), public.ct(&o.c_hat));
    let low = |n: usize| centre(sub(o.psi2[n], mul(16, add(sub(az[n], ct[n]), GAMMA2))));
    let low: Vec<i64> = (0..N2).map(low).collect();
    if low.iter().any(|v| !(-144..144).contains(v)) {
        return false;
    }
    let (w1, mut c, q) = (w1_of(&ended.d_low, &digits_of(&o.e)), o.c_hat, i64::from(Q));
    intt(&mut c);
    for n in 0..N2 {
        let above = (i64::from(o.psi2[n]) - offset(ended.d_low[n])).rem_euclid(q);
        let lift = above + offset(ended.d_low[n]);
        let wrapped = (low[n] - i64::from(w1[n]) - lift).rem_euclid(16) != 0;
        if above < 16 * 80 {
            out[n / 256].push(Side::new(&c, n % 256, -(above / 16) as f64 - 0.5, !wrapped));
        } else if q - above <= 16 * 80 {
            out[n / 256].push(Side::new(&c, n % 256, ((q - above + 15) / 16) as f64 - 0.5, wrapped));
        }
    }
    true
}

/// s1 from t and five polynomials of s2, for the choice of five that makes it short.
fn from_s2(public: &Public, s2: &[Vec<i64>]) -> Option<Vec<u32>> {
    let mut rest = [0, 1, 2, 3, 4, 5].map(|r| poly_of(public.t(), r));
    for r in 0..6 {
        (0..256).for_each(|n| rest[r][n] = sub(rest[r][n], of_signed(s2[r][n])));
        ntt(&mut rest[r]);
    }
    (0..6).find_map(|left| {
        let row = |r: usize, p: usize| {
            (0..5).map(|i| public.stock().a.rows[r][i][p]).chain([rest[r][p]]).collect::<Vec<_>>()
        };
        let slot = |p: usize| solve((0..6).filter(|&r| r != left).map(|r| row(r, p)).collect(), 5);
        let slots: Vec<_> = (0..256).map(slot).collect::<Option<_>>()?;
        let s1 = from_transform(&Vec::from_iter((0..N1).map(|n| slots[n % 256][n / 256][0])));
        s1.iter().all(|&v| centre(v).abs() <= 4).then_some(s1)
    })
}

const THREADS: usize = 4;
const GROUPS: usize = 256;

/// The first play at length, on dealt batches of 256 groups. Four batches run side by side, each on signers that start
/// from a count of their own. The adversary gives up if no mask of a batch passes its test. The counts leave out the
/// few attempts of the probe, and take in the attempts that pass, which show nothing.
#[test]
#[ignore = "with the change it takes about 10 core-minutes"]
fn open_masks_give_the_key() {
    let keys = generate();
    let (public, mut all, mut batches, alone) = (&keys.public, vec![Vec::new(); 6], 0, alone(&keys));
    let run = |b: usize| {
        let mut world = World::new(&keys, &format!("long {b}"), GROUPS, (b * GROUPS) as u64);
        let (mut out, mut read) = (vec![Vec::new(); 6], false);
        for g in 0..GROUPS {
            let seed = source("known", b * GROUPS + g);
            let ended = world.attempt(g, [seed, [0; 32]], &[], false).unwrap();
            let m = ended.mask([ended.seed_from(&seed, 0, alone), ended.seed(1, keys.holders[1].k())]);
            read |= sides_of(public, &ended, &m, &mut out);
        }
        read.then_some(out)
    };
    let shut = "no mask of a batch passes, so the adversary gives up";
    for count in [4 << 14, 8 << 14, 9 << 14, 10 << 14, 11 << 14, 12 << 14] {
        while batches * GROUPS < count {
            let turn: Option<Vec<_>> = std::thread::scope(|scope| {
                let runs: Vec<_> =
                    (batches..batches + THREADS).map(|b| scope.spawn(move || run(b))).collect();
                runs.into_iter().map(|r| r.join().unwrap()).collect()
            });
            let Some(turn) = turn else { return report("one corrupt, one known source", shut, shut) };
            turn.into_iter().for_each(|out| all.iter_mut().zip(out).for_each(|(a, b)| a.extend(b)));
            batches += THREADS;
        }
        let s1 = from_s2(public, &Vec::from_iter(all.iter().map(|s| fit(s))));
        let verdict = s1.as_ref().map_or("the fit gives no short s1", |s1| key(public.pk(), s1));
        let sides: usize = all.iter().map(Vec::len).sum();
        report("one corrupt, one known source", &format!("{count} attempts, {sides} sides: {verdict}"), shut);
        if s1.is_some() {
            return;
        }
    }
}
