//! Plays against five of the rules that the proof says must not be dropped (section 4), on sessions and programs with
//! no channel. Each play fails under all rules. It works if the driver leaves a value out of a digest, or hands the
//! players the pad of the two honest parties that the rule adds. The coordinator and the parties 1 and 2 are corrupt.
#[allow(dead_code)]
#[path = "common/session.rs"]
mod common;
#[allow(dead_code)]
#[path = "common/coins.rs"]
mod dealt;
use common::{World, plan};
use dealt::{Dealt, FAR};
use glaze_lasting_levers::beside;
use glaze_lasting_levers::claims::Lanes;
use glaze_lasting_levers::class::Class::{self, A, HashedA};
use glaze_lasting_levers::draws::Draws;
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::inner::{Label, Use, Vectors, inner};
use glaze_lasting_levers::layout::Layout;
use glaze_lasting_levers::matrix::Matrix;
use glaze_lasting_levers::pairs::{Pairs, draw_p};
use glaze_lasting_levers::params::{ERROR, Form};
use glaze_lasting_levers::ring;
use glaze_lasting_levers::samples;
use glaze_lasting_levers::session::{self, Plan, Session, Step, upload_context};
use glaze_lasting_levers::zq::{self, Zq};
use harness::seed::fixed;
use mldsa::keccak::Xof;
use moulin_core::field::{Fp, P};
use moulin_core::secret::Secret;
use moulin_mpc::channel::Landed;
use moulin_mpc::parties::Parties;
use moulin_mpc::ring::I192;
use moulin_mpc::task::Kind;
use moulin_mpc::wire::{Vector, read_long};
use num_bigint::BigInt;
use std::cell::RefCell;
use std::ops::{Mul, Sub};

const SET: [usize; 3] = [0, 2, 7];
const SLOTS: usize = 512;
const SID: [u8; 64] = [2; 64];
/// The digest after the nonces, and the bytes of toss 1.
const FIRST: [u8; 64] = [3; 64];
const TOSS: [u8; 64] = [4; 64];
/// The place at which the coordinator shifts the sum of samples, and by how many units of 2^59.
const AT: usize = 300;
const LONG: u128 = 1 << 40;

type Digest = [u8; 64];

fn hash(parts: &[&[u8]]) -> Digest {
    let mut x = Xof::labelled(b"plays");
    parts.iter().for_each(|part| x.absorb_string(part));
    x.digest64()
}

fn packed(bits: u32, values: &[u128]) -> Vec<u8> {
    let mut out = Vec::new();
    Vector::integers(values.len(), bits).write_wide(&mut out, values);
    out
}

fn added(lists: &[Vec<u128>]) -> Vec<u128> {
    (0..lists[0].len()).map(|i| lists.iter().map(|x| x[i]).sum()).collect()
}

fn draws(party: usize) -> Draws {
    Draws::new(&fixed("plays/draws", party as u64), &SID)
}

/// The number that so many units of a sample stand for, and a half unit for each sender.
fn centre(units: u128, senders: u128) -> Zq {
    Zq::from_big(I192::from_i128((2 * units + senders) as i128).shl(58))
}

/// chi by lane, and then beta.
fn weights(digest: &Digest, rows: usize) -> Vec<Zq> {
    let mut out = vec![Zq::ZERO; 3 * rows + 3];
    Zq::fill(&mut Xof::labelled(b"glaze-levers/early").with(digest).finish(), &mut out);
    out
}

/// Three sessions at 3 of 8, on two samples whose sums come back whole.
struct Table {
    w: World,
    plan: Plan,
    sessions: Vec<Session>,
    listed: Vec<Vec<u8>>,
    samples: Vec<Vec<u128>>,
    /// By sender, the messages to its partners.
    handed: Vec<Vec<Vec<u8>>>,
}

impl Table {
    fn upload(class: Class) -> Table {
        let (w, plan) =
            (World::new(Form::small(2, 1, [1, 1]), 3, 8, 21), Plan { last: 0, ..plan(class, 2, 1) });
        let (sessions, listed, samples, handed) = Default::default();
        let mut x = Table { w, plan, sessions, listed, samples, handed };
        for party in SET {
            let (pairs, plan) = (x.pairs(party, &SET), x.plan.clone());
            let (session, listed, samples, frames) =
                Session::upload(&x.w.loaded[party], pairs, plan, &SID, &FIRST, draws(party))
                    .expect("an upload");
            x.sessions.push(session);
            x.listed.push(listed);
            x.samples.push(Vector::integers(SLOTS, 73).read_wide(&samples));
            x.handed.push(beside::read(&frames, 2).expect("frames").iter().map(|m| m.to_vec()).collect());
        }
        x
    }

    fn pairs(&self, party: usize, set: &[usize]) -> Pairs {
        Pairs::new(&self.w.members[party], set)
    }

    /// What a party adds for one pair to a share of zero, from the key of its partner.
    fn pad(&self, party: usize, partner: usize, label: &str, parts: &[&[u8]], count: usize) -> Vec<Zq> {
        let mut out = vec![Zq::ZERO; count];
        self.pairs(partner, &[party.min(partner), party.max(partner)]).add_zero_q(label, parts, &mut out);
        out.into_iter().map(|x| -x).collect()
    }

    fn landed(&self, step: Step, place: usize, common: Vec<u8>, private: Vec<u8>) -> Landed {
        let parties = Parties { kind: Kind::Batch, signers: SET.map(|j| j as u8 + 1).to_vec(), new: 0 };
        Landed::at(session::fields(step, &self.plan), parties, place, common, Secret::new(private))
    }

    /// The sums of samples, shifted by so many units at one place.
    fn sums(&self, units: u128) -> Vec<u128> {
        let mut out = added(&self.samples);
        out[AT] += units;
        out
    }

    /// The reply to Upload, and then each z as it is sent.
    fn project(&mut self, sums: &[u128], seed: &Digest) -> Vec<Vec<u128>> {
        let (c, mut out) = (self.plan.class.constants(), Vec::new());
        for p in 0..3 {
            let (landed, mut riding) = (self.landed(Step::Listed, p, self.listed.concat(), vec![]), vec![]);
            for j in (0..3).filter(|&j| j != p) {
                beside::put(&self.handed[j][p - (p > j) as usize], &mut riding);
            }
            let (s, loaded) = (&mut self.sessions[p], &self.w.loaded[SET[p]]);
            s.uploaded(loaded, &FIRST, &landed, 0, &packed(75, sums), &[], &riding).expect("all tags hold");
            out.push(Vector::integers(c.rows, c.z_bits).read_wide(&s.project(seed).expect("a z")[0]));
        }
        out
    }

    /// K3 on the sum z of each place, and the messages of the early test on the digest of that place.
    fn early(&mut self, z: [&[u128]; 3], digests: [&Digest; 3]) -> Vec<Vec<u8>> {
        let mut one = |p: usize| {
            let landed = self.landed(Step::Project, p, packed(76, z[p]), vec![]);
            self.sessions[p].projected(&landed, 0).expect("z passes K3");
            self.sessions[p].early(&self.w.loaded[SET[p]], &TOSS, digests[p]).expect("claims").remove(0)
        };
        vec![one(0), one(1), one(2)]
    }

    /// What the two honest parties answer to the messages of the early test.
    fn multiply(&mut self, sent: &[Vec<u8>], digest: &Digest) -> [Result<Vec<u8>, Abort>; 2] {
        [0, 2].map(|p| {
            let from = |j: usize| &sent[j][179 * (p - (p > j) as usize)..][..179];
            let private = Vec::from_iter((0..3).filter(|&j| j != p).map(from)).concat();
            let (landed, loaded) = (self.landed(Step::Early, p, vec![], private), &mut self.w.loaded[SET[p]]);
            let write = self.sessions[p].test_early(loaded, digest, &landed, 0)?;
            loaded.written(write)?;
            self.sessions[p].multiply(loaded)
        })
    }
}

fn big(x: Zq) -> BigInt {
    BigInt::from_signed_bytes_le(&x.value().0.map(u64::to_le_bytes).concat())
}

/// A textbook reduction on integers. A last row with a long last entry stays last, and ends near the origin.
fn reduce(b: &mut [Vec<BigInt>]) {
    let mut k = 1;
    while k < b.len() {
        // d holds the determinants of Gram matrices, and l the coefficients of Gram and Schmidt times these.
        let (mut d, mut l) = (vec![BigInt::from(1); k + 2], vec![vec![BigInt::ZERO; k + 1]; k + 1]);
        for (i, j) in (0..k + 1).flat_map(|i| (0..i + 1).map(move |j| (i, j))) {
            let mut u = b[i].iter().zip(&b[j]).map(|(x, y)| x * y).sum::<BigInt>();
            for m in 0..j {
                u = (&d[m + 1] * u - &l[i][m] * &l[j][m]) / &d[m];
            }
            *(if j < i { &mut l[i][j] } else { &mut d[i + 1] }) = u;
        }
        for j in (0..k).rev() {
            let half = if l[k][j] < BigInt::ZERO { -&d[j + 1] } else { d[j + 1].clone() };
            let c = (2 * &l[k][j] + half) / (2 * &d[j + 1]);
            b[k] = b[k].iter().zip(&b[j]).map(|(x, y)| x - &c * y).collect();
            l[k][j] -= &c * &d[j + 1];
            (0..j).for_each(|m| l[k][m] = &l[k][m] - &c * &l[j][m]);
        }
        if 4 * (&d[k + 1] * &d[k - 1] + &l[k][k - 1] * &l[k][k - 1]) >= 3 * &d[k] * &d[k] {
            k += 1;
        } else {
            b.swap(k, k - 1);
            k = (k - 1).max(1);
        }
    }
}

/// Brings the first columns of the rows to the identity.
fn solved<F, const N: usize>(mut rows: [Vec<F>; N], inverse: fn(F) -> F) -> [Vec<F>; N]
where
    F: Copy + Mul<Output = F> + Sub<Output = F>,
{
    for i in 0..N {
        let by = inverse(rows[i][i]);
        let own = Vec::from_iter(rows[i].iter().map(|&x| x * by));
        rows.iter_mut().for_each(|r| *r = Vec::from_iter(r.iter().zip(&own).map(|(&x, &y)| x - r[i] * y)));
        rows[i] = own;
    }
    rows
}

/// Six short numbers whose sum under the first weights of each lane is its goal.
fn short(chi: &[Zq], rows: usize, goals: [Zq; 3]) -> Vec<i128> {
    let r = solved([0, 1, 2].map(|l| [&chi[rows * l..rows * l + 6], &[goals[l]]].concat()), |x| x.inverse());
    let entry = |i: usize, j: usize| match (i, j) {
        (0..3, _) => (big(-Zq::ONE) + 1) * (i == j) as u8,
        (3..6, 0..3) => big(-r[j][i]),
        (6, 0..3) => big(r[j][6]),
        (6, 6) => BigInt::from(1) << 90,
        _ => BigInt::from((i == j) as u8),
    };
    let mut basis = Vec::from_iter((0..7).map(|i| Vec::from_iter((0..7).map(|j| entry(i, j)))));
    reduce(&mut basis);
    basis[6][..6].iter().map(|x| i128::try_from(x).expect("a short number")).collect()
}

/// The coordinator shifts a sum by 2^99, and moves z by a short vector that cancels this under weights on the toss.
fn fitted_z(z_in_digest: bool, fitted: bool) -> [Option<Abort>; 2] {
    let (mut x, chi) = (Table::upload(A), weights(&TOSS, 47));
    let mut z = added(&x.project(&x.sums(LONG), &TOSS));
    let goal =
        |l: usize| Matrix::read(A, &TOSS, SLOTS).back(&chi[47 * l..47 * (l + 1)])[AT] * centre(LONG, 0);
    for (r, by) in short(&chi, 47, [0, 1, 2].map(goal)).into_iter().enumerate().filter(|_| fitted) {
        assert!(by.unsigned_abs() < 1 << 68);
        z[r] = z[r].checked_add_signed(by).expect("a sum in range");
    }
    let digest = if z_in_digest { hash(&[&TOSS, &packed(76, &z)]) } else { TOSS };
    let sent = x.early([&z; 3], [&digest; 3]);
    x.multiply(&sent, &digest).map(Result::err)
}

#[test]
fn a_z_that_is_fitted_to_known_weights_passes_a_long_shift() {
    assert_eq!([fitted_z(true, true), fitted_z(false, false)], [[Some(Abort::Early); 2]; 2]);
    assert_eq!(fitted_z(false, true), [None; 2]);
}

/// The coordinator shifts a sum by 2^99, and party 2 commits to masks y that cancel this under the G that it foresees.
/// Its old counters and tags still serve, since the move leaves the low bits, and so the rests, as they were.
fn fitted_masks(listed_in_digest: bool, fitted: bool) -> [Option<Abort>; 2] {
    let mut x = Table::upload(HashedA);
    let sums = x.sums(LONG);
    let seed = |x: &Table| {
        let listed = if listed_in_digest { x.listed.concat() } else { Vec::new() };
        hash(&[&FIRST, &listed, &packed(75, &sums)])
    };
    if fitted {
        let (g, setup) = (Matrix::read(HashedA, &seed(&x), SLOTS), *x.w.loaded[2].store().sid());
        (0..70).for_each(|r| {
            x.sessions[1].claim_moved(r, -(Zq::from_i64(g.row(r)[AT].into()) * centre(LONG, 0)))
        });
        let vectors = Vectors::new(&Label { setup, prover: 2, run: SID, using: Use::Upload }, 1, 0, 70);
        let own = inner(&vectors, &[vectors.all()], x.w.loaded[2].store().own());
        let new = samples::commit(&own, &x.sessions[1].macs(0)[0][..70], &draws(2).chain("er", 0, ERROR, 70));
        x.listed[1].clear();
        samples::pack::<Zq>(&new.samples, &mut x.listed[1]);
        for (k, other) in [0, 2].into_iter().enumerate() {
            let (old, context) = (core::mem::take(&mut x.handed[1][k]), upload_context(&FIRST, &x.listed[1]));
            x.pairs(2, &SET).hand(other, 1, &context, &old[..old.len() - 32], &mut x.handed[1][k]);
        }
    }
    let seed = seed(&x);
    let z = added(&x.project(&sums, &seed));
    let digest = hash(&[&seed, &packed(76, &z)]);
    let sent = x.early([&z; 3], [&digest; 3]);
    x.multiply(&sent, &digest).map(Result::err)
}

#[test]
fn masks_that_are_fitted_to_a_known_matrix_pass_a_long_shift() {
    assert_eq!([fitted_masks(true, true), fitted_masks(false, false)], [[Some(Abort::Early); 2]; 2]);
    assert_eq!(fitted_masks(false, true), [None; 2]);
}

/// With two corrupt shares, the value of party 0 on the cross is 4/7 of the product of the total phases plus known
/// terms and a short mask. The play works if the bits of party 0 fit the true phases, and not others of the same class
/// modulo 60 P. It tries the pads that it knows, and no pad.
fn shown_phase(granted: bool) -> bool {
    let mut x = Table::upload(A);
    let sums = x.sums(0);
    let z = added(&x.project(&sums, &TOSS));
    let digest = hash(&[&TOSS, &packed(76, &z)]);
    let phase =
        Vec::from_iter((0..SLOTS).map(|i| x.sessions.iter().map(|s| s.inner().1[i] as i128).sum::<i128>()));
    let sent = x.early([&z; 3], [&digest; 3]);
    let [bits, _] = x.multiply(&sent, &digest);
    let bits = read_long(Vector::integers(768, 3), &bits.expect("an honest run"));
    // The share at the point 1 is a third of the secret, plus the share at 2, less a third of the share at 3.
    let (third, weight) = (Zq::from_u64(3).inverse(), zq::lagrange(&SET, 0, 0));
    let [at_2, at_3] = [1, 2].map(|j| x.w.loaded[j].store().share().to_vec());
    let mut known = Vec::from_iter(at_2.iter().zip(&at_3).map(|(&a, &b)| (a - third * b) * weight));
    let mut ct = Vec::from_iter(sums.iter().map(|&v| centre(v, 3)));
    ring::forward(&mut known);
    ring::forward(&mut ct);
    let a = ring::Vectors::new(x.w.loaded[0].name(), A, &SID, 2, 2);
    let (keyed, squared) = (a.inner(&known[..SLOTS]), a.bilinear(&known[SLOTS..], &[[0, 1]]));
    let pad = |partner| x.pad(0, partner, "glaze-levers/product", &[&[2, 0], &digest], 256);
    let pads = Vec::from_iter(pad(2).iter().zip(pad(7)).map(|(&c, h)| if granted { c + h } else { c }));
    let fits = |moved: i128, pads: &[Zq]| {
        let step =
            |i: usize| moved * 60 * P as i128 * (1 + fixed::<1>("plays/decoy", i as u64)[0] % 3) as i128;
        let mut t = Vec::from_iter((0..SLOTS).map(|i| Zq::from_i128(phase[i] + step(i))));
        ring::forward(&mut t);
        let value = |(j, k): (usize, usize)| {
            let public = ct[j] * ct[k];
            weight * third * (t[j] * t[k] - public) + squared[j] - ct[j] * keyed[k] - ct[k] * keyed[j]
                + public
        };
        let mut due = Vec::from_iter((0..256).map(|i| value((i, 256 + i))));
        ring::backward(&mut due);
        (0..256).all(|i| (ring::top(due[i] + pads[i], 3) as u128 + 9 - bits[512 + i]) % 8 <= 2)
    };
    [&pads[..], &[Zq::ZERO; 256]].into_iter().any(|pads| fits(0, pads) && !fits(1, pads))
}

#[test]
fn the_bits_of_a_cross_show_the_phase_but_for_the_pad() {
    assert_eq!([shown_phase(false), shown_phase(true)], [false, true]);
}

/// x + beta x' modulo X^3 - X - 4.
fn joined(beta: &[Zq], x: &[Zq], other: &[Zq]) -> Vec<Zq> {
    let mut wide = [Zq::ZERO; 5];
    (0..9).for_each(|i| wide[i / 3 + i % 3] += beta[i / 3] * other[i % 3]);
    let four = Zq::from_u64(4);
    vec![x[0] + wide[0] + four * wide[3], x[1] + wide[1] + wide[3] + four * wide[4], x[2] + wide[2] + wide[4]]
}

fn less(a: &[Zq], b: &[Zq]) -> Vec<Zq> {
    a.iter().zip(b).map(|(&x, &y)| x - y).collect()
}

fn plus(a: &[Zq], b: &[Zq]) -> Vec<Zq> {
    a.iter().zip(b).map(|(&x, &y)| x + y).collect()
}

/// x over 1 + beta, by the columns of its matrix.
fn undone(beta: &[Zq], x: &[Zq]) -> Vec<Zq> {
    let unit = |m: usize| [0, 1, 2].map(|i| Zq::from_u64((i == m) as u64));
    let by = [0, 1, 2].map(|m| joined(beta, &unit(m), &unit(m)));
    let rows = solved([0, 1, 2].map(|l| vec![by[0][l], by[1][l], by[2][l], x[l]]), |x| x.inverse());
    rows.iter().map(|r| r[3]).collect()
}

/// What the players are handed of the pads zeta and zeta' between the two honest parties.
#[derive(Clone, Copy)]
enum Granted {
    Nothing,
    /// zeta', which stands for beta = 0.
    Second,
    /// zeta' less zeta, which stands for one kind of pad.
    Gap,
}

/// One honest party in that play.
struct Seen {
    beta: Vec<Zq>,
    /// Its claims toward party 2, less all that is known but for zeta and zeta'.
    rest: Vec<Zq>,
    /// The sums on the pad of its samples with the other honest party.
    sought: Vec<Zq>,
    /// Its parts of zeta and zeta' toward party 2, on the pair with party 2 and on the honest pair.
    known: [Vec<Zq>; 2],
    hidden: [Vec<Zq>; 2],
}

/// The honest parties get two sums z. The play works if their claims toward party 2 give three sums on the pad of
/// their samples. With nothing granted it tries the drawn beta, beta = 0 and one kind for both pads.
fn stripped(granted: Granted) -> bool {
    let mut x = Table::upload(A);
    let own = x.project(&x.sums(0), &TOSS);
    let (z, mut moved) = (added(&own), added(&own));
    moved[0] += 1;
    let digests = [&z, &moved].map(|z| hash(&[&TOSS, &packed(76, z)]));
    let sent = x.early([&z, &z, &moved], [&digests[0], &digests[0], &digests[1]]);
    let g = Matrix::read(A, &TOSS, SLOTS);
    let seen = [(0, 0, 7), (2, 1, 0)].map(|(p, k, honest)| {
        let (chi, claims) =
            (weights(&digests[k], 47), zq::unpack(&sent[p][179 * k..][..83], 5).expect("claims"));
        let pad = |partner| x.pad(SET[p], partner, "glaze-lasting/sample", &[&SID], SLOTS);
        let ct = Vec::from_iter(x.samples[p].iter().map(|&v| centre(v, 1)));
        let z = Vec::from_iter(own[p].iter().map(|&v| Zq::from_i128(v as i128 - (1 << 73))));
        let (mut rest, mut sought) = (Vec::new(), Vec::new());
        for (l, chi) in chi.chunks(47).take(3).enumerate() {
            rest.push(claims[l] - zq::dot(chi, &z) + zq::dot(&g.back(chi), &less(&ct, &pad(2))));
            sought.push(zq::dot(&g.back(chi), &pad(honest)));
        }
        let early = |label, partner| x.pad(SET[p], partner, label, &[&SID], 9)[3..6].to_vec();
        let both = |j| ["glaze-levers/early-first", "glaze-levers/early-second"].map(|label| early(label, j));
        Seen { beta: chi[141..].to_vec(), rest, sought, known: both(2), hidden: both(honest) }
    });
    assert!(plus(&seen[0].sought, &seen[1].sought).iter().all(|&sum| sum != Zq::ZERO));
    let works = |second: fn(&Seen) -> Vec<Zq>, one_kind: bool| {
        let [a, b] = seen.each_ref().map(|x| {
            let left = less(&less(&x.rest, &joined(&x.beta, &x.known[0], &second(x))), &x.sought);
            if one_kind { undone(&x.beta, &left) } else { left }
        });
        plus(&a, &b) == [Zq::ZERO; 3]
    };
    match granted {
        Granted::Nothing => {
            works(|x| x.known[1].clone(), false)
                || works(|_| vec![Zq::ZERO; 3], false)
                || works(|x| x.known[0].clone(), true)
        }
        Granted::Second => works(|x| plus(&x.known[1], &x.hidden[1]), false),
        Granted::Gap => works(|x| less(&plus(&x.known[1], &x.hidden[1]), &x.hidden[0]), true),
    }
}

#[test]
fn two_sums_z_strip_the_pads_of_samples_but_for_beta_and_two_kinds() {
    assert_eq!([Granted::Nothing, Granted::Second, Granted::Gap].map(stripped), [false, true, true]);
}

/// The coordinator moves the last six openings of a coin so that the words on an earlier digest cancel in all five
/// lanes. It gives the count of claims that the true slots miss.
fn fitted_openings(own_digest: bool) -> usize {
    let layout = Layout::new(1, 1, 1, 13, 128, true, A).expect("a layout");
    let (dealt, seen) = (Dealt::new(&layout, 3, 23, &[]), RefCell::new(Vec::new()));
    let words = |l: u8| {
        let mut x = Xof::labelled(b"glaze-lasting/lane");
        [&FIRST[..], &[l]].iter().for_each(|part| x.absorb_string(part));
        let mut s = x.finish();
        Vec::from_iter((0..25).map(|_| draw_p(&mut s)).skip(19))
    };
    let mut moves = vec![Fp::ZERO; 19];
    moves.extend(solved([0, 1, 2, 3, 4].map(words), |x| x.inv()).iter().map(|row| -row[5]).chain([Fp::ONE]));
    let lie = |round: Option<usize>, sums: &mut [Fp]| {
        for x in sums.iter_mut().filter(|_| round.is_some()) {
            *x = *x + moves[seen.borrow().len() / 8];
            seen.borrow_mut().extend(x.value().to_le_bytes());
        }
    };
    let record = dealt.run(&layout, 0, &lie).expect("a run");
    assert!(record.last(&layout, 0) + dealt.slots[layout.plain(0)] != dealt.coin(&layout, 0));
    let view = if own_digest { hash(&[&FIRST, &seen.borrow()]) } else { FIRST };
    let (lanes, lambda) = (Lanes::new(&layout, FAR, &record, 0, 0, &view), [Fp::ONE; 4]);
    let (sums, link) = (dealt.differences(&lanes), dealt.link(&layout, 0, &lambda));
    dealt.missed(&lanes.claims(&layout, &dealt.spare(&layout), &sums, &lambda, &link)).len()
}

#[test]
fn openings_that_are_fitted_to_known_words_give_a_false_coin() {
    assert_eq!([fitted_openings(true), fitted_openings(false)], [5, 0]);
}
