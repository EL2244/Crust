//! One fault at a copy, in the bound forms. Keys are generated at 5 of 7 and coins come from the engine. In block 0 the
//! place 0 is copied, the active places 1 and 2 are corrupt, and the idle places 3 and 4 are good. The coordinator hands
//! the copy the recorded requests. The variant faults-at-a-copy strikes one value in a call that runs under a name, and
//! on the crate as built these calls are sound. The faults in the engine and in the rounded score take the feature lab.
#[allow(dead_code)]
mod bound_support;
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
use attacks_pingo::fit::{self, Roots};
use attacks_pingo::{expect, forges, inverse, minus, plain, say, under};
use bound_support::{ALL, FORMS, all_reply, call, generated, joined, logged, pool, share, toward, yes};
use common::bound::{Run, Step};
use common::rig::{CTX, MSG};
use mldsa::ring::{self, Poly, Q};
use pingo::bound::Key;
use pingo::coordinator::Session;
use pingo::engine::{Engine, Layout, Parts, message_bits, rule};
use pingo::field::Fe;
use pingo::lab::{Cheat, Lie};
use pingo::names::{self, SD};
use pingo::params::{CELL, FOLD, LEAF, at, centre};
use pingo::seeds::{self, Known};
use pingo::wire::{self, Reader};
use pingo::{hash, key, squares, steer, stream, tree};
use rayon::prelude::*;

const LAYOUT: Layout = Layout { blocks: 1, attempts: 8 };
/// The steps of a block from the end of the log.
const BEFORE: [usize; 5] = [5, 4, 3, 2, 1];

/// The masked entries and the folding of a proof.
type Entries = (Vec<i128>, Vec<Fe>);

/// A block that ended in a signature, with what the coordinator saw.
struct Record {
    form: usize,
    run: Run,
    s: Session,
    k: usize,
    scores: Vec<Vec<u8>>,
    sealed: Vec<Vec<u8>>,
}

impl Record {
    /// The first pool whose block signs.
    fn new(form: usize) -> Record {
        let one = |number| {
            let mut run = pool(generated(form), LAYOUT, [number; 2]);
            let (mut s, scores) = run.scored(0);
            let (k, each) = run.coordinator.scored_from(&mut s, &scores, 0).unwrap()?;
            let sealed = all_reply(&mut run, &ALL, &Step::Prove, &each)?;
            let each = run.coordinator.proved(&mut s, &sealed).unwrap()?;
            let answers = all_reply(&mut run, &ALL, &Step::Answer, &each)?;
            let cms = logged(&mut run, 0, |x| matches!(x, Step::Reveal(..))).0;
            run.end(0, s, &answers).signature?;
            // The session again, as it stood at the call.
            let commits: Vec<_> =
                (0..3).map(|p| logged(&mut run, p, |x| matches!(x, Step::Commit)).1).collect();
            let (mut s, each) =
                run.coordinator.reveal(run.coordinator.committed(0, &commits).ok()?, CTX, MSG).ok()?;
            assert_eq!(each[0], cms);
            let sent: Vec<_> = ALL.map(|p| logged(&mut run, p, |x| matches!(x, Step::Reveal(..))).1).into();
            run.coordinator.revealed(&mut s, &sent).ok()?;
            run.coordinator.scored_from(&mut s, &scores, k).ok()?;
            Some(Record { form, run, s, k, scores, sealed })
        };
        (10..20).find_map(one).expect("a block signs")
    }

    fn keys(&self) -> &'static [Key] {
        generated(self.form)
    }

    /// The step, request and reply of place 0 at this distance from the end of its log.
    fn step(&self, back: usize) -> &(Step, Vec<u8>, Vec<u8>) {
        let log = self.run.signers[0].as_ref().unwrap().log.as_ref().unwrap();
        &log[log.len() - back]
    }

    /// A copy of place 0 takes this step under a name, and then the given count of further steps. It gives all replies.
    fn again(&self, back: usize, name: &str, more: usize) -> Vec<Vec<u8>> {
        let mut copy = self.run.signers[0].as_ref().unwrap().copy_before(back);
        let mut out = vec![under(name, || copy.step(&self.step(back).0, &self.step(back).1).unwrap())];
        out.extend((1..=more).map(|i| copy.step(&self.step(back - i).0, &self.step(back - i).1).unwrap()));
        out
    }

    /// Reads a proof. The radii of form 3 are left out, so that entries keep the places of form 2.
    fn read(&self, proof: &[u8]) -> Entries {
        let ((sizes, leaf), extra) =
            (names::bound::sizes(self.form == 1), self.keys()[0].plain().group().d.extra);
        let mut r = Reader::new(&proof[32 + 64 * tree::depth(LAYOUT.attempts)..]);
        let mut masked =
            wire::unpack_masked(r.take(wire::masked_len(&sizes, extra)).unwrap(), &sizes, extra).unwrap();
        masked.drain(LEAF..leaf);
        (masked, (0..FOLD).map(|_| r.field().unwrap()).collect())
    }

    /// Whether the salt, the masked leaf and the path of a proof of place 0 on attempt k give this root.
    fn rooted(&self, proof: &[u8], k: usize, root: &[u8]) -> bool {
        let ((sizes, leaf), extra) =
            (names::bound::sizes(self.form == 1), self.keys()[1].plain().group().d.extra);
        let (from, name) =
            (32 + 64 * tree::depth(LAYOUT.attempts), names::input(self.run.coordinator.names()[0], &[0, 0]));
        let path: Vec<[u8; 64]> = proof[32..from].chunks(64).map(|x| x.try_into().unwrap()).collect();
        let masked = wire::unpack_masked(&proof[from..from + wire::masked_len(&sizes, extra)], &sizes, extra);
        let leaf = |m: Vec<i128>| names::leaf(&name, k, proof[..32].try_into().unwrap(), &m[..leaf]);
        masked.is_ok_and(|m| tree::root(&name, &leaf(m), k, &path) == root)
    }

    /// For the judge: the masks of the later entries and of the folding of attempt k at place 0.
    fn masks(&self, k: usize) -> Known {
        let (sizes, leaf) = names::bound::sizes(self.form == 1);
        let input = names::input(self.s.content(), &[k, 0]);
        self.keys()[0].plain().seeds.known("pingo/late", &input, &sizes[leaf..], FOLD)
    }

    /// The challenge of each attempt, which the coordinator forms from the opened cells.
    fn challenges(&self) -> Vec<Option<[i64; 256]>> {
        let ([pid, _, tr], group) = (self.run.coordinator.names(), self.keys()[0].plain().group());
        let (bound, opened) = (&self.step(BEFORE[1]).1, &self.step(BEFORE[2]).1);
        let sds: Vec<[u8; SD]> = opened[2..2 + 3 * SD].chunks(SD).map(|x| x.try_into().unwrap()).collect();
        let cells = names::bound::open(pid, tr, 0, &[0, 1, 3], &bound[2..194], &bound[194..], &sds).unwrap();
        let mu = mldsa::hash::mu(&group.public.tr, CTX, MSG).unwrap();
        cells.chunks(6).map(|x| steer::steer(&group.steering, &mu, x, 3).map(|p| p.c)).collect()
    }
}

fn records() -> impl Iterator<Item = (Record, &'static str)> {
    (0..2).map(|form| (Record::new(form), FORMS[form].1))
}

/// The response in a reply to Answer.
fn response(reply: &[u8]) -> [Poly; 5] {
    let z = wire::unpack(&reply[96..], 23, 1280).unwrap();
    std::array::from_fn(|l| z[256 * l..256 * l + 256].try_into().unwrap())
}

fn apart(a: &[u8], b: &[u8]) -> [Poly; 5] {
    let (a, b) = (response(a), response(b));
    std::array::from_fn(|l| minus(&a[l], &b[l]))
}

/// p over e X^j.
fn over(p: &Poly, j: usize, e: u32) -> Poly {
    let inverse = key::inverse(e);
    let at = |i: usize| if i + j < 256 { p[i + j] } else { ring::sub(0, p[i + j - 256]) };
    std::array::from_fn(|i| ring::mul(at(i), inverse))
}

/// The judge compares a share with the true one, and tests a forgery from it and the corrupt shares.
fn judge(r: &Record, name: &str, found: &[Poly; 5]) -> (usize, bool) {
    let keys = r.keys();
    let (group, truth) = (keys[0].plain().group(), share(keys[0].plain()));
    let right = found.as_flattened().iter().zip(truth.as_flattened()).filter(|(a, b)| a == b).count();
    let s1 = joined(group, [found, share(keys[1].plain()), share(keys[2].plain())]);
    let forged = ring::vector_norm(&s1, 5) < 2000 && forges(&group.public.pk, &s1);
    say!("{name}: {right} of 1280 values of the share, forgery {}", yes(forged));
    (right, forged)
}

/// One bit of c flips in Answer. The adversary does not know which. It tries each place, bit and sign, and keeps the
/// share that the shares of the two other active signers complete to a short s1.
#[test]
fn a_fault_in_c_gives_the_share() {
    for (r, name) in records() {
        let d = apart(&r.again(BEFORE[4], "flip c", 0)[0], &r.step(BEFORE[4]).2);
        let keys = r.keys();
        let known =
            joined(keys[1].plain().group(), [&[[0; 256]; 5], share(keys[1].plain()), share(keys[2].plain())]);
        let moves = (0..23).flat_map(|b| [1 << b, Q - (1 << b)]);
        let short = |&(j, e): &(usize, u32)| {
            let first = over(&d[0], j, e);
            (0..256).all(|i| ring::centre(ring::add(first[i], known[0][i])).abs() < 2000)
        };
        let found = moves.flat_map(|e| (0..256).map(move |j| (j, e))).find(short);
        let found = found.map_or([[0; 256]; 5], |(j, e)| d.map(|p| over(&p, j, e)));
        expect(!judge(&r, &format!("{name}, one flipped bit of c"), &found).1);
    }
}

/// The product of c with one polynomial of the share is skipped, first at one copy and then at five.
#[test]
fn skipped_products_give_the_share() {
    for (r, name) in records() {
        let request = &r.step(BEFORE[4]).1;
        let by = inverse(&names::challenge(&request[4..52]).0).expect("c is a unit");
        let mut found = [[0; 256]; 5];
        for l in 0..5 {
            let d = apart(&r.step(BEFORE[4]).2, &r.again(BEFORE[4], &format!("skip product {l}"), 0)[0]);
            found[l] = ring::multiply(&d[l], &by);
            if l % 4 == 0 {
                expect(!judge(&r, &format!("{name}, {} of 5 products skipped", l + 1), &found).1);
            }
        }
    }
}

/// The size of the bit that flips in the latent: bit 89 of a value with 80 bits after the point.
const FLIP: f64 = 512.0;

/// The move of the nonce after a flip in coordinate 7 of the latent on its way into Nonce. The two responses give its
/// first part, and the two sets of padded cells give its second part up to a cell.
fn moved(r: &Record) -> (bool, Vec<Roots>) {
    let replies = r.again(BEFORE[0], &format!("commit {}", r.k), 4);
    let (first, commit) = (apart(&replies[4], &r.step(BEFORE[4]).2), &r.step(BEFORE[0]).2);
    let cells = |x: &[u8]| wire::unpack(&x[64..], 10, 1536 * LAYOUT.attempts).unwrap();
    let (new, old, mut image) = (cells(&replies[0]), cells(commit), [[0; 256]; 6]);
    r.keys()[1].plain().group().public.a.times(&first, &mut image);
    let second = |j: usize, i: usize| {
        let x = 1536 * r.k + 256 * j + i;
        ring::sub(((new[x] + 1024 - old[x]) & 1023) * CELL as u32, image[j][i])
    };
    let second: Vec<Poly> = (0..6).map(|j| std::array::from_fn(|i| second(j, i))).collect();
    let all = first.iter().chain(&second).map(|p| fit::roots_of(&ring::centred(p))).collect();
    (replies[0][..64] == commit[..64], all)
}

/// For the judge: the rest of a place in turn 0.
fn rest(r: &Record, place: usize) -> Vec<[f64; 256]> {
    let shape = &r.keys()[place].plain().turns[0].as_ref().unwrap().shape;
    shape.rest.iter().map(|p| p.map(|x| x as f64 / shape.scale as f64)).collect()
}

/// X^7 times a number, at the roots.
fn turn(x: f64) -> Roots {
    fit::roots(&std::array::from_fn(|i| if i == 7 { x } else { 0.0 }))
}

/// At each root the judge fits one real factor on the first part, and gives the relative error on each part.
fn line(moved: &[Roots], rest: &[[f64; 256]]) -> Vec<[f64; 2]> {
    let (truth, turn): (Vec<Roots>, _) = (rest.iter().map(fit::roots).collect(), turn(1.0));
    let at = |k: usize| {
        let u = |j: usize| moved[j][k] / turn[k];
        let sum = |from: usize, to: usize, f: &dyn Fn(usize) -> f64| (from..to).map(f).sum::<f64>();
        let factor = sum(0, 5, &|j| (u(j).conj() * truth[j][k]).0) / sum(0, 5, &|j| u(j).norm2()).max(1e-9);
        let error = |j: usize| (u(j).times(factor) - truth[j][k]).norm2();
        [(0, 5), (5, 11)].map(|(a, b)| (sum(a, b, &error) / sum(a, b, &|j| truth[j][k].norm2())).sqrt())
    };
    (0..128).map(at).collect()
}

/// One bit flips in the latent that Nonce reads, and the latent that the signer keeps for Score stays sound. The rest
/// of another signer shows how near a wrong line comes. In the last case the kept latent holds the flip too.
#[test]
fn a_fault_in_the_latent_shows_the_line_of_the_rest() {
    for (mut r, name) in records() {
        let (same, moved) = moved(&r);
        let (own, other) = (line(&moved, &rest(&r, 0)), line(&moved, &rest(&r, 1)));
        let most = [0, 1].map(|part| own.iter().map(|x| x[part]).fold(0.0, f64::max));
        let least = [0, 1].map(|part| other.iter().map(|x| x[part]).fold(9.0, f64::min));
        say!(
            "{name}: cm stays {}, errors of the line at most {:.3} and {:.2} in the two parts",
            yes(same),
            most[0],
            most[1]
        );
        say!("{name}: errors at least {:.2} and {:.2} on the rest of another signer", least[0], least[1]);
        let mut copy = r.run.at(0).copy_before(BEFORE[0]);
        let [commit, reveal, score, prove] = [0, 1, 2, 3].map(|i| r.step(BEFORE[i]).clone());
        under(&format!("kept {}", r.k), || copy.step(&commit.0, &commit.1)).unwrap();
        copy.step(&reveal.0, &reveal.1).unwrap();
        let (mut scores, mut sealed) = (r.scores.clone(), r.sealed.clone());
        scores[0] = copy.step(&score.0, &score.1).unwrap();
        let moves = plain::score(&scores[0], r.k) != plain::score(&r.scores[0], r.k);
        sealed[0] = copy.step(&prove.0, &call(&r.run, &mut r.s, &scores, r.k).unwrap()[0]).unwrap();
        let zeros = r.run.coordinator.unsealed(&r.s, &sealed).unwrap()[0].iter().all(|&x| x == 0);
        say!(
            "{name}, the kept latent is struck: the score moves {}, the copy seals zeros {}",
            yes(moves),
            yes(zeros)
        );
        expect(same && most == [1.0; 2] && !moves && !zeros);
    }
}

/// Coefficient m of c, read around X^256 = -1.
fn around(c: &[i64; 256], m: isize) -> f64 {
    (if (0..256).contains(&m) { c[m as usize] } else { -c[m.rem_euclid(256) as usize] }) as f64
}

/// The line leaves one real factor at each root, which kappa fixes. A flip in coordinate j of the latent that Score
/// reads moves the score by a multiple of coefficient j of kappa c. Where c is not zero, this has the sign of c. So the
/// adversary aims each flip at an attempt and a coordinate. It knows the bit, and the place of the flip at Commit.
/// On the crate as built no flip strikes, and the test expects both fits to miss.
#[test]
#[ignore = "198 copies in each form"]
fn faults_in_score_give_kappa_and_then_the_rest() {
    for (r, name) in records() {
        let all = r.challenges();
        let listed = (0..LAYOUT.attempts).filter(|&k| all[k].is_some() && plain::score(&r.scores[0], k) != 0);
        let aims = |k: usize| (0..256).map(move |j| (k, j)).filter(|&(k, j)| all[k].unwrap()[j] != 0);
        let aims: Vec<_> = listed.take(4).flat_map(aims).collect();
        let shift = |&(k, j): &(usize, usize)| {
            let second = plain::score(&r.again(BEFORE[2], &format!("score {k} {j}"), 0)[0], k);
            let d = second.wrapping_sub(plain::score(&r.scores[0], k)).wrapping_add(4096) & 8191;
            (f64::from(d) - 4096.0) * 16384.0 / FLIP
        };
        let row = |&(k, j): &(usize, usize)| -> Vec<f64> {
            let (c, j) = (all[k].unwrap(), j as isize);
            (0..128).map(|t| around(&c, j - t) + if t > 0 { around(&c, j + t) } else { 0.0 }).collect()
        };
        let shifts: Vec<f64> = aims.par_iter().map(shift).collect();
        let signed: Vec<f64> = aims.iter().zip(&shifts).map(|(a, d)| d.abs() * row(a)[0]).collect();
        let half = fit::least_squares(&aims.iter().map(row).collect::<Vec<_>>(), &signed).unwrap();
        let whole = |h: &[f64]| {
            std::array::from_fn(|t| if t < 128 { h[t] } else { -*h.get(256 - t).unwrap_or(&0.0) })
        };
        let kappa = fit::roots(&whole(&half));
        // One more flip, in the coordinate that is struck at Commit, shows whether this flip adds or subtracts.
        let aim = (r.k, 7);
        let sign = -(shift(&aim) * row(&aim).iter().zip(&half).map(|(a, b)| a * b).sum::<f64>()).signum();
        let turn = turn(sign * FLIP * 16384.0 * 256.0 / 2f64.ln());
        let found =
            moved(&r).1.into_iter().map(|u| fit::back(&std::array::from_fn(|k| u[k] * kappa[k] / turn[k])));
        let (found, truth): (Vec<_>, _) = (found.collect(), rest(&r, 0));
        let true_kappa = r.keys()[0].plain().turns[0].as_ref().unwrap().shape.kappa.map(|x| x as f64);
        let error = fit::rms(whole(&half).iter().zip(&true_kappa).map(|(a, b)| a - b)) / fit::rms(true_kappa);
        let part = |from: usize, to: usize| {
            let (x, y) = (found[from..to].as_flattened(), truth[from..to].as_flattened());
            (fit::rms(x.iter().zip(y).map(|(a, b)| a - b)), fit::rms(y.iter().copied()))
        };
        let (one, two) = (part(0, 5), part(5, 11));
        say!("{name}: {} flips in Score give kappa with a relative error of {error:.3}", aims.len());
        say!(
            "{name}: errors {:.2} and {:.2} on the parts of the rest, of sizes {:.2} and {:.2}",
            one.0,
            two.0,
            one.1,
            two.1
        );
        expect(error > 0.99 && one.0 > 0.99 * one.1 && two.0 > 0.99 * two.1);
    }
}

/// The gap of the first of two proofs of one attempt, from the differences of four masked entries.
fn gap(bound: i128, one: &[i128], two: &[i128]) -> Option<i128> {
    let (d, last) = (two[at::GAP] - one[at::GAP], at::SQUARES + 16);
    let rest = |x: i128| squares::rest((bound - x) as u128, (bound + x) as u128);
    let seen = |x: i128| [0, 1, 2].map(|j| rest(x + d)[j] - rest(x)[j]);
    let want = [0, 1, 2].map(|j| two[last + j] - one[last + j]);
    let (mut low, mut high) = ((-bound).max(-bound - d), bound.min(bound - d));
    let (from, to) = (low, high);
    while high - low > 1 {
        let middle = (low + high) / 2;
        *(if (seen(middle)[0] - want[0]) * d.signum() > 0 { &mut low } else { &mut high }) = middle;
    }
    let fits: Vec<i128> = ((low - 64).max(from)..=(low + 64).min(to)).filter(|&x| seen(x) == want).collect();
    (fits.len() == 1).then(|| fits[0])
}

/// The rounded scores slip. The copy proves a score that stays within the tolerance of the relation, and the recorded
/// passes open this second proof. After a larger slip it seals zeros.
#[test]
fn a_fault_in_score_gives_a_second_proof() {
    for (mut r, name) in records() {
        let first = r.run.coordinator.unsealed(&r.s, &r.sealed).unwrap().swap_remove(0);
        let truth = r.read(&first).0[at::GAP] - r.masks(r.k).ints[at::GAP - LEAF];
        let mut gains = Vec::new();
        for slip in [0, 1, -1, 2, -2, 64] {
            let mut copy = r.run.at(0).copy_before(BEFORE[2]);
            copy.pool.cheat(Cheat { lie: Lie::Slip(slip), ..Cheat::default() });
            let (mut scores, mut sealed) = (r.scores.clone(), r.sealed.clone());
            scores[0] = copy.step(&Step::Score, &r.step(BEFORE[2]).1).unwrap();
            let new = plain::score(&scores[0], r.k) != plain::score(&r.scores[0], r.k);
            sealed[0] = copy.step(&Step::Prove, &call(&r.run, &mut r.s, &scores, r.k).unwrap()[0]).unwrap();
            let second = r.run.coordinator.unsealed(&r.s, &sealed).unwrap().swap_remove(0);
            let opens = second[..32] == first[..32] && second != first;
            let bound = r.keys()[1].plain().group().d.tolerance;
            let found = opens && gap(bound, &r.read(&first).0, &r.read(&second).0) == Some(truth);
            say!(
                "{name}, a slip of {slip}: second score {}, second proof {}, gap {}",
                yes(new),
                yes(opens),
                yes(found)
            );
            gains.push([new, opens, found]);
        }
        expect(
            gains[0] == [false; 3] && gains[1..3].contains(&[true; 3]) && gains[5] == [true, false, false],
        );
    }
}

fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

/// The mask of the radius, or the first mask of the folding, reads as zero in Prove.
#[test]
fn a_fault_in_prove_keeps_the_seal() {
    for (mut r, name) in records() {
        let first = r.run.coordinator.unsealed(&r.s, &r.sealed).unwrap().swap_remove(0);
        let second = |name| r.read(&xor(&first, &xor(&r.sealed[0], &r.again(BEFORE[3], name, 0)[0])[64..]));
        let ((masked, folding), masks) = (r.read(&first), r.masks(r.k));
        let radius = masked[at::RADIUS] - masks.ints[at::RADIUS - LEAF] + centre(at::RADIUS);
        let bare = second("zero mask").0[at::RADIUS] + centre(at::RADIUS) == radius;
        let fold = second("zero fold").1[0] - folding[0] == masks.fields[0];
        say!(
            "{name}, the called attempt: the radius shows {}, the mask of the folding shows {}",
            yes(bare),
            yes(fold)
        );
        expect(!bare && !fold);
        // Another attempt, which the good signers never pass. The judge opens the one seal of this call with all keys,
        // and a proof lies under it if its leaf and path give the root that the signer sent.
        let (other, roots) =
            ((r.k + 1) % LAYOUT.attempts, logged(&mut r.run, 0, |s| matches!(s, Step::Roots)).1);
        let request = call(&r.run, &mut r.s, &r.scores, other).unwrap().swap_remove(0);
        let copy = || r.run.signers[0].as_ref().unwrap().copy_before(BEFORE[3]);
        let prove = |name| under(name, || copy().step(&Step::Prove, &request)).unwrap();
        let open = |reply: &[u8], spoil: u8| {
            let passes = |p: usize| toward(r.keys()[p].plain(), "pingo/pass", r.s.content(), Some(other));
            let filler = |p: usize| vec![0; if p < 3 { reply.len() - 64 } else { 0 }];
            let mut all = ALL.map(|p| if p == 0 { reply.to_vec() } else { [passes(p), filler(p)].concat() });
            all[4][0] ^= spoil;
            let proof = r.run.coordinator.unsealed(&r.s, &all).unwrap().swap_remove(0);
            r.rooted(&proof, other, &roots[roots.len() - 64..]).then(|| r.read(&proof))
        };
        let (sound, masks) = (prove("sound"), r.masks(other));
        for fault in ["zero mask", "zero fold"] {
            let struck = prove(fault);
            let lacks = |(x, y): (Entries, Entries)| {
                x.0[at::RADIUS] - y.0[at::RADIUS] == masks.ints[at::RADIUS - LEAF]
                    || y.1[0] - x.1[0] == masks.fields[0]
            };
            let both = open(&sound, 0).zip(open(&struck, 0));
            let (under, bytes) = (both.is_some(), xor(&sound, &struck).iter().filter(|&&x| x != 0).count());
            let lacks = both.is_some_and(lacks);
            let line = format!("both replies open {}, the second lacks the mask {}", yes(under), yes(lacks));
            say!("{name}, a call never passed, {fault}: under one seal {line}, {bytes} bytes differ");
            expect(under && !lacks && bytes == 0);
        }
        say!("{name}: the sound reply opens on one false pass {}", yes(open(&sound, 1).is_some()));
        expect(open(&sound, 1).is_none());
    }
}

/// The product in GF(2)[z] / (z^8 + z^4 + z^3 + z + 1).
fn times(a: u8, b: u8) -> u8 {
    (0..8).rev().fold(0, |x, i| (x << 1) ^ ((x >> 7) * 0x1b) ^ ((b >> i & 1) * a))
}

fn quotient(a: u8, b: u8) -> u8 {
    (0..=255).find(|&x| times(x, b) == a).unwrap()
}

/// The weight of the piece of a set of places in the point of place 0.
fn phi(u: u32) -> u8 {
    (0..5).filter(|p| u >> p & 1 == 1).fold(1, |w, p| times(w, quotient(1 ^ (p + 1), p + 1)))
}

/// The set of the corrupt places, whose seed they lack.
const HIDDEN: u32 = 0b110;
const WIDE: Layout = Layout { blocks: 1, attempts: 256 };

/// A shared bit as the corrupt signers know it: the sum of the other pieces, and their part in the point of place 0.
type Part = (u8, u8);

/// The parts of the bits at given positions of the streams under a label, over the sets that lack the listed places.
fn parts(keys: &[Key], label: &str, input: &[u8], lacking: u32, at: &[usize]) -> Vec<Part> {
    let mut out = vec![(0, 0); at.len()];
    for u in seeds::sets(5, 2, 31).into_iter().filter(|&u| u != HIDDEN && u & lacking == 0) {
        let holder = &keys[if u >> 1 & 1 == 0 { 1 } else { 2 }].plain().seeds;
        let i = holder.sets.iter().position(|&x| x == u).unwrap();
        let mut bytes = vec![0; at.iter().max().unwrap() / 8 + 1];
        stream::one(label, &holder.seeds[i], holder.groups[i], input).squeeze(&mut bytes);
        for (part, x) in out.iter_mut().zip(at) {
            let bit = bytes[x / 8] >> (x % 8) & 1;
            *part = (part.0 ^ bit, part.1 ^ (bit * phi(u)));
        }
    }
    out
}

/// A copy from after Name skips the pads of round 1, while its original lets the pool pass. A bare term and the true
/// reply are two equations on the hidden pieces of two factors and a mask.
#[test]
fn skipped_pads_show_bits_of_coins_and_masks() {
    for (form, name) in FORMS.iter().enumerate().map(|(i, f)| (i, f.1)) {
        let keys = generated(form);
        let mut run = pool(keys, WIDE, [20; 2]);
        let (pid, log) = (*run.coordinator.names()[0], run.at(0).log.clone().unwrap());
        let (key, n) = (keys[0].plain(), WIDE.attempts);
        let (d, bit) = (&key.group().d, |x: &[u8], at: usize| x[at / 8] >> (at % 8) & 1);
        let row = |r: usize| parts(keys, "pingo/coin-draw", &pid, 0, &Vec::from_iter(n * r..n * r + n));
        let low = |a: usize| Vec::from_iter((0..n).map(|k| 16 * (3 * k + a)));
        let beta = [0, 1, 2].map(|a| parts(keys, seeds::BIT, &names::input(&pid, &[0]), 1 << a, &low(a)));
        let cells = [0, 47].map(|from| [0, 1, 2, 3].map(|c| row(from + c)));
        let masks: Vec<_> = (0..24).map(|o| row(94 + d.row.chain + o)).collect();
        let weight = (1..5u8).fold(1, |w, l| times(w, quotient(l + 1, (l + 1) ^ 1)));
        // The judge takes the masked coins from the open outputs, and the masks of scores from the active signers.
        let open =
            |l: usize, k: usize| bit(&log[13 + l].1, message_bits(&d.row, WIDE, 13 + l) - n + k) as u16;
        let rho = [0, 1, 2].map(|a| keys[a].plain().seeds.bit_sums(&names::input(&pid, &[0]), 3, a, n));
        let rho = |a: usize, k: usize| seeds::mask_of(&rho[a][k]);
        let coin =
            |k| (0..3).fold((0..13).map(|l| open(l, k) << l).sum(), |e: u16, a| e.wrapping_sub(rho(a, k)));
        for skip in [0, rule::PADS] {
            let own = Parts { d, set: key.set(), place: 0, seeds: &key.seeds, pairs: &key.pairs };
            let mut sent = Engine::start_without(&own, &pid, WIDE, skip).ok().unwrap().1;
            if skip == 0 {
                assert_eq!(sent, log[0].2);
                for corrupt in [keys[1].plain(), keys[2].plain()] {
                    let (input, mut pad) = ([&hash::number(1)[..], &pid].concat(), vec![0; sent.len()]);
                    stream::one("pingo/coin-pad", &corrupt.pairs[0], corrupt.pair(0), &input)
                        .squeeze(&mut pad);
                    sent = xor(&sent, &pad);
                }
            }
            // Whether output o fits a form with this value and this point at place 0.
            let fits = |o: usize, k: usize, (value, point): Part| {
                let hidden = bit(&log[1].1, n * o + k) ^ value ^ masks[o][k].0;
                times(weight, point ^ masks[o][k].1 ^ (hidden * phi(HIDDEN))) & 1 == bit(&sent, n * o + k)
            };
            let with = |x: Part, hidden: u8| (x.0 ^ hidden, x.1 ^ (hidden * phi(HIDDEN)));
            let product = |x: Part, y: Part| (x.0 & y.0, times(x.1, y.1));
            let cell = |t: usize, k: usize| {
                let pairs = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)];
                let wires = |h: u8| [0, 1, 2, 3].map(|c| with(cells[t][c][k], h >> c & 1));
                let fine = |w: &[Part; 4]| {
                    (0..6).all(|o| fits(11 * t + o, k, product(w[pairs[o].0], w[pairs[o].1])))
                };
                let value = |w: [Part; 4]| (0..4).map(|c| u16::from(w[c].0) << c).sum::<u16>();
                (0..16).map(wires).filter(fine).map(value).collect::<Vec<_>>()
            };
            let (mut two, mut among, mut bytes, mut fixed, mut bits) = (0, 0, 0, 0, 0);
            for k in 0..n {
                let (left, digit) = ([cell(0, k), cell(1, k)], |t: usize| coin(k) >> (4 * t) & 15);
                let narrow = (0..2).filter(|&t| (1..=2).contains(&left[t].len()));
                two += narrow.clone().count();
                among += narrow.filter(|&t| left[t].contains(&digit(t))).count();
                bytes += (0..2).all(|t| left[t].first() == Some(&digit(t))) as usize;
                let (x, y, plus) = (beta[1][k], beta[2][k], |a: Part, b: Part| (a.0 ^ b.0, a.1 ^ b.1));
                let carry = |h: &u8| fits(23, k, plus(product(plus(with(beta[0][k], *h), y), plus(x, y)), y));
                if let [h] = [0, 1].into_iter().filter(carry).collect::<Vec<_>>()[..] {
                    fixed += 1;
                    bits += (u16::from(beta[0][k].0 ^ h) == rho(0, k) & 1) as usize;
                }
            }
            let what = if skip == 0 { "pads kept" } else { "pads skipped" };
            say!(
                "{name}, {what}: {two} of 512 digits keep one or two cells of 16, and {among} are among them"
            );
            say!("{name}, {what}: the low byte of the coin is guessed in {bytes} of 256 attempts");
            say!(
                "{name}, {what}: bit 0 of the honest mask is fixed in {fixed} attempts, and right in {bits}"
            );
            expect(if skip == 0 {
                bytes < 8 && bits < fixed * 3 / 4
            } else {
                bytes > 32 && bits == fixed && fixed > 64
            });
        }
    }
}
