//! Robust Frazil: what answers to accounts show, and what letters and answers from elsewhere do. Keys come from real
//! set-ups and key generations.
#[path = "../../../frazil-robust/tests/common/mod.rs"]
mod common;
mod robust_rig;

use attacks_frazil::{each, forges, outcome, solve};
use common::{World, last};
use frazil::sources;
use frazil_robust::audit::Weights;
use frazil_robust::batch::Layout;
use frazil_robust::commit::At;
use frazil_robust::coordinator::{Answer, Turn};
use frazil_robust::letter::{self, ANSWER, NEXT, QUESTION, join};
use frazil_robust::{Abort, Approval, Order, case, draw, holder, story};
use harness::Meter;
use harness::seed::fixed;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use robust_rig::{gain, lanes, made, recorded};
use seed_engine::firm::account::{Sheet, answer, forge, summarize};
use seed_engine::firm::claims::Signer;
use seed_engine::firm::fit::{At as Point, read};
use seed_engine::firm::{Data, rule::TRUE_ROWS, tally::Birth};
use seed_engine::fq::F;
use seed_engine::keys::{Keys, deal};
use seed_engine::program::{Ring, members};
use seed_engine::{Set, wire};

fn times(a: &F, b: &F) -> F {
    F::dot(&[*a], &[*b])
}

/// Cases on the sums of (Z1), for a batch that never ran and for any challenge, with tails that one signer signs as the
/// prover. All tails have the same coins, so each lane keeps its weight.
struct Cases {
    prover: usize,
    signer: Signer,
    birth: Birth,
    /// The weight of each place in the value of a holder.
    weights: Vec<F>,
}

const D: [u8; 64] = [4; 64];
const LATE: [u8; 32] = [6; 32];

fn rows(w: &mut World, prover: usize, keys: &Keys, sums: Vec<F>) -> Sheet {
    let mut out = Sheet::new(&keys.terms, prover, Some(keys));
    out.plain(Ring::F, w.p.lanes(), &Data::F(sums)).unwrap();
    out
}

impl Cases {
    fn new(w: &mut World, prover: usize, seed: &[u8; 32]) -> Cases {
        let (g, terms) = (w.parties[0].group().clone(), w.parties[0].inside().0.keys.terms);
        let body = Order { attempts: 2, kits: 0, coins: 0, short: true, late: [0; 32] }.encode();
        let birth =
            Birth { kid: g.kid, setup: g.setup, preparers: w.p.all(), body, held: [0; 64], salts: [3; 64] };
        let signer = holder::signer(&g, prover, seed, &[1; 64]).unwrap().0;
        let mut out = Cases { prover, signer, birth, weights: Vec::new() };
        // The weights of the rows follow from the tail. Keys that the adversary deals itself serve to compute them.
        let keys = deal(&terms, &[6; 64], &[5; 64]).unwrap().remove((prover + 1) % w.p.n);
        let mut value = |sums: Vec<F>| {
            let (case, sheet) = (out.case(0).0, rows(w, prover, &keys, sums));
            let tail = out.tail(w, &case);
            let sent = answer(&w.parties[0].inside().0.roster, &keys, &g.kid, &case, &tail, sheet);
            sent.map_or(F::ZERO, |x| wire::take_f(&x).unwrap())
        };
        let (count, chi) = (terms.f + 1, story::bundle_weights(&g, &D, 0, &LATE));
        let unit = |s| (0..count).map(|k| F::embed((k == s) as u32)).collect::<Vec<_>>();
        let by: Vec<_> = (0..count).map(|s| value(unit(s)).minus(&value(unit(count)))).collect();
        out.weights = (0..1280).map(|i| times(&by[i % count], &chi[i / count])).collect();
        out
    }

    fn case(&self, k: u64) -> (Vec<u8>, [i64; 256]) {
        let hash = fixed::<48>("challenge", k);
        let c = mldsa::sample::challenge(MlDsa65, &hash).map(|x| ring::centre(x) as i64);
        ([&[2, 0, 0][..], &hash, &D, &LATE, &self.birth.encode()].concat(), c)
    }

    fn tail(&mut self, w: &mut World, case: &[u8]) -> Vec<u8> {
        let mut sheet = Sheet::new(&w.parties[0].inside().0.keys.terms, self.prover, None);
        sheet.plain(Ring::F, w.p.lanes(), &Data::F(vec![F::ZERO; w.p.lanes()])).unwrap();
        forge(&mut self.signer, &self.birth.kid, case, &sheet, 0).unwrap().0
    }

    fn sum(&self, places: &[u32]) -> F {
        places.iter().zip(&self.weights).fold(F::ZERO, |s, (x, by)| s.plus(&by.scale(*x)))
    }

    /// s_1 from values of the weighted sum on the points of c s_1 at holder j, beside the points of the cheaters.
    fn key(&self, w: &mut World, (j, cheaters): (usize, Set), seen: &[([i64; 256], F)]) -> bool {
        let (parts, mut m, mut b) = (lanes(w, j, cheaters), Vec::new(), Vec::new());
        let known: Vec<_> = parts.iter().map(|x| x.1.clone()).collect();
        let a: Vec<_> = (0..1280).map(|i| self.weights[i].scale(parts[i % parts.len()].0)).collect();
        for (c, value) in seen {
            let on = |x: usize| {
                let term = |k: usize| {
                    let (at, by) = (x % 256 + k, c[k] * if x % 256 + k < 256 { 1 } else { -1 });
                    a[x - x % 256 + at % 256].scale(ring::reduce_signed(by))
                };
                (0..256).filter(|&k| c[k] != 0).fold(F::ZERO, |s, k| s.plus(&term(k)))
            };
            let product = |sign: i64| draw::response(&known, &c.map(|x| (x * sign).max(0)), &[0; 1280]);
            let twice = |sign: i64| draw::response(&known, &c.map(|x| (x * sign - 1).max(0)), &[0; 1280]);
            let part = |sign| self.sum(&product(sign)).plus(&self.sum(&twice(sign)));
            let (row, rest): (Vec<_>, _) =
                ((0..1280).map(on).collect(), value.minus(&part(1)).plus(&part(-1)));
            m.extend((0..11).map(|r| row.iter().map(|x| x.0[r]).collect()));
            b.extend(rest.0);
        }
        let g = w.parties[0].group();
        solve(m, b).is_some_and(|s| forges(g.pk(), g.t(), &s))
    }
}

fn ask(w: &mut World, l: usize, parts: [&[u8]; 3]) -> Result<Vec<u8>, Abort> {
    w.parties[l].take(None, &[&[ANSWER, 1], &join(&parts.map(<[u8]>::to_vec))[..]].concat())
}

/// The value at holder j of the polynomial through the answers of these holders.
fn through(w: &mut World, from: Set, parts: [&[u8]; 3], j: usize) -> Result<F, Abort> {
    let one = |l| Data::decode(Ring::F, 1, &ask(w, l, parts)?);
    let points = members(from).into_iter().map(one).collect::<Result<Vec<_>, _>>()?;
    Ok(read(&w.parties[0].inside().0.keys.terms, Ring::F, 1, from, &points, Point::Holder(j)).f()[0])
}

/// The adversary signs as the honest holder 1, and asks holder 0 beside its own holders. The veil is zero at the prover,
/// so the answers show a sum on the points of mu + c s_1 there. The part on mu is the same in all cases.
fn as_another(w: &mut World, seed: &[u8; 32], cheaters: Set) -> String {
    let (mut x, mut seen, from) = (Cases::new(w, 1, seed), Vec::new(), w.p.arc(2 * w.p.f + 1, w.p.f) | 1);
    for k in 0..119 {
        let (case, c) = x.case(k);
        let tail = x.tail(w, &case);
        match through(w, from, [&case, &[], &tail], 1) {
            Ok(value) => seen.push((c, value)),
            Err(why) => return format!("the first request is refused ({why:?})"),
        }
    }
    let less = |y: &([i64; 256], F)| (core::array::from_fn(|i| y.0[i] - seen[0].0[i]), y.1.minus(&seen[0].1));
    format!(
        "{} after 119 requests",
        gain(x.key(w, (1, cheaters), &seen[1..].iter().map(less).collect::<Vec<_>>()))
    )
}

#[test]
fn the_seed_of_a_key_for_claims_gives_the_key() {
    let play = |&f: &usize| {
        let mut w = made(f);
        let (seed, cheaters) = (w.seeds.get("claims", 1, 0), w.p.arc(2 * f + 1, f));
        vec![
            format!(
                "{} holders, the seed of one honest holder beside f cheaters: {}",
                3 * f + 1,
                as_another(&mut w, &seed, cheaters)
            ),
            format!(
                "  with the shares of f - 1 cheaters: {}",
                as_another(&mut w, &seed, cheaters & (cheaters - 1))
            ),
            format!("  another seed: {}", as_another(&mut w, &[7; 32], cheaters)),
        ]
    };
    outcome("robust-claims-seed", &each(&[1, 2], play).concat());
}

/// The cheater 0 signs the cases itself. The last holder is honest, and its build takes -c for c in this kind of case.
/// Other honest holders give the value that is due at its point.
fn other_build(w: &mut World, differs: bool) -> String {
    let (seed, j, cheaters) = (w.seeds.get("claims", 0, 0), w.p.n - 1, w.p.arc(0, w.p.f));
    let (mut x, mut seen, from) = (Cases::new(w, 0, &seed), Vec::new(), w.p.arc(w.p.f, w.p.f + 1));
    for k in 0..118 {
        let (case, c) = x.case(k);
        let tail = x.tail(w, &case);
        let due = through(w, from, [&case, &[], &tail], j).unwrap();
        let (p, h, by) = (w.p, w.parties[j].inside().0, if differs { -1 } else { 1 });
        let mu = draw::items(&h.keys, &p, (&x.birth.rid(), p.slots), &[0], &[]).0;
        let places = draw::response(h.share.points().0, &c.map(|y| by * y), &mu[0].lanes);
        let sums = story::lane_sums(h.group(), &story::bundle_weights(h.group(), &D, 0, &LATE), &places);
        let mut sheet = Sheet::new(&h.keys.terms, 0, Some(&h.keys));
        sheet.plain(Ring::F, p.lanes(), &Data::F(sums)).unwrap();
        let sent = answer(&h.roster, &h.keys, &h.group().kid, &case, &tail, sheet).unwrap();
        assert!(differs || sent == ask(w, j, [&case, &[], &tail]).unwrap());
        seen.push((c.map(|y| -2 * y), wire::take_f(&sent).unwrap().minus(&due)));
    }
    let off = seen.iter().filter(|y| y.1 != F::ZERO).count();
    format!("{off} of 118 answers are off, {}", gain(x.key(w, (j, cheaters), &seen)))
}

#[test]
fn a_build_that_differs_in_accounts_shows_the_key() {
    let play = |&f: &usize| {
        let mut w = made(f);
        format!(
            "{} holders, f cheaters. Another build at one holder: {}. One build: {}",
            3 * f + 1,
            other_build(&mut w, true),
            other_build(&mut w, false)
        )
    };
    outcome("robust-other-build", &each(&[1, 2], play));
}

/// Holder 1 changes its point of the mask of a kit in a batch among seven, and the honest coordinator searches the dead
/// batch. In questions the build of the honest holder 2 reads the number of a wire as another one: the same, the number
/// below it, or that of the like wire in the next slot.
fn numbered(&(how, what): &(usize, &str)) -> String {
    let (mut w, mut bent) = (made(2), false);
    w.choose(|c| c.certify = true);
    w.parties[1].leave_out((0, TRUE_ROWS));
    let (terms, mut turn) = (w.parties[0].inside().0.keys.terms, w.coordinator.prepare(3, true).unwrap());
    while let Turn::Send(x) = turn {
        let one = |(from, bytes): &(usize, Vec<u8>)| {
            let mut parts = letter::open(bytes).unwrap();
            for (_, body) in
                parts.iter_mut().filter(|y| *from == 2 && y.0 == QUESTION && y.1[0] == 2 && y.1[2] == 3)
            {
                let kits = Layout::new(&w.p, &terms, &w.parties[2].ahead().unwrap().source).unwrap().0.kits;
                let (number, apart) = (
                    u32::from_le_bytes(body[6..10].try_into().unwrap()),
                    kits[1].covered.number() - kits[0].covered.number(),
                );
                body[6..10].copy_from_slice(&[number, number - 1, number + apart as u32][how].to_le_bytes());
            }
            let bytes = w.parties[*from].answer(x.number, &mut None, &letter::seal(&parts)).ok()?;
            let kit = w.parties[1].ahead().and_then(|a| a.kits.first_mut()).filter(|_| !bent);
            bent |= kit.map(|k| k.scaled[1] ^= 1 << 21).is_some();
            Some(Answer { from: *from, number: x.number, bytes })
        };
        let answers: Vec<_> = x.to.iter().filter_map(one).collect();
        turn = w.coordinator.round(&answers).unwrap();
    }
    let (named, proved) =
        (w.coordinator.named(), w.coordinator.certificates().iter().fold(0, |s, x| s | x.0));
    let late = w.p.all() & !w.coordinator.active() & !named;
    format!(
        "  {what}: named {:?}, late {:?}, certificates on {:?}",
        members(named),
        members(late),
        members(proved)
    )
}

#[test]
fn a_build_that_numbers_wires_otherwise_is_late_or_named() {
    let ends = each(
        &[(0, "the same wire"), (1, "the number below"), (2, "the like wire of the next slot")],
        numbered,
    );
    let head = "seven holders, holder 1 lies, and the honest holder 2 reads a number in a question as".into();
    outcome("robust-numbers", &[vec![head], ends].concat());
}

/// After a batch the cheater 0 gives a true account on the sums of an attempt that stands free. Holders 1 and 2 get its
/// tail again and again, each time beside a description with one changed reply or square. One veil covers all answers,
/// so a difference is a multiple of the mask of one bit, and its power of two shows the parity of this mask.
#[test]
#[ignore = "run by variants/robust-descriptions.toml"]
fn one_veil_on_two_descriptions() {
    let (mut w, mut points, mut own) = (made(1), Vec::new(), None);
    recorded(&mut w, |j, x, sent| {
        let Some(a) = x.ahead().filter(|_| sent.len() == 96) else { return };
        let last = |n: &Option<Box<frazil_robust::ahead::Nonce>>| {
            n.as_ref().map(|n| (n.x.to_vec(), n.drawn.mask.clone(), n.described.clone()))
        };
        points.push(a.nonces.iter().map(|n| Data::Wide(n.as_ref().unwrap().x.to_vec())).collect::<Vec<_>>());
        own = own
            .take()
            .or((j == 0).then(|| (a.source.clone(), a.nonces.iter().flat_map(last).collect::<Vec<_>>())));
    });
    let ((source, nonces), a, p) = (own.unwrap(), w.coordinator.take(0)[0].index, w.p);
    let (h, (x, mask, described)) = (w.parties[0].inside().0, &nonces[a]);
    let (g, terms) = (h.group().clone(), h.keys.terms);
    let keys = sources::expand(&h.keys, &source.rid, &At::new(&p, &source, a).keys(), &[]);
    let sums = [Weights::new(&p, &D, a, &LATE).sums(x, mask, &keys.k)];
    let made = || case::sums((&g, &terms, 0), (&source, &D, &LATE), (&[a], described), &sums).unwrap();
    let message = case::prove(h, (&made().0, described), made().1, None).unwrap();
    let (case, tail) =
        (made().0, summarize(&h.roster, &g.kid, &made().0, made().1, &message).ok().unwrap().tail);
    let mut value = |beside: &[u8]| {
        let one = |l| Data::decode(Ring::L(17), 1, &ask(&mut w, l, [&case, beside, &tail])?[64..]);
        let all = [1, 2].map(one).into_iter().collect::<Result<Vec<_>, _>>()?;
        Ok::<_, Abort>(read(&terms, Ring::L(17), 1, 0b110, &all, Point::Slot(source.slot(a))).l()[0].0)
    };
    let (first, mut refused, mut right) = (value(described).unwrap(), 0, 0);
    let all: Vec<_> = points.into_iter().map(|mut y| y.remove(a)).collect();
    let truth = read(&terms, Ring::Z(17), 2816, p.all(), &all, Point::Slot(source.slot(a)));
    for place in 0..32 {
        let (mut at, mut found) = (0, 0i64);
        // Lift i of x_1 has 1,280 squares of 17 - i bits and 1,280 replies. The sign has squares of 17 bits alone.
        for i in 0..5 {
            let (width, mut other) = (17 - i % 4 * (i < 4) as usize, described.clone());
            let (reply, square) = (at + 1280 * width + place, at + width * place + 1);
            let changed = if i < 4 { reply } else { square };
            at += 1280 * (width + 1);
            other[changed / 8] ^= 1 << (changed % 8);
            let y = match value(&other) {
                Ok(y) => y,
                Err(why) => {
                    refused += (why == Abort::Malformed) as usize;
                    first
                }
            };
            let power = if i < 4 { i + 1 } else { 2 };
            let odd = y.iter().zip(first).any(|(y, x)| y.wrapping_sub(x) >> power & 1 == 1) as i64;
            let told = (i < 4) as i64 * (described[reply / 8] >> (reply % 8) & 1) as i64;
            found += (odd ^ told) * if i < 4 { 1 << i } else { -15 };
        }
        right += (found == (truth.wide()[place] << 47) as i64 >> 47) as usize;
    }
    outcome(
        "robust-descriptions",
        &[format!(
            "four holders: {refused} of 160 changed descriptions are refused as malformed, and {right} of 32 places of x_1 are read"
        )],
    );
}

/// All four holders and the coordinator are honest. At the first step of a list the link of holder 1 takes bytes from
/// elsewhere under the number of the round: a letter ahead of the true one, or five bytes before or after its answer.
fn link(letter: fn(&mut Vec<u8>), answer_at: Option<usize>) -> String {
    let (mut w, mut first) = (made(1), true);
    w.size = 12;
    w.batch(&mut Meter::new(4));
    let mut turn = w.coordinator.begin(b"", b"approved").unwrap();
    while let Turn::Send(x) = turn {
        let one = |(from, bytes): &(usize, Vec<u8>)| {
            let (mut letters, mut yes) =
                (vec![bytes.clone()], Approval::new(w.parties[0].group(), b"", b"approved"));
            let hit = *from == 1 && last(bytes).0 == NEXT && core::mem::take(&mut first);
            if hit && answer_at.is_none() {
                letters.insert(0, bytes.clone());
                letter(&mut letters[0]);
            }
            let mut sent: Vec<_> =
                letters.iter().flat_map(|y| w.parties[*from].answer(x.number, &mut yes, y)).collect();
            answer_at.filter(|_| hit).into_iter().for_each(|at| sent.insert(at, vec![0; 5]));
            sent.into_iter().map(|bytes| Answer { from: *from, number: x.number, bytes }).collect::<Vec<_>>()
        };
        let answers: Vec<_> = x.to.iter().flat_map(one).collect();
        turn = w.coordinator.round(&answers).unwrap();
    }
    let (named, late) = (w.coordinator.named(), 0b1111 & !w.coordinator.active() & !w.coordinator.named());
    format!("named {:?}, late {:?}", members(named), members(late))
}

#[test]
fn bytes_from_elsewhere_name_an_honest_holder() {
    // The count of positions stands before the 64 bytes of the coin.
    let fewer = |x: &mut Vec<u8>| *x.iter_mut().nth_back(64).unwrap() -= 1;
    let lines = [
        "four honest holders, bytes from elsewhere on the link of holder 1".into(),
        format!("  a copy of the true letter: {}", link(|_| {}, None)),
        format!("  a letter that names one position less: {}", link(fewer, None)),
        format!("  a letter with another coin: {}", link(|x| *x.last_mut().unwrap() ^= 1, None)),
        format!("  five bytes before its answer: {}", link(|_| {}, Some(0))),
        format!("  five bytes after its answer: {}", link(|_| {}, Some(1))),
    ];
    outcome("robust-links", &lines);
}
