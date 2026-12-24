//! Frazil for large groups: what ML-KEM seeds and stores that are read later rebuild from the coordinator's record. Set-up,
//! key generation and loads are real runs. The reader holds the recorded messages and the named seeds and stores.
#[path = "../../../frazil-large/tests/common/mod.rs"]
mod common;
#[path = "large/plans.rs"]
mod plans;

use attacks_frazil::{each, forges, inverse, outcome, solve};
use common::World;
use frazil_large::batch;
use frazil_large::items::LOAD;
use frazil_large::key::{Group, Share};
use frazil_large::keygen::{Host, Keygen};
use frazil_large::profile::Profile;
use harness::seed::Seeds;
use large_engine::hash::{self, Digest};
use large_engine::keys::{Keys, Request};
use large_engine::points::Terms;
use large_engine::setup::{self, Setup};
use mldsa::{Poly, Q, ring};
use plans::{second, wires};
use std::collections::HashMap;

type Messages = Vec<Vec<u8>>;

/// The coefficients of s_1 and of the whole key, the words that the check modulo q and the one modulo 2^17 add to a pool
/// with equal slots, and the bytes of a ciphertext.
const S1: usize = 1280;
const BOTH: usize = 2816;
const BETA: usize = 11;
const BETA_17: usize = 256;
const KEM: usize = 1568;

/// A run of pair keys, with the ciphertexts toward each holder.
fn set_up(terms: &Terms, seeds: Seeds) -> (Vec<Keys>, Messages) {
    let kems: Vec<_> = (0..terms.n).map(|j| setup::kem_key(&seeds.get("kem", j, 0))).collect();
    let start = |j| Setup::new(terms, j, &kems, &seeds.get("kem", j, 0), &seeds.get("set-up", j, 0)).unwrap();
    let ((mut all, mut sent), mut replies): ((Vec<_>, Messages), _) =
        ((0..terms.n).map(start).unzip(), Vec::new());
    for round in 1..setup::ROUNDS {
        replies = setup::relay(terms, round, &sent).unwrap();
        (all, sent) = all.into_iter().zip(&replies).map(|(x, r)| x.step(r).unwrap()).unzip();
    }
    let last = setup::relay(terms, setup::ROUNDS, &sent).unwrap();
    (all.into_iter().zip(&last).map(|(x, r)| x.finish(r).unwrap()).collect(), replies)
}

/// The name of a recorded batch, and the messages of its first two rounds.
struct Record {
    rid: Digest,
    rounds: [Messages; 2],
}

/// Honest key generations until one passes, with the record of its second batch.
fn generate(p: &Profile, keys: &[Keys], seeds: Seeds) -> (Vec<Share>, Record) {
    let kems = common::record(p, seeds);
    let one = |run: u64| {
        let (mut host, mut kept) = (Host::new(p, &keys[0].name()).unwrap(), Vec::new());
        let start = |k: &Keys| Keygen::new(p, &kems, k, &seeds.get("keygen", k.me(), run)).unwrap();
        let (mut all, mut sent): (Vec<_>, Messages) = keys.iter().map(start).unzip();
        for round in 0.. {
            let (replies, number) = (host.round(&sent).ok()?, run << 16 | round);
            kept.push((sent, replies[0].clone()));
            if all[0].waits_for_end() {
                let end = |(x, k): (Keygen, &Keys)| {
                    x.finish(k, &[], &replies[k.me()], &seeds.get("own", k.me(), number))
                };
                let shares = all.into_iter().zip(keys).map(end).collect::<Result<Vec<_>, _>>().ok()?;
                // The request of the second batch ends the reply to the first list: two names, a length, a body of 64
                // bytes and the salts.
                let len = 64 + 64 + 4 + 64 + 64 * keys.len();
                let request =
                    |b: &Vec<u8>| Request::decode(&b[b.len().saturating_sub(len)..], keys.len()).ok();
                let at = kept.iter().position(|x| {
                    request(&x.1).is_some_and(|r| r.setup == keys[0].name() && r.body.len() == 64)
                })?;
                let rid = request(&kept[at].1).unwrap().name(&second(p));
                return Some((
                    shares,
                    Record { rid, rounds: [kept[at + 1].0.clone(), kept[at + 2].0.clone()] },
                ));
            }
            let step = |(x, k): (&mut Keygen, &Keys)| {
                x.step(k, &replies[k.me()], &seeds.get("keys", k.me(), number))
            };
            let steps = std::thread::scope(|s| {
                let busy: Vec<_> = all.iter_mut().zip(keys).map(|x| s.spawn(|| step(x))).collect();
                busy.into_iter().map(|x| x.join().unwrap()).collect::<Result<_, _>>()
            });
            sent = steps.ok()?;
        }
        None
    };
    (0..8).find_map(one).unwrap()
}

/// The pair keys that a reader holds, by the numbers of both ends.
struct Reader(HashMap<(usize, usize), [u8; 32]>);

impl Reader {
    /// From the seeds and the stores of some holders, and the recorded ciphertexts.
    fn new((keys, record): (&[Keys], &Messages), seeds: &[(usize, [u8; 64])], stores: &[usize]) -> Reader {
        let (mut out, name) = (HashMap::new(), keys[0].name());
        let secret = |(to, seed): &(usize, [u8; 64]), from: usize| {
            let text = &record[*to][KEM * (from - (from > *to) as usize)..][..KEM];
            kem::decapsulate(kem::Set::MlKem1024, seed, text).unwrap()
        };
        for (a, b) in seeds.iter().flat_map(|a| seeds.iter().map(move |b| (a, b))).filter(|x| x.0.0 < x.1.0) {
            let (mut key, ends) = ([0; 32], [a.0 as u8, b.0 as u8]);
            let parts: [&[u8]; 4] = [&name, &ends, &secret(b, a.0)[..], &secret(a, b.0)[..]];
            hash::oracle("large-engine/setup-pair", &parts).squeeze(&mut key);
            out.extend([((a.0, b.0), key), ((b.0, a.0), key)]);
        }
        for (&j, l) in
            stores.iter().flat_map(|j| (0..keys.len()).map(move |l| (j, l))).filter(|x| *x.0 != x.1)
        {
            // Terms, number, name and digest of the holders come before the pair keys.
            let key = keys[j].encode()[3 + 1 + 64 + 64 + 32 * l..][..32].try_into().unwrap();
            out.extend([((j, l), key), ((l, j), key)]);
        }
        Reader(out)
    }
}

fn values(b: &[u8], from: usize, count: usize) -> Vec<u32> {
    let bit = |i: usize| (b[i / 8] >> (i % 8) & 1) as u32;
    (0..count).map(|k| (0..23).fold(0, |s, i| s | bit(from + 23 * k + i) << i)).collect()
}

fn product(all: impl Iterator<Item = u32>) -> u32 {
    all.fold(1, ring::mul)
}

/// A place by values modulo q whose masks have equal slots. They are the first words of their pool.
struct Place {
    /// The words of the pool, and the opened values that are coefficients of the key.
    words: usize,
    count: usize,
    /// The words of a pool modulo 2^17 that comes before it, and the bits before the place in round 2.
    before: usize,
    skip: usize,
}

/// The opened values with the masks of the known dealers added back, and the columns of the mix for the other dealers.
struct Opened {
    groups: usize,
    values: Vec<u32>,
    hidden: Vec<Vec<u32>>,
}

impl Place {
    fn open(&self, t: &Terms, r: &Record, reader: &Reader) -> Opened {
        // The first two messages start with a MAC of 256 bits toward each other holder.
        let (m, f, macs) = (t.n, t.f, 256 * (t.n - 1));
        let groups = self.words.div_ceil(m - f);
        let (rows, x) = (self.words.div_ceil(groups), |j: usize| t.number(j) as u32 + 1);
        let apart = |j: usize, all: &[usize]| {
            product(all.iter().filter(|&&l| l != j).map(|&l| ring::sub(x(j), x(l))))
        };
        let all: Vec<_> = (0..m).collect();
        let at_zero =
            |j| product(all.iter().filter(|&&l| l != j).map(|&l| Q - x(l)).chain([inverse(apart(j, &all))]));
        let mut sums = vec![0; self.count];
        for message in &r.rounds[1] {
            let terms = values(message, macs + self.skip, self.count);
            sums.iter_mut().zip(terms).for_each(|(s, y)| *s = ring::add(*s, y));
        }
        // A dealer of the earlier pool has 8 words in each group. It draws 8 values of 3 bytes for each toward a holder,
        // and lists 17 bits on all columns of the holders that are not free, but for one column.
        let wide = self.before.div_ceil(8 * (m - f));
        let deals = |rank: usize| wide > 0 && rank < self.before.div_ceil(8 * wide) + f;
        let mut out = Opened { groups, values: sums, hidden: Vec::new() };
        for rank in 0..rows + f {
            let (p, early) = ((r.rid[0] as usize + rank) % m, deals(rank) as usize);
            let column: Vec<_> = if rank < rows {
                (0..rows).map(|i| (i == rank) as u32).collect()
            } else {
                (0..rows).map(|i| inverse(ring::sub(i as u32, (m - f + rank - rows) as u32))).collect()
            };
            // The holders after p are f free ones, one whose point fixes the value, and those that the list corrects.
            let listed = |j: usize| ((j + m - p - 1) % m).checked_sub(f + 1);
            let from = macs + early * 17 * 8 * wide * (8 * (m - f - 1) - 1);
            let list = |k: usize| values(&r.rounds[0][p], from + 23 * groups * k, groups);
            let point = |j: usize| {
                let key = reader.0.get(&(t.number(p), t.number(j)))?;
                let ends = [t.number(p) as u8, t.number(j) as u8];
                let (mut stream, mut y) =
                    (hash::prf(key, "large-engine/deal", &[&r.rid, &ends]), vec![0; groups]);
                stream.squeeze(&mut vec![0; early * 8 * 8 * 3 * wide]);
                hash::residues(&mut stream, &mut y);
                let less = listed(j).map_or(vec![0; groups], list);
                Some((j, y.iter().zip(less).map(|(a, b)| ring::sub(*a, b)).collect::<Vec<_>>()))
            };
            let known: Vec<_> = (0..m).filter(|&j| j != p).filter_map(point).take(f + 1).collect();
            // Up to f points tell nothing of the value of a word. Such a dealer is set aside, so f + 1 seeds, or f
            // stores with at most one seed, give no equation by construction.
            if known.len() <= f {
                out.hidden.push(column);
                continue;
            }
            // A word is its value plus a multiple of the polynomial that vanishes on the slots.
            let at: Vec<_> = known.iter().map(|y| y.0).collect();
            let by =
                |j: usize| inverse(product((0..t.slots).map(|s| x(j) + s as u32).chain([apart(j, &at)])));
            let scale = inverse(at.iter().fold(0, |s, &j| ring::add(s, by(j))));
            let mut word = vec![0; groups];
            let parts = known.iter().map(|(j, y)| (ring::mul(by(*j), scale), y.clone()));
            let lists = (0..m).filter(|&j| j != p).filter_map(|j| Some((at_zero(j), list(listed(j)?))));
            for (factor, y) in parts.chain(lists) {
                word.iter_mut().zip(y).for_each(|(s, y)| *s = ring::add(*s, ring::mul(factor, y)));
            }
            for i in 0..self.count {
                out.values[i] = ring::add(out.values[i], ring::mul(column[i / groups], word[i % groups]));
            }
        }
        out
    }
}

/// A basis of the vectors on the first rows that vanish on all columns.
fn kernel(columns: &[Vec<u32>], rows: usize) -> Vec<Vec<u32>> {
    let mut basis: Vec<Vec<u32>> = (0..rows).map(|i| (0..rows).map(|k| (i == k) as u32).collect()).collect();
    for c in columns {
        let dot = |v: &Vec<u32>| v.iter().zip(c).fold(0, |s, (a, b)| ring::add(s, ring::mul(*a, *b)));
        if let Some(at) = basis.iter().position(|v| dot(v) != 0) {
            let pivot = basis.remove(at);
            let over = inverse(dot(&pivot));
            for v in &mut basis {
                let by = ring::mul(dot(v), over);
                v.iter_mut().zip(&pivot).for_each(|(a, b)| *a = ring::sub(*a, ring::mul(by, *b)));
            }
        }
    }
    basis
}

/// An equation on coefficients of (s_1, s_2).
type Equation = (Vec<(usize, u32)>, u32);

impl Opened {
    /// The equations of each group.
    fn equations(&self) -> Vec<Vec<Equation>> {
        let group = |g: usize| {
            let places: Vec<_> = (g..self.values.len()).step_by(self.groups).collect();
            let one = |v: Vec<u32>| {
                let sum =
                    places.iter().zip(&v).fold(0, |s, (&i, a)| ring::add(s, ring::mul(*a, self.values[i])));
                (places.iter().copied().zip(v).filter(|x| x.1 != 0).collect(), sum)
            };
            kernel(&self.hidden, places.len()).into_iter().map(one).collect()
        };
        (0..self.groups).map(group).collect()
    }
}

/// The coefficients that the equations of a group fix within [-4, 4], by a search from both halves. It skips groups of
/// more than ten places.
fn searched(group: &[Equation]) -> Vec<Equation> {
    let mut places: Vec<_> = group.iter().flat_map(|e| e.0.iter().map(|x| x.0)).collect();
    places.sort();
    places.dedup();
    let (half, digit) = (places.len() / 2, |k: usize, i: usize| (k / 9usize.pow(i as u32) % 9) as i32 - 4);
    let factor = |e: &Equation, i: usize| e.0.iter().find(|x| x.0 == i).map_or(0, |x| x.1);
    let sums = |part: &[usize]| {
        let grow = |all: Vec<Vec<u32>>, &i: &usize| {
            let add = |v: &Vec<u32>, d| {
                v.iter().zip(group).map(|(s, e)| ring::add(*s, ring::mul(factor(e, i), d))).collect()
            };
            (-4..5).flat_map(|d| all.iter().map(move |v| add(v, ring::from_signed(d)))).collect()
        };
        part.iter().fold(vec![vec![0; group.len()]], grow)
    };
    if places.is_empty() || places.len() > 10 {
        return Vec::new();
    }
    let mut left: HashMap<Vec<u32>, Vec<usize>> = HashMap::new();
    sums(&places[..half]).into_iter().enumerate().for_each(|(k, v)| left.entry(v).or_default().push(k));
    let rest = |v: Vec<u32>| group.iter().zip(v).map(|(e, y)| ring::sub(e.1, y)).collect::<Vec<_>>();
    let fits = |(k, v)| left.get(&rest(v)).into_iter().flatten().map(move |&l| (l, k));
    let found: Vec<_> = sums(&places[half..]).into_iter().enumerate().flat_map(fits).collect();
    let [(l, k)] = found[..] else { return Vec::new() };
    let value = |i: usize| if i < half { digit(l, i) } else { digit(k, i - half) };
    places.iter().enumerate().map(|(i, &at)| (vec![(at, 1)], ring::from_signed(value(i)))).collect()
}

/// Whether elimination on the equations, with s_2 = t - A s_1, gives a key that signs a new message under the stock verifiers.
fn key(group: &Group, all: &[Equation]) -> bool {
    // The stored group ends with t, from byte 165 on.
    let t = seed_engine::wire::take_residues(&group.encode()[165..], BOTH - S1).unwrap();
    let a = mldsa::sample::expand_a(mldsa::Set::MlDsa65, group.pk()[..32].try_into().unwrap());
    let column = |l: usize| {
        let (mut e, mut image) = ([[0; 256]; 5], [[0; 256]; 6]);
        e[l][0] = 1;
        a.times(&e, &mut image);
        image
    };
    let columns: [[Poly; 6]; 5] = core::array::from_fn(column);
    let entry = |v: &Poly, x: usize, r: usize| if x <= r { v[r - x] } else { ring::sub(0, v[256 + r - x]) };
    let row = |(terms, sum): &Equation| {
        let (mut out, mut sum) = (vec![0; S1], *sum);
        for &(i, by) in terms {
            if i < S1 {
                out[i] = ring::add(out[i], by);
                continue;
            }
            let i = i - S1;
            sum = ring::sub(sum, ring::mul(by, t[i]));
            let less = |c: usize| ring::mul(by, entry(&columns[c / 256][i / 256], c % 256, i % 256));
            (0..S1).for_each(|c| out[c] = ring::sub(out[c], less(c)));
        }
        (out, sum)
    };
    let (m, b): (Vec<_>, Vec<_>) = all.iter().map(row).unzip();
    let t: [Poly; 6] = t.as_chunks().0.try_into().unwrap();
    m.len() >= S1 && solve(m, b).is_some_and(|s| forges(group.pk(), &t, &s))
}

/// The key, or why elimination gives none.
fn told(group: &Group, all: &[Equation]) -> &'static str {
    if all.len() < S1 {
        "too few"
    } else if key(group, all) {
        "the key"
    } else {
        "no key"
    }
}

/// The second batch of key generation opens each coefficient less a mask. The reader picks holders by their rank among
/// the dealers of the masks, which the record shows: the first ones, the last ones, or two of the last ones and then
/// the first. The argument least is the first count of last dealers at which elimination alone gives the key.
fn from_key_generation(p: Profile, least: usize) -> Vec<String> {
    let (t, n, f, seeds) = (p.t, p.terms.n, p.terms.f, Seeds::Fixed("seeds"));
    let (keys, texts) = set_up(&p.terms, seeds);
    let (shares, record) = generate(&p, &keys, seeds);
    // Two gates on 128 and 64 bits, with eight planes each, come first in round 2.
    let place = Place { words: p.values() * wires(&p) + BETA, count: BOTH, before: 0, skip: 8 * (128 + 64) };
    let read = |&(count, stores, last): &(usize, usize, usize)| {
        let dealer = |i: usize| (record.rid[0] as usize + if i < last { n - 1 - i } else { i - last }) % n;
        let own: Vec<_> = (0..count).map(|i| (dealer(i), seeds.get("kem", dealer(i), 0))).collect();
        let held: Vec<_> = (count..count + stores).map(dealer).collect();
        let all = place.open(&p.terms, &record, &Reader::new((&keys, &texts), &own, &held)).equations();
        let (plain, found): (Vec<_>, Vec<_>) = (all.concat(), all.iter().flat_map(|g| searched(g)).collect());
        let ([x, y], a, b) = ([&plain, &found].map(|x| told(shares[0].group(), x)), plain.len(), found.len());
        let (form, which) = (
            if p.absent { ", absent form" } else { "" },
            ["first", "two last and first", "last"][last.min(4) / 2],
        );
        let search = if a == BOTH { "no search".into() } else { format!("values found by search {b}, {y}") };
        format!(
            "{t} of {n}{form}, seeds {count}, stores {stores}, {which} dealers: equations {a}, {x}; {search}"
        )
    };
    let all =
        [(f + 1, 0, 0), (f + 2, 0, 0), (f + 2, 0, 2), (1, f, 0), (2, f, 0), (least - 1, 0, n), (least, 0, n)];
    let stores = [(0, f, 0), (0, f + 1, 0), (0, f + 1, n)];
    each(&[&all[..if p.absent { 2 } else { 7 }], &stores].concat(), read)
}

fn row(t: usize, n: usize, f: usize) -> Profile {
    Profile::row(t, n, f).unwrap()
}

#[test]
#[ignore = "over a minute of processor time"]
fn seeds_and_the_record_of_key_generation() {
    let all = [from_key_generation(row(5, 7, 2), 5), from_key_generation(row(5, 7, 2).with_absent(), 5)];
    outcome("large-seeds", &all.concat());
}

#[test]
#[ignore = "some minutes of processor time"]
fn seeds_and_the_record_of_key_generation_among_more() {
    let all = [(row(9, 13, 4), 9), (row(17, 25, 8), 16), (row(17, 25, 8).with_absent(), 16)];
    outcome("large-seeds-more", &all.map(|(p, least)| from_key_generation(p, least)).concat());
}

/// A load among the seated holders.
fn load(w: &mut World, number: u64) -> Record {
    let (ids, seeds, asks) = (w.all.clone(), w.seeds, w.coordinator.ask());
    let salt = |(i, &j): (usize, &usize)| w.parties[j].salt(&seeds.get("salt", j, number), &asks[i]).unwrap();
    let salts: Vec<_> = ids.iter().enumerate().map(salt).collect();
    let request = w.coordinator.request(&LOAD, &salts).unwrap();
    let join = |&j: &usize| w.parties[j].join(&seeds.get("join", j, number), &request).unwrap();
    let (mut sent, mut kept): (Messages, _) = (ids.iter().map(join).collect(), Vec::new());
    for round in 0.. {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        kept.push(sent);
        let mut step =
            |(&j, r): (&usize, &Vec<u8>)| w.parties[j].step(&seeds.get("step", j, number << 16 | round), r);
        sent = ids.iter().zip(&replies).map(|x| step(x).unwrap()).collect();
        if last {
            break;
        }
    }
    w.discard();
    let rid = Request::decode(&request, ids.len()).unwrap().name(&batch::plan(&w.here, &LOAD).unwrap());
    Record { rid, rounds: [kept[0].clone(), kept[1].clone()] }
}

/// Each load opens s_1 less new masks. The first T holders load on one slot, and the reader holds 0, 2, 4, ... and then 1. It
/// counts the loads until elimination gives the key, alone or after the search.
fn from_loads((t, n, f): (usize, usize, usize)) -> Vec<String> {
    let (p, seeds) = (Profile::row(t, n, f).unwrap().with_absent(), Seeds::Fixed("loads"));
    let (keys, texts) = set_up(&p.terms, seeds);
    let (shares, kept) =
        (generate(&p, &keys, seeds).0, keys.iter().map(|k| Keys::decode(&k.encode()).unwrap()));
    let mut w = World::of(shares, kept.collect(), seeds, (0, 0));
    w.seat(&(0..t).collect::<Vec<_>>());
    let records: Vec<_> = (0..16).map(|number| load(&mut w, number)).collect();
    let group = w.parties[0].group();
    let place = Place { words: S1 + BETA, count: S1, before: BOTH + BETA_17, skip: 17 * BOTH };
    let read = |&(count, stores): &(usize, usize)| {
        let own: Vec<_> = (0..count).map(|i| (2 * i % t, seeds.get("kem", 2 * i % t, 0))).collect();
        let held: Vec<_> = (count..count + stores).map(|i| 2 * i % t).collect();
        let reader = Reader::new((&keys, &texts), &own, &held);
        let until = |search: bool| {
            let mut groups: Vec<Vec<Equation>> = Vec::new();
            let ends = |r: &Record| {
                let more = place.open(&w.here.terms, r, &reader).equations();
                groups.resize(more.len(), Vec::new());
                groups.iter_mut().zip(more).for_each(|(g, x)| g.extend(x));
                let all: Vec<_> =
                    if search { groups.iter().flat_map(|g| searched(g)).collect() } else { groups.concat() };
                key(group, &all)
            };
            records.iter().position(ends).map_or("none in 16".into(), |x| format!("{}", x + 1))
        };
        format!(
            "{t} of {n}, seeds {count}, stores {stores}: loads until the key {}, with the search {}",
            until(false),
            until(true)
        )
    };
    each(&[(f + 1, 0), (f + 2, 0), (1, f), (2, f), (0, f + 1)], read)
}

#[test]
fn seeds_and_the_record_of_loads() {
    outcome("large-loads", &from_loads((5, 7, 2)));
}

#[test]
#[ignore = "some minutes of processor time"]
fn seeds_and_the_record_of_loads_among_more() {
    outcome("large-loads-more", &[from_loads((9, 13, 4)), from_loads((17, 25, 8))].concat());
}
