//! A sweep of single false replies to a replayed signer. After each lie the replay goes on as far as its checks allow,
//! and each of its messages is compared with that of the true run, less the pads that the corrupt parties know.
use crate::wire::{self, CUT, Field, Pad, Q2, READY, Route};
use crate::world::{Change, Record, Replay, Twin, World, check_share};
use moulin_core::hash::{encode, g, spans};
use moulin_core::pack::{Vector, len};
use moulin_unaided::engine::Engine;
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// What a field shows against the true run.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Shown {
    /// The same bytes.
    Same,
    /// Values on another digest or in another session that are not close to the old ones. Up to 30 bits, close means
    /// equal. Chance is allowed one value of a padded field, and one in sixteen of a field in the clear.
    Fresh,
    /// A commitment on new coins.
    Committed,
    /// Values in the clear, or under the old pad, that moved as those of the twin did.
    Moved,
    /// Such values in a round that the twin does not reach.
    Unmatched,
    /// Such values that moved otherwise, so that their change reads a secret.
    Leak,
    /// Values on another digest or in another session, of which some came back.
    Returned,
}

struct Lie<'a> {
    round: usize,
    name: String,
    change: Box<Change<'a>>,
}

/// Changes value i of the vectors that start at a byte.
fn alter(bytes: &mut [u8], at: usize, forms: &[Vector], change: impl Fn(usize, u128, u128) -> u128) {
    let (range, mut k) = (at..at + len(forms), 0);
    let mut x = wire::read(forms, &bytes[range.clone()]);
    for v in forms {
        let modulus = if v.modulus == 0 { 1 << v.bits } else { v.modulus as u128 };
        x[k..k + v.count].iter_mut().enumerate().for_each(|(i, x)| *x = change(k + i, *x, modulus) % modulus);
        k += v.count;
    }
    bytes[range].copy_from_slice(&wire::write(forms, &x));
}

/// Lies on single values of each field, at so many places of it, and on the handed products and the request.
fn lies<'a>(record: &Record, me: usize, places: usize) -> Vec<Lie<'a>> {
    let mut out = Vec::new();
    let mut add = |round, name: String, change: Box<Change<'a>>| out.push(Lie { round, name, change });
    for r in 0..record.rounds.len() - 1 {
        let fields = record.fields(r, me);
        for (n, f) in fields.iter().enumerate() {
            let (like, count) =
                (|k: usize| fields[k].name == f.name, f.shown().iter().map(|v| v.count).sum::<usize>());
            if n > 0 && n + 1 < fields.len() && like(n - 1) && like(n + 1) && n % 12 != 0 {
                continue;
            }
            let mut spots = Vec::from_iter((0..places).map(|k| (2 * k + 1) * count / (2 * places)));
            if matches!(f.route, Route::List | Route::Echo) {
                spots = Vec::from_iter((0..3).filter(|&i| i != me).map(|i| (3 * i + 1) * count / 9));
            }
            let mut on =
                |at: usize, what: &str, by: fn(u128, u128) -> u128| {
                    let change =
                        move |f: &[Field], common: &mut Vec<u8>, _: &mut Vec<u8>| {
                            alter(common, f[n].common.start, &f[n].shown(), |i, x, m| {
                                if i == at { by(x, m) } else { x }
                            })
                        };
                    add(r, format!("{} {what}", f.name), Box::new(change));
                };
            for at in spots.into_iter().filter(|_| count > 0) {
                on(at, "+ 1", |x, _| x + 1);
                match (f.pad, f.route, r) {
                    (Pad::Key, ..) => on(at, "+ gap", |x, _| x + (29 << 13)),
                    (_, Route::Products, _) => on(at, "x 4", |x, _| 4 * x),
                    (.., 10) => on(at, "1 - x", |x, m| 1 + m - x),
                    _ => {}
                }
            }
            if f.pad == Pad::Key {
                let change = move |f: &[Field], common: &mut Vec<u8>, _: &mut Vec<u8>| {
                    alter(common, f[n].common.start, &f[n].shown(), |i, x, _| {
                        x + (29 << 13) * (i as u128).pow(3)
                    })
                };
                add(r, "key step, all".into(), Box::new(change));
            }
            if f.route == Route::Echo {
                for at in [0, 32] {
                    add(r, "tag".into(), Box::new(move |_, _, private| private[at] ^= 1));
                }
            }
            if f.route == Route::Products {
                let held = wire::values(f.private.len());
                let mut shift = |name: &str, pick: Box<dyn Fn(usize) -> bool + Sync>| {
                    let change = move |f: &[Field], _: &mut Vec<u8>, private: &mut Vec<u8>| {
                        let by = wire::read(&[Vector::integers(held.count, 40)], &{
                            let mut bytes = vec![0; 5 * held.count];
                            g("shift", &[]).fill(&mut bytes);
                            bytes
                        });
                        alter(private, f[n].private.start, &[held], |i, x, _| {
                            x + if pick(i) { by[i] } else { 0 }
                        })
                    };
                    add(r, format!("handed products, {name}"), Box::new(change));
                };
                shift("all", Box::new(|_| true));
                shift("all but the key's MACs", Box::new(|i| i >= 3 * wire::N || i % wire::N >= 2_946));
                for k in 0..4 * places {
                    let at = (2 * k + 1) * held.count / (8 * places);
                    shift("one", Box::new(move |i| i == at));
                }
            }
        }
    }
    let request = |change: fn(&mut Vec<u8>, &mut Vec<u8>)| -> Box<Change<'a>> {
        Box::new(move |_, common, _| {
            let mut p = Vec::from_iter(spans(common, 3).unwrap().iter().map(|s| s.of(common).to_vec()));
            let (listed, message) = p[1..].split_at_mut(1);
            change(&mut listed[0], &mut message[0]);
            *common = encode(&[&p[0], &p[1], &p[2]]).to_vec();
        })
    };
    add(READY, "another message".into(), request(|_, message| message.push(0)));
    add(READY, "one attempt".into(), request(|listed, _| *listed = vec![1, listed[1]]));
    out
}

/// The values of a field of message r, less known pads, each with its modulus and the slack of its rounding.
fn values(replay: &Replay, r: usize, f: &Field, known: &[usize]) -> Vec<(u128, u128, u128)> {
    let (message, view) = &replay.sent[r];
    let forms = if let Pad::On(_) = f.pad { vec![wire::values(message.len())] } else { f.entry.clone() };
    let mut x = wire::read(&forms, &message[f.sent.start..f.sent.start + len(&forms)]);
    if f.pad == Pad::Key {
        x.iter_mut().for_each(|x| *x = (*x << CUT) % Q2);
    }
    view.strip(f.pad, r, known, &mut x);
    let ring = |v: &Vector| match (f.pad, v.modulus) {
        (Pad::Key, _) => (Q2, 2 << CUT),
        (_, 0) => (1 << v.bits, 0),
        (_, m) => (m as u128, u128::from(v.bits == 46 && f.route == Route::Products)),
    };
    let rings = forms.iter().flat_map(|v| std::iter::repeat_n(ring(v), v.count));
    x.into_iter().zip(rings).map(|(x, (m, slack))| (x, m, slack)).collect()
}

type Values = Vec<(u128, u128, u128)>;

fn minus(a: &Values, b: &Values) -> Values {
    a.iter().zip(b).map(|(a, b)| ((a.0 + a.1 - b.0) % a.1, a.1, a.2)).collect()
}

/// The count of values within a bound of 0.
fn near(d: &Values, bound: impl Fn(u128, u128) -> u128) -> usize {
    d.iter().filter(|d| d.0.min(d.1 - d.0) <= bound(d.1, d.2)).count()
}

/// What a field shows on another digest or in another session, by its change with and without the known pads.
fn elsewhere(d: &Values, raw: &Values, clear: bool) -> Shown {
    let most = if clear { d.len() / 16 } else { 1.min(d.len() / 16) };
    let back = |d: &Values| near(d, |m, slack| slack.max(m >> 30)) > most;
    if back(d) || back(raw) { Shown::Returned } else { Shown::Fresh }
}

/// The rounds that open the tosses, with their names.
const TOSSES: [(usize, &str); 3] = [(2, "toss-1"), (12, "toss-2"), (14, "toss-3")];

/// The piece of toss k, once its commitment has opened.
fn piece(replay: &Replay, k: usize) -> Option<Values> {
    let ((r, name), made) = (TOSSES[k], &replay.sent.get(1)?.0[128 * k..128 * (k + 1)]);
    let (opening, view) = replay.sent.get(r)?;
    let opened = view.commit(view.me, name, &opening[..64], &made[64..]);
    assert!(opened[..64] == made[..64], "the opening meets the commitment");
    Some(opened[64..].iter().map(|&x| (x.into(), 256, 0)).collect())
}

/// The padded check share as a field of the round in which it was committed.
fn checked(replay: &Replay, known: &[usize]) -> Option<Values> {
    let mut x = check_share(replay)?;
    replay.sent[18].1.strip(Pad::On("u/check"), 18, known, &mut x);
    Some(x.into_iter().map(|x| (x, moulin_core::field::P as u128, 0)).collect())
}

/// The counts of what each field showed after each kind of lie, and of the ways in which replays ended.
#[derive(Default)]
pub struct Tally {
    pub shown: BTreeMap<(Shown, String, String), usize>,
    pub ends: BTreeMap<String, usize>,
    pub lies: usize,
}

impl Tally {
    /// The lies and fields that showed this.
    pub fn of(&self, shown: Shown) -> Vec<String> {
        let of = self.shown.keys().filter(|key| key.0 == shown);
        of.map(|(_, lie, field)| format!("{lie} -> {field}")).collect()
    }
}

/// The sweep on the signer at place me. The pads and tags of the parties in corrupt are known.
pub fn sweep<E: Engine>(w: &World, record: &Record, me: usize, corrupt: &[usize], places: usize) -> Tally {
    let (start, twin, others) =
        (w.start(me, 0), Twin::new::<E>(w, record, me), Vec::from_iter((0..3).filter(|&i| i != me)));
    let truth = w.replay::<E>(record, &start, corrupt, None, usize::MAX);
    assert!(
        truth.end.is_none() && (0..truth.sent.len()).all(|r| truth.sent[r].0 == record.rounds[r].sent[me])
    );
    for r in 1..truth.sent.len() {
        for f in record.fields(r, me).iter().filter(|f| len(&f.entry) > 0) {
            let x = values(&truth, r, f, corrupt);
            let none = minus(&x, &x);
            assert_eq!(
                elsewhere(&none, &none, f.pad == Pad::Clear),
                Shown::Returned,
                "{} can return",
                f.name
            );
        }
    }
    let calm = w.replay::<E>(&twin.record, &twin.start(), &others, None, usize::MAX);
    assert_eq!(calm.sent.len(), if record.lattice { 16 } else { truth.sent.len() }, "the twin runs");
    let (lies, next, tally) = (lies(record, me, places), AtomicUsize::new(0), Mutex::new(Tally::default()));
    let one = |lie: &Lie| {
        let told = Some((lie.round, &*lie.change));
        let (branch, mut moved) = (w.replay::<E>(record, &start, corrupt, told, usize::MAX), None);
        let mut seen = Vec::new();
        let mut judge = |r: usize,
                         name: &str,
                         clear: bool,
                         of: &dyn Fn(&Replay, &[usize]) -> Option<Values>| {
            let Some(d) = of(&branch, corrupt).map(|new| minus(&new, &of(&truth, corrupt).unwrap())) else {
                return;
            };
            let (old, new) = (&truth.sent[r].1, &branch.sent[r].1);
            if old.sid != new.sid || (!clear && old.digest != new.digest) {
                let raw = minus(&of(&branch, &[]).unwrap(), &of(&truth, &[]).unwrap());
                seen.push((elsewhere(&d, &raw, clear), name.to_string()));
                if old.sid != new.sid || corrupt.len() < 2 {
                    return;
                }
            }
            let shown = if near(&d, |_, slack| if slack > 1 { slack } else { 0 }) == d.len() {
                Shown::Same
            } else if name.starts_with("load-") && d[..8].iter().any(|d| d.0 != 0) {
                Shown::Committed
            } else {
                let last = branch.sent.len() - 1;
                let twin = moved
                    .get_or_insert_with(|| w.replay::<E>(&twin.record, &twin.start(), &others, told, last));
                match (of(twin, &others), of(&calm, &others)) {
                    (Some(a), Some(b)) if near(&minus(&d, &minus(&a, &b)), |_, s| 2 * s) == d.len() => {
                        Shown::Moved
                    }
                    (Some(_), Some(_)) => Shown::Leak,
                    _ => Shown::Unmatched,
                }
            };
            seen.push((shown, name.to_string()));
        };
        for r in lie.round + 1..branch.sent.len() {
            for f in record.fields(r, me).iter().filter(|f| len(&f.entry) > 0) {
                let of = |x: &Replay, known: &[usize]| (r < x.sent.len()).then(|| values(x, r, f, known));
                judge(r, f.name, f.pad == Pad::Clear, &of);
            }
        }
        for (k, (r, name)) in TOSSES.into_iter().enumerate().filter(|toss| lie.round < toss.1.0) {
            judge(r, &format!("piece of {name}"), true, &|x, _| piece(x, k));
        }
        if lie.round < 18 {
            judge(18, "check share", false, &checked);
        }
        let mut tally = tally.lock().unwrap();
        tally.lies += 1;
        *tally.ends.entry(format!("{:?}", branch.end)).or_default() += 1;
        for (shown, field) in seen {
            *tally.shown.entry((shown, format!("{} {}", lie.round, lie.name), field)).or_default() += 1;
        }
    };
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(1, usize::from) {
            s.spawn(|| while lies.get(next.fetch_add(1, Relaxed)).map(one).is_some() {});
        }
    });
    tally.into_inner().unwrap()
}
