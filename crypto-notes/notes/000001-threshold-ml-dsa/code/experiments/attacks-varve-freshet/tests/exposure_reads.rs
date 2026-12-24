//! Varve beside reads of memory, disks and sources. Members run the calls of the crate on a log that shows all posts
//! to all. A thief reads the log and what each play names, and claims the seeds of all views before any vote. The head
//! of shared/memory.rs says how the heap of a play differs from a real one.
#[path = "shared/memory.rs"]
mod memory;
#[path = "shared/varve.rs"]
mod shared;

use attacks_varve_freshet::outcome;
use harness::seed::Seeds;
use shared::*;
use std::collections::{BTreeMap, BTreeSet};
use varve::deal::ROWS;
use varve::session::process_seed;
use varve::setup::{COIN, WIDTH, place};
use varve::table::{gives, short_key, tag};
use varve::{Plan, Setup, field, hash};

const VIEWS: usize = 4;
const SIZES: [usize; 3] = [4, 7, 10];

fn committee(n: usize) -> Committee {
    Committee::new(n, Seeds::Fixed("exposure"))
}

type Vectors = (u16, Vec<Vec<u16>>);

/// The blocks on the heap of a party that may hold its points of a dealing.
fn vectors(s: &Setup, j: u16) -> Vectors {
    let len = s.plan.pairs_len() + COIN;
    let sized = memory::read(j).into_iter().filter(|b| (2 * len..=2 * (len + ROWS)).contains(&b.len()));
    let values =
        |b: Vec<u8>| b.as_chunks().0[..len].iter().map(|&x| u16::from_le_bytes(x)).collect::<Vec<_>>();
    let found: BTreeSet<_> = sized.map(values).filter(|v| v.iter().any(|&x| x != 0)).collect();
    (j, found.into_iter().filter(|v| v.iter().all(|&x| (x as u32) < field::P)).collect())
}

/// The claims from such blocks. One block of each party gives the pads of a dealer if it meets the dealer's tag in row 1.
fn from_vectors(s: &Setup, ran: &Ran, read: &[Vectors]) -> Vec<Seed> {
    let head = &ran.table.head;
    let leaf = field::unpack(&ran.table.rows[0].to_bytes(), head.leaf_len(s, 1)).unwrap();
    let (at, mut pads): (Vec<_>, BTreeMap<_, _>) = (read.iter().map(|r| r.0).collect(), BTreeMap::new());
    for code in 0..read.iter().map(|r| r.1.len()).product() {
        let pick = |rest: &mut usize, r: &Vectors| {
            let row = r.1[*rest % r.1.len()].clone();
            *rest /= r.1.len();
            Some(row)
        };
        let zero =
            field::through(&at, &read.iter().scan(code, pick).collect::<Vec<_>>(), s.plan.pairs_len(), 0);
        let found = tag(&head.coin, &zero[..WIDTH], &zero[s.plan.mask_at(1)..][..WIDTH]);
        let place = leaf[..WIDTH * s.t].chunks(WIDTH).position(|entry| *entry == found);
        pads.extend(place.map(|k| (head.dealers[k], zero)));
    }
    let row = |u| pads.iter().map(|(j, v)| (*j, v[s.plan.pad_at(u)..][..WIDTH].to_vec())).collect();
    from_points(s, &ran.table, row)
}

/// One read of the heaps of some members, after their post of a step. The thief looks for seeds and for whole
/// vectors of points, and for nothing else.
#[test]
fn memories_in_the_session() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n);
        let s = c.setup(1, 1, 1, Plan::plain(VIEWS));
        let (held, mut reads) = (&c.all()[..s.f + 1], Vec::new());
        let points = || held.iter().map(|&j| vectors(&s, j)).collect::<Vec<_>>();
        let read = |step| reads.push((step, read_keys(held), points()));
        let ran = session(&c, &s, &c.fresh(&c.all(), 0), read).unwrap();
        for k in [s.f + 1, s.f] {
            let opens = |(step, keys, points): &(_, Vec<_>, Vec<_>)| {
                let by_seeds = right(&c, &s, &ran, &from_processes(&s, &ran, &keys[..k]).1);
                let by_points = right(&c, &s, &ran, &from_vectors(&s, &ran, &points[..k]));
                format!("{step:?} {by_seeds} {by_points}")
            };
            let steps = reads.iter().map(opens).collect::<Vec<_>>().join(", ");
            got.push(format!(
                "N = {n}, {k} memories, views of {VIEWS} opened by seeds and by points: {steps}"
            ));
        }
        memory::release();
    }
    outcome("varve-memories", &got);
}

/// Lasting secrets, read after all have erased. The last f parties missed the session or did not.
#[test]
fn lasting_secrets_after_erasure() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n);
        let s = c.setup(1, 1, 1, Plan::plain(VIEWS));
        for late in [0, s.f] {
            let ran = session(&c, &s, &c.fresh(&c.all()[..n - late], 0), |_| ()).unwrap();
            for k in [s.t, s.t - 1] {
                let held = &c.all()[n - k..];
                let claims = from_points(&s, &ran.table, |u| points_of(&c, &s, ran.fixed(), held, u));
                got.push(format!(
                    "N = {n}, {late} late, {k} secrets: {} seeds",
                    right(&c, &s, &ran, &claims)
                ));
            }
            memory::release();
        }
    }
    outcome("varve-lasting-secrets", &got);
}

/// The source of fresh bytes on a host.
#[derive(Clone, Copy, Debug)]
enum Kind {
    /// It gives the same bytes at each draw.
    Stuck,
    /// It hashes a key that lasts with a counter.
    Counter,
    /// It replaces its state by a hash of it at each draw.
    Forgets,
}

#[derive(Clone)]
struct Generator(Kind, [u8; 32], u16);

impl Generator {
    fn draw(&mut self) -> [u8; 32] {
        let h =
            |state: &[u8; 32], purpose, count| hash::draw_key(state, 0, &[0; hash::DIGEST], purpose, count);
        match self.0 {
            Kind::Stuck => self.1,
            Kind::Counter => {
                self.2 += 1;
                h(&self.1, 0, self.2)
            }
            Kind::Forgets => {
                let out = h(&self.1, 0, 0);
                self.1 = h(&self.1, 1, 0);
                out
            }
        }
    }
}

/// After all have erased, the thief takes hosts with their lasting secrets and the state of their sources. It draws
/// from each source as it stands and with its counter set back, and tries the state itself.
#[test]
fn fresh_bytes_that_come_again() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n);
        let s = c.setup(1, 1, 1, Plan::plain(VIEWS));
        for kind in [Kind::Stuck, Kind::Counter, Kind::Forgets] {
            let host = |&j: &u16| (j, Generator(kind, c.seeds.get("source", j as usize, 0), 0));
            let mut hosts: Vec<_> = c.all().iter().map(host).collect();
            let fresh: Vec<_> = hosts.iter_mut().map(|(j, source)| (*j, source.draw())).collect();
            let ran = session(&c, &s, &fresh, |_| ()).unwrap();
            let rebuilt = |(j, source): &(u16, Generator)| {
                let (mut on, mut back) = (source.clone(), Generator(kind, source.1, 0));
                let tries = [on.draw(), on.draw(), back.draw(), back.draw(), source.1];
                let mut list = read_keys(&[*j]).remove(0).1;
                list.extend(tries.map(|bytes| *process_seed(c.of(*j), *j, &bytes, &s.sid).seed()));
                (*j, list)
            };
            for k in [s.f + 1, s.f] {
                let (found, claims) =
                    from_processes(&s, &ran, &hosts[..k].iter().map(rebuilt).collect::<Vec<_>>());
                let opened = right(&c, &s, &ran, &claims);
                got.push(format!("N = {n}, {kind:?}, {k} hosts: {found} processes rebuilt, {opened} seeds"));
            }
            memory::release();
        }
    }
    outcome("varve-fresh-bytes", &got);
}

/// The last f parties miss the session. After all have erased, the thief corrupts the lowest helpers. It tries each
/// key on their heaps, as a shared key and as a short key, at the addresses of their files, and adds the points that
/// their lasting secrets give. As built, these keys live on the stack alone, and the variant keeps a copy on the heap.
#[test]
fn keys_of_helpers_after_erasure() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n);
        let s = c.setup(1, 1, 1, Plan::plain(VIEWS));
        let ran = session(&c, &s, &c.fresh(&c.all()[..s.t], 0), |_| ()).unwrap();
        let head = &ran.table.head;
        for k in [s.f + 1, s.f] {
            let held = &head.helpers[..k];
            let read = read_keys(held);
            let points = |u: usize| {
                let leaf = field::unpack(&ran.table.rows[u - 1].to_bytes(), head.leaf_len(&s, u)).unwrap();
                let mut points = points_of(&c, &s, ran.fixed(), held, u);
                for (at, &j) in head.missing.iter().enumerate() {
                    let share = |(h, keys): &(u16, Vec<[u8; 32]>)| {
                        let entry = at * head.helpers.len() + place(&head.helpers, *h).unwrap();
                        let from = head.own_len(&s, u) + 2 * WIDTH * entry;
                        let (offset, due) = leaf[from..from + 2 * WIDTH].split_at(WIDTH);
                        let short = |key| short_key(&head.run, u, j, *h, key);
                        let gives = |key: &_| gives(head, u, j, *h, WIDTH, key, offset, due);
                        let fit = |key| gives(&short(key)).or_else(|| gives(key));
                        Some((*h, keys.iter().find_map(fit)?))
                    };
                    let shares: BTreeMap<_, _> = read.iter().filter_map(share).collect();
                    let (by, rows): (Vec<_>, Vec<_>) = shares.into_iter().unzip();
                    points.extend((!by.is_empty()).then(|| (j, field::through(&by, &rows, WIDTH, 0))));
                }
                points
            };
            let opened = right(&c, &s, &ran, &from_points(&s, &ran.table, points));
            got.push(format!("N = {n}, {} late, {k} helpers corrupted after erasure: {opened} seeds", s.f));
        }
        memory::release();
    }
    outcome("varve-helper-keys", &got);
}
