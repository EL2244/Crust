//! The sealed form: signing, refusals, draws, and plays by copies. Each play fails on the sealed form, and works on
//! the plain form. All but the play on noise also work on the sealed form with seals that read no tag.
mod common;

use common::copies::{copy, forges, salt, solve, store, unseal};
use common::hand::{SIZES, answers, approval, join, set, until};
use common::{World, keys};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::{Poly, Q, ring};
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::name::Request;
use seed_engine::prime::{self, P};
use seed_engine::program::Plan;
use seed_engine::relay::Relay;
use seed_engine::sealed::rule::TAGS;
use seed_engine::sealed::{Process, attach, load};
use seed_engine::{gr, wire};
use serac::coordinator::{Turn, Want};
use serac::key::Group;
use serac::keygen::{self, Keygen};
use serac::order::{Name, Order, Task};
use serac::party::{NEXT, REPLY, START};
use serac::profile::Profile;
use serac::view::{Limits, View};
use serac::{Abort, Party, attempts, dealer, kits, nonces, rule};

type Cell = (usize, usize, usize);

#[derive(Clone, Copy, PartialEq)]
enum Form {
    Plain,
    Untagged,
    Sealed,
}
use Form::*;

fn row((t, n, f): Cell, stages: usize, sealed: bool) -> Profile {
    let p = Profile::row(t, n, f, stages).unwrap();
    if sealed { p.sealed() } else { p }
}

/// A set-up and a key with no dealer, the same at each call with this label.
fn generated(cell: Cell, stages: usize, sealed: bool, label: &'static str) -> World {
    let (p, seeds) = (row(cell, stages, sealed), Seeds::Fixed(label));
    let mut w = World::generated(&mut Meter::new(cell.1), &p, Long::Aes, seeds).unwrap();
    w.coordinator.look_ahead = false;
    w
}

#[test]
fn both_kinds_sign_on_both_forms_of_streams() {
    for (cell, stages) in [((2, 3, 1), 1), ((3, 3, 1), 2), ((3, 4, 1), 3), ((3, 5, 2), 2), ((5, 7, 2), 2)] {
        let (p, mut m) = (row(cell, stages, true), Meter::new(cell.1));
        for long in [Long::Aes, Long::Keccak] {
            let mut w = World::generated(&mut m, &p, long, Seeds::Run(2)).unwrap();
            for i in 0..3u8 {
                w.sign(&mut m, b"context", &[i], [6, 6, 12]).unwrap();
            }
        }
    }
}

#[test]
fn the_signers_guard_batches_and_no_round_is_added() {
    for (t, n, f) in [(2, 3, 1), (5, 5, 2), (5, 9, 4), (7, 10, 3)] {
        let plans = |p: &Profile| -> [Plan; 4] {
            let terms = Terms { n, f, holders: [7; 64], long: Long::Aes, slots: p.cores.slots };
            let (s, all) = (((1 << t) - 1) << (n - t), (1 << n) - 1);
            let names = vec![vec![Some(Name { batch: [1; 64], index: 0 }), None, None]];
            [
                attempts::Layout::new(p, &terms, (s, all, 0), &names).unwrap().1,
                nonces::plan(p, &terms, s, all, 4).unwrap(),
                kits::plan(p, &terms, s, all, 4).unwrap(),
                keygen::Layout::new(p, &terms).unwrap().1,
            ]
        };
        let (plain, sealed) = (plans(&row((t, n, f), 2, false)), plans(&row((t, n, f), 2, true)));
        let (s, all) = (((1 << t) - 1) << (n - t), (1 << n) - 1);
        assert_eq!(sealed.each_ref().map(Plan::guards), [s, s, s, all]);
        assert_eq!(plain.each_ref().map(Plan::guards), [0; 4]);
        assert_eq!(plain.each_ref().map(Plan::rounds), sealed.each_ref().map(Plan::rounds));
    }
}

#[test]
fn the_two_forms_do_not_mix() {
    let seeds = Seeds::Fixed("mix");
    let [plain, sealed] = [false, true].map(|x| row((2, 3, 1), 2, x));
    assert_eq!((plain.encode()[4], sealed.encode()[4]), (1, 129));
    for (p, other) in [(plain, sealed), (sealed, plain)] {
        let run = |p| keys::set_up_on_kem(&mut Meter::new(3), p, Long::Aes, seeds).unwrap();
        let ((own, record), foreign) = (run(&p), run(&other).0);
        let start = |k| keys::start(&p, (&mut keys::again(k), &record), &[1; 64], &[2; 32]).err();
        assert_eq!([start(&own[0]), start(&foreign[0])], [None, Some(Abort::Order)]);
        let calls = [
            Keygen::new(&p, record.with(&own[0]), &[1; 64], &[2; 32]).is_ok(),
            Keygen::sealed(&p, (&mut keys::again(&own[0]), &record.kems), &[1; 64]).is_ok(),
        ];
        assert_eq!(calls, [!p.sealed, p.sealed]);
        let mut share = keys::generate(&mut Meter::new(3), &p, (&own, &record), seeds).unwrap().remove(0);
        assert_eq!(Group::decode(&share.group().encode()).unwrap().profile, p);
        share.forge(&foreign[0]);
        assert_eq!(Party::new(share, keys::again(&foreign[0])).err(), Some(Abort::Order));
    }
}

/// The twins are the same calls in the plain form, and the sealed start on the keys of a run among the same holders.
#[test]
fn the_sealed_form_takes_no_dealer() {
    let (seeds, record) = (Seeds::Fixed("holders"), keys::Record::dealt(3));
    let [plain, sealed] = [false, true].map(|x| row((2, 3, 1), 2, x));
    let dealt = || keys::set_up(&plain, Long::Aes, seeds).remove(0);
    let attached = || attach(dealt(), &[1; 32], &mut Process::new(&keys::BUILD)).unwrap();
    let run = |p| keys::set_up_on_kem(&mut Meter::new(3), p, Long::Aes, seeds).unwrap().0.remove(0);
    let start = |mut k: Keys| Keygen::sealed(&sealed, (&mut k, &record.kems), &[1; 64]).err();
    assert_eq!([start(run(&sealed)), start(attached())], [None, Some(Abort::Order)]);
    let deal = |p, k: &Keys, i| dealer::deal(p, &k.terms, &record.kems, (&k.name, &[9; 64]), &[i; 64]);
    assert_eq!(deal(&sealed, &dealt(), 0).err(), Some(Abort::Order));
    // A dealer that lies names the sealed form in its string.
    let take = |p: &Profile, k: &Keys, setup| {
        let mut string = (1..).find_map(|i| deal(&plain, k, i).ok()).unwrap().remove(0).to_vec();
        string.truncate(string.len() - 64);
        string[4] = p.encode()[4];
        hash::end("serac/string", &mut string);
        dealer::take(&dealer::Known { setup, ..record.known(p) }, &[], k, &string, &[3; 32]).err()
    };
    assert_eq!([take(&plain, &dealt(), record.dealer.clone()), take(&plain, &run(&plain), None)], [None; 2]);
    let refused = [
        take(&sealed, &attached(), record.dealer.clone()),
        take(&sealed, &run(&sealed), None),
        take(&plain, &attached(), record.dealer.clone()),
    ];
    assert_eq!(refused, [Some(Abort::Order); 3]);
}

#[test]
fn key_generation_ends_on_its_own_keys() {
    let (p, seeds) = (row((2, 3, 1), 2, true), Seeds::Fixed("end"));
    let ((own, record), (other, strangers)) =
        (keys::set_up_for(&p, Long::Aes, seeds), keys::set_up_for(&p, Long::Aes, Seeds::Fixed("other")));
    // New processes on the same stores and bytes.
    let last = || {
        let mut host = keygen::Host::new(&p, &own[0].terms, &own[0].name).unwrap();
        let mut loaded: Vec<_> = own.iter().map(keys::again).collect();
        let start = |k| keys::start(&p, (k, &record), &[5; 64], &[0; 32]).unwrap();
        let (mut states, mut sent): (Vec<_>, Vec<_>) = loaded.iter_mut().map(start).unzip();
        loop {
            let replies = host.round(&sent).unwrap();
            if states[0].waits_for_verdict() {
                return (states, loaded, replies);
            }
            let step = |(j, s): (usize, Keygen)| s.step(&loaded[j], &replies[j]).unwrap();
            (states, sent) = states.into_iter().enumerate().map(step).unzip();
        }
    };
    let (mut states, loaded, replies) = last();
    let share = states.pop().unwrap().finish_sealed(&loaded[2], &[], &replies[2]).unwrap();
    assert_eq!(states.pop().unwrap().finish_sealed(&other[1], &[], &replies[1]).err(), Some(Abort::Order));
    assert_eq!(states.pop().unwrap().finish(&replies[0]).err(), Some(Abort::Order));
    let (mut copies, loaded, _) = last();
    let again = copies.pop().unwrap().finish_sealed(&loaded[2], &[], &replies[2]).unwrap();
    let held = copies.pop().unwrap().finish_sealed(&loaded[1], &[share.group().kid], &replies[1]);
    assert_eq!(held.err(), Some(Abort::Used));
    let among = |kems| Keygen::sealed(&p, (&mut keys::again(&own[0]), kems), &[5; 64]).err();
    assert_eq!([among(&record.kems), among(&strangers.kems)], [None, Some(Abort::Order)]);
    assert!(share.fits(&own[2]) && share.encode() == again.encode());
}

#[test]
fn a_process_draws_each_salt_of_key_generation_once() {
    let p = row((2, 3, 1), 2, true);
    let (set_up, record) = keys::set_up_for(&p, Long::Aes, Seeds::Fixed("once"));
    let (mut keys, mut twin) = (keys::again(&set_up[0]), keys::again(&set_up[0]));
    let draw = |k: &mut Keys| Keygen::sealed(&p, (k, &record.kems), &[1; 64]).unwrap().1;
    let first = draw(&mut keys);
    assert!(first == draw(&mut twin) && first != draw(&mut keys));
}

#[test]
fn values_of_one_process_draw_new_salts() {
    let (w, record) =
        (generated((2, 3, 1), 2, true, "process"), keys::Record::run(3, Seeds::Fixed("process")));
    let (p, stored) = (w.parties[0].group().profile, w.parties[0].secrets().1.encode());
    let draw = |process: &mut Process| {
        let mut keys = load(&stored, process).unwrap();
        let first = Keygen::sealed(&p, (&mut keys, &record.kems), &[1; 64]).unwrap().1;
        let mut party = Party::new(store(&w, 0).0, load(&stored, process).unwrap()).unwrap();
        [first, party.salt(&[1; 64], &[]).unwrap()]
    };
    let mut process = Process::new(&keys::BUILD);
    let (first, second) = (draw(&mut process), draw(&mut process));
    assert!(first[0] != second[0] && first[1] != second[1]);
    assert_eq!(first, draw(&mut Process::new(&keys::BUILD)));
}

#[test]
fn all_holders_refuse_signers_that_their_callers_have_not_admitted() {
    for (sealed, without, joins) in [(true, 0, false), (true, rule::NAMED, true), (false, 0, true)] {
        for task in [|| Task::Nonces(1, None), || Task::Kits(1)] {
            let mut w = generated((3, 4, 1), 2, sealed, "named");
            w.parties.iter_mut().for_each(|p| p.leave_out(without));
            let ends = join(&mut w, &[0, 1, 2], task());
            assert!(ends.iter().all(|e| if joins { e.is_ok() } else { *e == Err(Abort::Order) }));
        }
    }
    let mut w = generated((3, 4, 1), 2, true, "named");
    w.parties.iter_mut().for_each(|p| p.admit_signers(&[7, 14]));
    w.parties[3].admit_signers(&[]);
    let ends = join(&mut w, &[0, 1, 2], Task::Kits(1));
    assert_eq!(ends.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, true, true, false]);
}

#[test]
fn each_tag_shuts_its_message() {
    let mut w = generated((5, 5, 2), 2, true, "each");
    w.batch(&mut Meter::new(5), Want::Kits, 8).unwrap();
    w.fill(&mut Meter::new(5), Want::Attempts, [6, 6, 8]).unwrap();
    let limits = Limits::new(&w.parties[0].group().profile);
    for step in 0..3 {
        let entries = until(&mut w, b"m", step).unwrap();
        let (d, sent) = (w.coordinator.current().unwrap().2, answers(&mut w, b"m", &entries).unwrap());
        let open = |x: &[Vec<u8>]| serac::sealed::open(&limits, (31, &d), step, x);
        for (l, k) in (0..5).flat_map(|l| (0..4).map(move |k| (l, k))) {
            let (mut bent, at) = (sent.clone(), sent[l].len() - 32 * (4 - k));
            bent[l][at] ^= 1;
            let moved: Vec<_> = (0..5).filter(|&j| open(&bent)[j] != open(&sent)[j]).collect();
            let (j, kid, mut layer) = (k + (k >= l) as usize, w.parties[0].group().kid, [0; 32]);
            assert_eq!(moved, [j]);
            w.parties[l].secrets().1.pair(j, "serac/layer", &[&kid], &mut layer);
            let tag = hash::short(&layer, "serac/seal-tag", &[&kid, &d, &[step as u8, l as u8, j as u8]]);
            assert_eq!(sent[l][at..at + 32], tag);
        }
        w.parties.iter_mut().for_each(Party::withdraw);
    }
}

#[test]
fn only_the_salt_takes_bytes() {
    for sealed in [false, true] {
        let mut w = generated((3, 3, 1), 2, sealed, "draw");
        let first = w.parties[0].salt(&[1; 64], &[]).unwrap();
        assert_eq!(w.parties[0].salt(&[1; 64], &[]).err(), (!sealed).then_some(Abort::Used));
        w.parties[0].salt(&[2; 64], &[]).unwrap();
        assert_eq!(w.parties[0].salt(&[1; 64], &[]).unwrap() == first, !sealed);
        assert_eq!(copy(&w, 0).salt(&[1; 64], &[]).unwrap(), first);
        let (share, keys) = store(&w, 0);
        let mut torn = share.encode().to_vec();
        let salt = |b: &[u8]| {
            let mut share = serac::key::Share::decode(b).unwrap();
            share.forge(&keys);
            Party::new(share, keys::again(&keys)).unwrap().salt(&[1; 64], &[]).unwrap()
        };
        let whole = salt(&torn);
        torn[5000] ^= 1;
        assert_eq!(salt(&torn) == whole, !sealed);
    }
}

#[test]
fn a_false_tag_gives_no_signature_and_the_last_seal_reads_the_kit() {
    let world = || {
        let mut w = generated((3, 3, 1), 2, true, "tag");
        w.batch(&mut Meter::new(3), Want::Kits, SIZES[2]).unwrap();
        w.fill(&mut Meter::new(3), Want::Attempts, SIZES).unwrap();
        w
    };
    // The attempt that signs, where one bit of a tag is changed at one step of one attempt.
    let signs = |bent: Option<((Digest, usize), usize)>| {
        let mut w = world();
        let (mut turn, mut last) = (w.coordinator.begin(b"", b"m"), None);
        while let Ok(Turn::Send(entries)) = &turn {
            last = w.coordinator.current().map(|x| (x.0, x.1));
            let mut sent = answers(&mut w, b"m", entries).ok()?;
            *sent[1].last_mut().unwrap() ^= (last == bent) as u8;
            turn = w.coordinator.round(&sent);
        }
        last.filter(|_| matches!(turn, Ok(Turn::Signed(_)))).map(|x| x.0)
    };
    let id = signs(None).unwrap();
    assert!((0..3).all(|step| signs(Some((id, step))) != Some(id)));
    let [one, two] = [false, true].map(|other| {
        let mut w = world();
        let (mut entries, kit) = (until(&mut w, b"m", 2).unwrap().remove(0), w.coordinator.free(0).1[0]);
        let at = entries.len() - 2;
        if other {
            entries[at..].copy_from_slice(&(kit.index as u16).to_le_bytes());
        }
        let a = approval(&w, b"m");
        w.parties[0].sign(&a, &entries).unwrap()
    });
    assert!(one.len() == two.len() && one[one.len() - 64..][..32] != two[two.len() - 64..][..32]);
}

fn entry(kind: u8, id: (Digest, usize), rest: &[u8]) -> Vec<u8> {
    [&[kind], &id.0[..8], &[id.1 as u8], rest].concat()
}

/// Among 2f + 1 signers, f cheaters and f copies go through three stages on top number i. It gives c and the sums of
/// the blocks that they open.
fn stages(form: Form, (f, good): (usize, usize), i: u64) -> (Group, Poly, Vec<(usize, u32)>) {
    let t = 2 * f + 1;
    let (mut w, all) = (generated((t, t, f), 3, form != Plain, "c"), (1 << t) - 1);
    w.batch(&mut Meter::new(t), Want::Kits, 4).unwrap();
    w.fill(&mut Meter::new(t), Want::Attempts, [1, 1, 4]).unwrap();
    let (g, a, id) =
        (w.parties[0].group().clone(), approval(&w, b"m"), w.coordinator.ready().pop().unwrap().0);
    let (p, kit) = (g.profile, w.coordinator.free(0).1[0]);
    let (limits, bare, parts, n) =
        (Limits::new(&p), Limits::without(&p, rule::SEALS), p.parts(all), p.cores.block());
    // The first f cheat, and read their own messages.
    let who: Vec<_> = (1..t).map(|k| (good + k) % t).collect();
    let untagged = |k: usize| k < f || form == Untagged;
    (0..2 * f).filter(|&k| untagged(k)).for_each(|k| w.parties[who[k]].leave_out(rule::SEALS));
    let (difference, mu) =
        (w.parties[1].attempt(id).unwrap().0.difference.clone(), mldsa::hash::mu(g.tr(), b"", b"m").unwrap());
    let (mut view, len) = (View::new(&limits, &difference, &mu, all), limits.reply_bytes(&parts, 0));
    let mut tops = (0..).map(|k| fixed::<800>("top", 1000 * i + k)[..len].to_vec());
    let mut reply = tops.find(|top| view.take(&limits, 0, top) == Ok(true)).unwrap();
    let message = hash::digest("serac/message", &[&[0, 0], b"m"]);
    let mut d = hash::digest("serac/view", &[&id.0, &[id.1 as u8], &message]);
    who.iter().for_each(|&j| drop(w.parties[j].sign(&a, &entry(START, id, &[])).unwrap()));
    let (mut out, cell) = (Vec::new(), ((Q as i64 - 1) >> (p.cores.middle + 4)) * 16);
    for stage in 0..3 {
        let index = (kit.index as u16).to_le_bytes();
        let tail = if stage == 2 { [&kit.batch[..8], &index].concat() } else { Vec::new() };
        d = hash::digest("serac/reply", &[&d, &reply]);
        if stage == 2 {
            d = hash::digest("serac/kit", &[&d, &kit.batch, &index]);
        }
        let e = [entry(REPLY, id, &reply), entry(NEXT, id, &tail)].concat();
        let mut sent = vec![vec![0; limits.sent_bytes(&parts, stage + 1, good)]; t];
        who.iter().for_each(|&j| sent[j] = w.parties[j].sign(&a, &e).unwrap());
        let open = |l: &Limits| serac::sealed::open(l, (all, &d), stage + 1, &sent);
        let (opened, mut sums) = ([open(&limits), open(&bare)], vec![0u32; n]);
        for (k, &j) in who.iter().enumerate() {
            let own: Vec<_> =
                parts.iter().filter(|x| x.2 >> j & 1 == 1).flat_map(|x| x.0..x.0 + x.1).collect();
            let mut bytes = opened[untagged(k) as usize][j][..wire::bytes(own.len(), 23)].to_vec();
            *bytes.last_mut().unwrap() &= u8::MAX >> (7 - (23 * own.len() - 1) % 8);
            let values = wire::take_values(&bytes, own.len(), 23).unwrap();
            own.iter().zip(values).for_each(|(&l, x)| sums[l] = ring::add(sums[l], x % Q));
        }
        for part in parts.iter().filter(|x| x.2 >> good & 1 == 0) {
            out.extend((part.0..part.0 + part.1).map(|l| (stage * n + l, sums[l])));
        }
        let middle = |l: usize| ring::reduce_signed(Q as i64 / 2 - cell * difference[stage * n + l] as i64);
        reply = Vec::new();
        wire::put_values(&mut reply, &(0..n).map(middle).collect::<Vec<_>>(), 23);
    }
    (g, view.c, out)
}

/// Blocks open under five challenges, beside one good signer. It gives the count of polynomials of s_2 that show, and
/// whether they give the key.
fn blocks_show(form: Form, roles: (usize, usize)) -> (usize, bool) {
    let all: Vec<_> = (0..5).map(|i| stages(form, roles, i)).collect();
    let (g, mut rest) = (&all[0].0, Vec::new());
    for i in 0..6 {
        let (mut m, mut b) = (Vec::new(), Vec::new());
        for (_, c, out) in &all[1..] {
            let d: Poly = core::array::from_fn(|x| ring::mul(Q - 16, ring::sub(c[x], all[0].1[x])));
            for (&(l, v), &(_, first)) in out.iter().zip(&all[0].2).filter(|x| x.0.0 / 256 == i) {
                let r = l % 256;
                m.push(
                    (0..256).map(|x| if x <= r { d[r - x] } else { ring::sub(0, d[256 + r - x]) }).collect(),
                );
                b.push(ring::sub(v, first));
            }
        }
        let found = if m.is_empty() { None } else { solve(m, b) };
        let Some(s2) = found.filter(|x| x.iter().all(|&v| ring::centre(v).abs() <= 4)) else { continue };
        let mut x = g.t()[i];
        ring::sub_assign(&mut x, &s2.try_into().unwrap());
        ring::ntt(&mut x);
        rest.push(x);
    }
    if rest.len() < 6 {
        return (rest.len(), false);
    }
    let mut s1 = vec![[0u32; 256]; 5];
    for x in 0..256 {
        let rows = (0..5).map(|i| (0..5).map(|l| g.matrix().rows[i][l][x]).collect()).collect();
        let column = solve(rows, (0..5).map(|i| rest[i][x]).collect()).unwrap();
        (0..5).for_each(|l| s1[l][x] = column[l]);
    }
    ring::vector_intt(&mut s1, 5);
    (6, forges(g, &s1))
}

#[test]
fn blocks_do_not_open_twice() {
    for (good, shown) in [(6, true), (3, false), (3, false)].into_iter().enumerate() {
        assert_eq!([Plain, Untagged, Sealed].map(|x| blocks_show(x, (1, good))), [shown, shown, (0, false)]);
    }
}

/// Signer 3 opens neither the first block of a stage nor the last.
#[test]
fn blocks_do_not_open_twice_at_f_2() {
    assert_eq!([Plain, Untagged, Sealed].map(|x| blocks_show(x, (2, 3))), [(6, true), (6, true), (0, false)]);
}

fn request(w: &World, task: Task, salts: Vec<Digest>) -> Request {
    let (kid, body) = (w.parties[0].group().kid, Order { signers: set(&w.signers), task }.encode());
    Request { kid, setup: w.setup, preparers: set(&w.all), outsiders: 0, body, salts }
}

fn relay(plan: &Plan, request: &Request, form: Form) -> Relay {
    let mut out = Relay::new(plan.clone(), &request.name(&[]));
    if form == Untagged {
        out.without_tags();
    }
    out
}

fn even_root(y: u64, n: usize) -> u64 {
    (1..n).fold(0u64, |x, b| x | ((x.wrapping_mul(x).wrapping_add(x) ^ y) & 1 << b))
}

fn inverse(a: u64) -> u64 {
    (0..6).fold(a, |x, _| x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x))))
}

/// The cheating helper and a copy of one signer open e on false squares, beside a good signer. It counts the kits, among
/// 64, whose mask shows modulo P / 4, where the copy's seal is tried with the tags at hand or with none.
fn masks_shown(form: Form, tags: bool) -> usize {
    let (w, count, rules) =
        (generated((2, 3, 1), 2, form != Plain, "m"), 64, TAGS * (form == Untagged) as u64);
    let (p, s) = (w.parties[0].group().profile, set(&w.signers));
    let (layout, plan) = kits::Layout::new(&p, &w.terms, s, 7, count).unwrap();
    let bytes = |j: usize| fixed("salt", j as u64);
    let salts = (0..3).map(|j| salt(&store(&w, j), &bytes(j)).bytes()).collect();
    let request = request(&w, Task::Kits(count), salts);
    let start = |j: usize, rules: u64| {
        let at = store(&w, j);
        let (b, out) =
            kits::Batch::start_without(&at.0, &at.1, salt(&at, &bytes(j)), &request, (s, count), rules)
                .unwrap();
        ((at, b), out)
    };
    let (mut host, (mut runs, mut now)): (_, (Vec<_>, Vec<_>)) =
        (relay(&plan, &request, form), (0..3).map(|j| start(j, rules)).unzip());
    let (mut sent, mut replies) = (Vec::new(), Vec::new());
    while !host.ended() {
        replies.push(host.round(&now).unwrap());
        sent.push(now.clone());
        let step = |(j, (at, b)): (usize, &mut ((_, _), kits::Batch))| {
            b.step(&at.0, &at.1, &replies.last().unwrap()[j])
        };
        now = if host.ended() {
            now
        } else {
            runs.iter_mut().enumerate().map(step).map(Result::unwrap).collect()
        };
    }
    let end = |(j, (at, b)): (usize, ((_, _), kits::Batch))| {
        b.finish(&at.0, &replies.last().unwrap()[j]).unwrap().1
    };
    let made: Vec<_> = runs.into_iter().enumerate().map(end).collect();
    let (l, low) = (&layout.slots[0], |i: usize| (1u64 << (41 - i)) - 1);
    let roots: Vec<Vec<u64>> = (0..41)
        .map(|i| host.public_wide(l.lifted[i].1).iter().map(|&y| even_root(y, 41 - i)).collect())
        .collect();
    let (mut view, mut again) = ([0; 64], Vec::new());
    for j in 0..2 {
        // The cheater reads its own message.
        let own = if j == 0 { TAGS } else { rules };
        let (((share, keys), mut b), mut reply) = (start(j, own).0, replies[1][j].clone());
        b.step(&share, &keys, &replies[0][j]).unwrap();
        for i in 0..41 {
            let (mut bytes, squares) =
                (Vec::new(), roots[i].iter().map(|&x| (x + 2).wrapping_mul(x + 3) & low(i)));
            wire::put_wide(&mut bytes, &squares.collect::<Vec<_>>(), 41 - i);
            reply[plan.reply_at(plan.place_of_public(l.lifted[i].1), j)].copy_from_slice(&bytes);
        }
        again.push(b.step_with(&share, &keys, &reply, &mut |_, run| view = run.digest()).unwrap());
    }
    let (place, mut second) = (plan.place_of_public(l.covered.1), vec![0u64; count]);
    for j in 0..2 {
        let plain = unseal(&plan, 2, &view, j, &[&again[0], &again[1], &sent[2][2]], tags && j == 1);
        wire::add_wide(&mut second, &plain[plan.sent_at(place, j)], 41, true);
    }
    let (first, quarter) = (host.public_wide(l.covered.1), P as i128 / 4);
    let near = |&y: &usize| {
        // The two replies differ by the sum of 2^i times the lift of beta_i at the false root, less beta_i.
        let lift = |i: usize, beta: u64| {
            let x = roots[i][y];
            let other = even_root((x + 2).wrapping_mul(x + 3) & low(i), 41 - i);
            let rho = if beta == 0 { x } else { x.wrapping_add(1).wrapping_neg() };
            let factor = inverse(other.wrapping_mul(2).wrapping_add(1).wrapping_neg());
            rho.wrapping_sub(other).wrapping_mul(factor).wrapping_sub(beta) << i
        };
        let mut rest = (0..41).fold(first[y].wrapping_sub(second[y]), |s, i| s.wrapping_sub(lift(i, 0)));
        let mut number = first[y];
        for i in 0..39 {
            if rest >> (i + 2) & 1 == 1 {
                rest = rest.wrapping_sub(lift(i, 1).wrapping_sub(lift(i, 0)));
                number = number.wrapping_add(1 << i);
            }
        }
        let guess = (((number & ((1 << 39) - 1)) as u128 * P as u128) >> 41) as i128;
        let part = |j: usize| prime::mul(made[j][y].mask, prime::lagrange(s, j));
        let gap = (prime::add(part(1), part(2)) as i128 - guess).rem_euclid(quarter);
        gap.min(quarter - gap) < 22528
    };
    (0..count).filter(near).count()
}

#[test]
fn the_masks_of_a_pool_stay_hidden() {
    assert_eq!([Plain, Untagged, Sealed].map(|x| masks_shown(x, false)), [64, 64, 0]);
    assert_eq!(masks_shown(Sealed, true), 0);
}

/// On slots, in five batches of one nonce: party 0 cheats, party 1 is copied, and the good parties 2 and 3 see two
/// views. Each half completes the star, where seals are tried with the tags at hand or with none.
fn split_views_give_the_key(form: Form, tags: bool) -> bool {
    let (w, rules) = (generated((3, 4, 1), 2, form != Plain, "sp"), TAGS * (form == Untagged) as u64);
    let (p, s, e) = (w.parties[0].group().profile, set(&w.signers), w.terms.small());
    let limits = Limits::new(&p);
    let (layout, plan) = nonces::Layout::new(&limits, &w.terms, s, 15, 1).unwrap();
    let (place, last, mut found) = (plan.place_of_public(layout.slots[0].kept[0]), plan.rounds(), Vec::new());
    for y in 0..5 {
        let bytes = |j: usize| fixed("salt", (100 * y + j) as u64);
        let salts = (0..4).map(|j| salt(&store(&w, j), &bytes(j)).bytes()).collect();
        let request = request(&w, Task::Nonces(1, None), salts);
        // Processes 4 and 5 copy 0 and 1, and 6 and 7 show the cheater its own messages on both views.
        let party = |j: usize| if j < 6 { j % 4 } else { 0 };
        let start = |j: usize| {
            let (at, rules) = (store(&w, party(j)), if j < 6 { rules } else { TAGS });
            let salt = salt(&at, &bytes(party(j)));
            let (b, out) =
                nonces::Batch::start_without(&at.0, &at.1, salt, &request, &limits, (s, 1), rules).unwrap();
            ((at, b), out)
        };
        let (mut host, (mut runs, mut now)): (_, (Vec<_>, Vec<_>)) =
            (relay(&plan, &request, form), (0..8).map(start).unzip());
        let (mut views, mut opened) = ([[0; 64]; 8], 0);
        for r in 0..last {
            let replies = host.round(&now[..4]).unwrap();
            for (j, (at, b)) in runs.iter_mut().enumerate() {
                let mut reply = replies[party(j)].clone();
                if r + 1 == last && j > 2 && j != 6 {
                    reply[plan.reply_at(place, party(j)).start + 32 * y] ^= 1;
                }
                now[j] = b.step_with(&at.0, &at.1, &reply, &mut |_, run| views[j] = run.digest()).unwrap();
            }
            // On one view the tags of all guards open a seal.
            if form == Sealed && r + 1 < last && plan.sealers(r + 1).0 & 1 == 1 {
                let with = |own: usize, tags| {
                    unseal(&plan, r + 1, &views[0], 0, &[&now[own], &now[1], &now[2], &now[3]], tags)
                };
                assert!(with(0, true) == with(6, false) && with(0, false) != with(6, false));
                opened += 1;
            }
        }
        assert!(form != Sealed || opened > 0);
        let read = |panel: [usize; 3], at_hand: [&Vec<u8>; 4], view: &Digest| {
            let (mut out, a) = (vec![0u64; 256], gr::lift(w.terms.slot(1)));
            for j in panel {
                let factor = gr::inverse(e, &gr::sub(&gr::lift(j as u8 + 1), &a));
                let weight = gr::mul(e, &gr::sub(&[0; 8], &a), &factor);
                let weight = gr::mul(e, &gr::lagrange(e, set(&panel), j, 0), &weight);
                let plain = unseal(&plan, last, view, j, &at_hand, tags && j > 0);
                gr::add_scaled(e, &mut out, &wire::take_wide(&plain, 256, 17).unwrap(), &weight, 17);
            }
            out
        };
        let one = read([0, 1, 2], [&now[6], &now[1], &now[2], &now[3]], &views[0]);
        let two = read([0, 1, 3], [&now[7], &now[5], &now[2], &now[3]], &views[3]);
        let gap = |(a, b): (&u64, &u64)| {
            (a.wrapping_sub(*b).wrapping_add(1 << 16) & ((1 << 17) - 1)) as i64 - (1 << 16)
        };
        found.push(one.iter().zip(&two).map(gap).collect::<Vec<_>>());
    }
    (0..32).any(|signs: i64| {
        let at = |y: usize, i: usize| if i == 0 { found[y][0] } else { -found[y][256 - i] };
        let poly =
            |y: usize| core::array::from_fn(|i| ring::reduce_signed(at(y, i) * (1 - 2 * (signs >> y & 1))));
        forges(w.parties[0].group(), &(0..5).map(poly).collect::<Vec<Poly>>())
    })
}

#[test]
fn a_star_on_slots_opens_on_one_view() {
    assert_eq!([Plain, Untagged, Sealed].map(|x| split_views_give_the_key(x, false)), [true, true, false]);
    assert!(!split_views_give_the_key(Sealed, true));
}

/// A copy takes all recorded calls again, with other bytes at the Join of attempts. It says whether its release is the
/// recorded one.
fn new_bytes_repeat_the_release(cell: Cell, sealed: bool) -> bool {
    let (mut w, mut m) = (generated(cell, 2, sealed, "n"), Meter::new(cell.1));
    let mut twin = copy(&w, 2);
    for (number, want) in [Want::Kits, Want::Nonces, Want::Attempts].into_iter().enumerate() {
        let salts = w.salts(&mut m, want).unwrap();
        assert_eq!(twin.salt(&w.seeds.get("salt", 2, number as u64), &[]).unwrap(), salts[2]);
        let request = w.coordinator.request(want, 16, &salts).unwrap();
        let mut now: Vec<_> = w.parties.iter_mut().map(|p| p.join(&[1; 48], &request).unwrap()).collect();
        twin.join(&[2; 48], &request).unwrap();
        loop {
            let (replies, last) = w.coordinator.batch(&now).unwrap();
            let take = |p: &mut Party, r: &[u8]| if last { p.verdict(r) } else { p.step(r) }.unwrap();
            now = w.parties.iter_mut().zip(&replies).map(|(p, r)| take(p, r)).collect();
            take(&mut twin, &replies[2]);
            if last {
                break w.coordinator.passed(&now).unwrap();
            }
        }
    }
    let (a, mut turn) = (approval(&w, b"m"), w.coordinator.begin(b"", b"m").unwrap());
    loop {
        let Turn::Send(entries) = turn else { panic!("no release") };
        let (step, sent) = (w.coordinator.current().unwrap().1, answers(&mut w, b"m", &entries).unwrap());
        let again = twin.sign(&a, &entries[2]).unwrap();
        if step == 3 {
            return again == sent[2];
        }
        turn = w.coordinator.round(&sent).unwrap();
    }
}

#[test]
fn a_copy_has_the_same_noise() {
    for cell in [(3, 3, 1), (5, 5, 2)] {
        assert_eq!([false, true].map(|x| new_bytes_repeat_the_release(cell, x)), [false, true]);
    }
}
