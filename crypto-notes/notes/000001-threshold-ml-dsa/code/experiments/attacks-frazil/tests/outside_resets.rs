//! Frazil for outside signers under clones with an open salt, kept snapshots, restored disks and known bytes. All
//! helpers and signers are those of the crate. A clone is a new process on the stores that takes all earlier calls again.
//! The adversary is the coordinator, with its record and the stores of the cheaters.
mod outside_rig;

use attacks_frazil::{each, outcome, quotient};
use mldsa::{Q, ring};
use moulin_core::{gauss, hash::seeded};
use outside_rig::{Batch, Cell, Lead, List, SEEDS, gain, key};
use outside_tables::forms::Both;
use outside_tables::view::Name;
use outside_tables::{Abort, Approval, Signer, streams};
use seed_engine::{gr, hash};

/// A batch that all signers took, and the entries that followed it.
type Past = (Batch, Vec<(Option<Vec<u8>>, Vec<u8>)>);

fn counts(l: &Lead, attempts: usize) -> [usize; 3] {
    [attempts, attempts.next_multiple_of(l.key.p.slots()), attempts]
}

/// All steps of a list of one position up to Answer.
fn answered(l: &mut Lead, b: &Batch, items: [usize; 3]) -> Result<(List, Both), Abort> {
    let list = l.list(b, items, b"approved")?;
    let d = l.mask(b, &list)?;
    let e = l.open(b, &list, d)?;
    let tokens = l.answer(b, &list, &e)?;
    Ok((list, tokens))
}

/// One attempt in two lists. The second one goes to the other processes, where there are any.
fn twice(l: &mut Lead, b: &Batch, other: Vec<Option<Signer>>) -> String {
    let respond = |l: &mut Lead, items| {
        let list = answered(l, b, items)?.0;
        Ok::<_, Abort>((l.respond(b, &list)?, l.challenge(b, &list)))
    };
    let first = respond(l, [0, 0, 0]);
    for (x, y) in l.signers.iter_mut().zip(other) {
        y.into_iter().for_each(|y| *x = y);
    }
    match first.and_then(|x| Ok((x, respond(l, [0, 1, 1])?))) {
        Err(why) => format!("no key ({why:?})"),
        Ok(((z, c), (w, d))) => gain(quotient(&z, &w, &c, &d).is_some_and(|s| l.key.signs(&s))).into(),
    }
}

/// A new process of signer i, with a salt from the bytes with this number.
fn salted(l: &Lead, i: usize, number: u64) -> Signer {
    let mut x = l.key.signer(l.key.p.m + i);
    _ = x.salt(&SEEDS.get("salt", l.key.p.m + i, number));
    x
}

fn take(x: &mut Signer, b: &Batch, i: usize) -> [Result<(), Abort>; 2] {
    [x.join(&b.request), x.take(&b.takes[i])]
}

/// Signer 2 is cloned while its salt is open, and then acts on the clone. The cheaters start again on their old bytes.
fn open_salt(cell: Cell, cheaters: usize, then: impl Fn(&mut Signer)) -> String {
    let mut l = Lead::new(cell);
    let b = l.batch(counts(&l, 2), |_, _| {});
    let other = |i: usize| {
        let mut x = salted(&l, i, b.number);
        if i == 2 {
            then(&mut x);
        }
        _ = take(&mut x, &b, i);
        (i < cheaters || i == 2).then_some(x)
    };
    let other = (0..3).map(other).collect();
    twice(&mut l, &b, other)
}

#[test]
fn a_clone_with_an_open_salt_gives_the_key() {
    let play = |&cell: &Cell| {
        format!(
            "{}, two cheat, no release. A clone with an open salt: {}, and after discard {}. Controls: after abandon {}; \
             beside one cheater and a good signer {}",
            key(cell).title(),
            open_salt(cell, 2, |_| {}),
            open_salt(cell, 2, Signer::discard),
            open_salt(cell, 2, Signer::abandon),
            open_salt(cell, 1, |_| {})
        )
    };
    outcome("outside-open-salt", &each(&[(3, 1, 3, 3), (4, 1, 3, 3), (7, 2, 3, 3)], play));
}

/// An honest list on a new batch.
fn serve(l: &mut Lead) -> Past {
    let (b, from) = (l.batch(counts(l, 1), |_, _| {}), l.log.len());
    let list = answered(l, &b, [0; 3]).unwrap().0;
    l.respond(&b, &list).unwrap();
    l.close(&list);
    (b, l.log[from..].to_vec())
}

/// A process of signer i after these calls. Respond changes no state, so the log does not hold it.
fn replay(l: &mut Lead, i: usize, past: &[Past]) -> Signer {
    let live = core::mem::replace(&mut l.signers[i], l.key.signer(l.key.p.m + i));
    for (b, entries) in past {
        l.again(b, i, b.number).unwrap();
        for (message, entry) in entries {
            let approval = message.as_ref().and_then(|m| Approval::new(&l.key.record, 7, b"", m));
            l.signers[i].sign(approval, entry).unwrap();
        }
    }
    core::mem::replace(&mut l.signers[i], live)
}

/// What the snapshots hold, and who answers beside them.
#[derive(Clone, Copy, PartialEq)]
enum Kept {
    /// A batch that the coordinator holds back. The first processes go on.
    Batch,
    /// The same, but each first process drops salt, batch and items at once.
    Dropped,
    /// The same, and each snapshot runs twice.
    Twice,
    /// No item but an open salt, for a batch that is made after all else. Each snapshot runs twice.
    Salt,
}

/// No signer cheats. A snapshot of each one is taken at a time of its own, between honest lists on new batches. The
/// snapshot of the good signer gives no second process.
fn snapshots(cell: Cell, kept: Kept, good: Option<usize>) -> String {
    let mut l = Lead::new(cell);
    let (mut past, mut at) = (Vec::new(), Vec::new());
    if kept != Kept::Salt {
        past.push((l.batch(counts(&l, 2), |_, _| {}), Vec::new()));
    }
    for i in 0..3 {
        past.push(serve(&mut l));
        at.push(past.len());
        if kept != Kept::Batch {
            l.signers[i].discard();
            l.signers[i].abandon();
        }
        past.push(serve(&mut l));
    }
    let run = |l: &mut Lead| -> Vec<_> {
        let one = |i: usize| {
            let mut x = replay(l, i, &past[..at[i]]);
            if kept == Kept::Salt {
                x.discard();
            }
            x
        };
        (0..3).map(one).collect()
    };
    let mut other = run(&mut l);
    if kept == Kept::Twice || kept == Kept::Salt {
        l.signers = run(&mut l);
    }
    // A salt follows from its bytes, so each run of a snapshot draws the open one again.
    let late = (kept == Kept::Salt).then(|| l.batch(counts(&l, 2), |_, _| {}));
    for (b, i) in late.iter().flat_map(|b| (0..3).map(move |i| (b, i))) {
        _ = other[i].salt(&SEEDS.get("salt", l.key.p.m + i, b.number));
        assert_eq!(take(&mut other[i], b, i), [Ok(()), Ok(())]);
    }
    let other = other.into_iter().enumerate().map(|(i, x)| (Some(i) != good).then_some(x)).collect();
    twice(&mut l, late.as_ref().unwrap_or(&past[0].0), other)
}

#[test]
fn snapshots_at_three_times_add_up() {
    let play = |&cell: &Cell| {
        format!(
            "{}, none cheats, no release, one snapshot of each signer at a time of its own. On a batch that is held back: \
             {}. If each first process drops all at once: {}, and if each snapshot then runs twice: {}. Snapshots with an \
             open salt alone, each run twice on a later batch: {}. Controls, beside a good signer: {}, {} and {}",
            key(cell).title(),
            snapshots(cell, Kept::Batch, None),
            snapshots(cell, Kept::Dropped, None),
            snapshots(cell, Kept::Twice, None),
            snapshots(cell, Kept::Salt, None),
            snapshots(cell, Kept::Batch, Some(1)),
            snapshots(cell, Kept::Twice, Some(1)),
            snapshots(cell, Kept::Salt, Some(1))
        )
    };
    outcome("outside-snapshots", &each(&[(3, 1, 3, 3), (4, 1, 3, 3)], play));
}

fn end<T>(x: Result<T, Abort>) -> String {
    x.map_or_else(|why| format!("refused ({why:?})"), |_| "taken".into())
}

#[test]
fn a_restored_disk_holds_nothing() {
    let play = |&cell: &Cell| {
        let mut l = Lead::new(cell);
        let b = serve(&mut l).0;
        let mut again = |number: u64| {
            let mut a = l.key.helper(1);
            a.salt(&SEEDS.get("salt", 1, number)).unwrap();
            l.signers = (0..3).map(|i| salted(&l, i, number)).collect();
            let ends: Vec<_> = (0..3).map(|i| take(&mut l.signers[i], &b, i)).collect();
            format!(
                "the recorded request is {} at a helper and {} at a signer, Take is {}, and a list on used items is {}",
                end(a.join(&b.request)),
                end(ends[0][0]),
                end(ends[0][1]),
                end(l.list(&b, [0; 3], b"other"))
            )
        };
        let (new, old) = (again(b.number + 1), again(b.number));
        format!("{}, new processes. On new bytes {new}. On the old bytes {old}", key(cell).title())
    };
    outcome("outside-disk", &each(&[(3, 1, 3, 3), (4, 1, 3, 3)], play));
}

/// The first release, which is y + c s_1.
fn release(l: &mut Lead) -> (Batch, List, Vec<u32>) {
    loop {
        let b = l.batch(counts(l, 1), |_, _| {});
        let (list, tokens) = answered(l, &b, [0; 3]).unwrap();
        let mut z = l.respond(&b, &list).unwrap();
        for (k, a) in l.key.p.keepers_of(0, 0).into_iter().enumerate() {
            let both = (&tokens.p[6 * k..6 * k + 6], &tokens.k[2 * k + 1]);
            streams::mix_q(&mut streams::cover(l.key.record.kid(), &list.attempt, a, both, 0), &mut z, true);
        }
        z.iter_mut().zip(&b.handed.attempts[0].y).for_each(|(z, y)| *z = ring::add(*z, *y));
        l.close(&list);
        if z.iter().all(|&x| ring::centre(x).abs() < 1 << 20) {
            return (b, list, z);
        }
    }
}

/// The noise of helper a in the wide part, before it is added to the centre.
fn drawn(l: &Lead, b: &Batch, a: usize, own: &[u8]) -> Vec<i64> {
    let (p, fresh): (_, [u8; 48]) = (&l.key.p, SEEDS.get("noise", a, b.number));
    let name = Name { rid: b.rid, kind: 0, index: 0 }.bytes();
    let seed = hash::digest("frazil-outside/noise", &[&fresh, own, &[a as u8], &b.made[a].digest, &name]);
    let streams = [0, 1, 2, 3].map(|i| seeded(&seed, b"", i));
    gauss::sample(streams, frazil::commit::noise(&p.inner, 0, p.makers[0] - p.h), 1280).to_vec()
}

/// Helper 0 cheats and fills the first list of makers with helper 1, whose 48 bytes are known. One release, and a string
/// that is tried as the own key of helper 1.
fn known(cell: Cell, bare: bool) -> &'static str {
    let mut l = Lead::new(cell);
    let (b, list, z) = release(&mut l);
    let own = |a: usize| l.key.shares[a].encode()[frazil::key::GROUP_BYTES + 65..][..32].to_vec();
    let fresh: [u8; 32] = SEEDS.get("own", 1, l.key.run);
    let alone = hash::digest("frazil-outside/own", &[&fresh, l.key.record.kid(), &[1]])[..32].to_vec();
    let noise = [drawn(&l, &b, 0, &own(0)), drawn(&l, &b, 1, &if bare { alone } else { own(1) })];
    let p = &l.key.p.inner;
    let (e, n) = (p.small(), p.ring(0));
    let term = gr::first(e, &b.made[0].x[0][0], &gr::lagrange(e, 3, 0, p.slot(0)));
    let y = |a: u64, e: i64| ((a & gr::mask(n)) as i64 * Q as i64 + e + (1 << (n - 1))) >> n;
    let place = |i: usize| {
        let mine = term[i].wrapping_mul(p.scale(0));
        let other = |x: i64| y((x as u64).wrapping_mul(p.scale(0)).wrapping_sub(mine), noise[1][i]);
        let rest = |x| ring::reduce_signed(z[i] as i64 - y(mine, noise[0][i]) - other(x));
        (-15..=15).map(rest).min_by_key(|&v| ring::centre(v).abs()).unwrap()
    };
    let product: Vec<u32> = (0..1280).map(place).collect();
    gain(quotient(&product, &[0; 1280], &l.challenge(&b, &list), &[0; 256]).is_some_and(|s| l.key.signs(&s)))
}

#[test]
fn a_known_own_key_gives_the_key() {
    let play = |&cell: &Cell| {
        format!(
            "{}, one cheater, one release, the 48 bytes of one more maker known. With its own key given: {}. Control, the \
             hash of its 32 bytes alone, which misses the own key of the crate: {}",
            key(cell).title(),
            known(cell, false),
            known(cell, true)
        )
    };
    outcome("outside-own-key", &each(&[(3, 1, 3, 3), (4, 1, 3, 3)], play));
}
