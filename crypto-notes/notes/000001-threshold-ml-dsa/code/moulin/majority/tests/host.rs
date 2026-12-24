//! The module host refuses each slip that its types cover, beside a life of a key that passes.
#![allow(clippy::result_large_err)]
mod common;
use common::run::World;
use harness::seed::{Seeds, fixed};
use harness::stock;
use moulin_core::hash::{Digest, encode, prf, spans};
use moulin_majority::channel::Entry;
use moulin_majority::committee::{Committee, Shared};
use moulin_majority::coordinator::{Failure, Online, Turn};
use moulin_majority::group::Kind;
use moulin_majority::host::{
    self, Clock, Kept, Keyed, Keying, Keys, Led, Prepare, Preparing, Ready, StoreKey, ToGive, ToMake, ToTake,
    order,
};
use moulin_majority::sealed::{self, Source};
use moulin_majority::select::Selector;
use moulin_majority::sign::Signing;
use moulin_majority::{Abort, Step, key_file};

const REFUSED: Option<Abort> = Some(Abort::Task);
const EARLY: Option<Abort> = Some(Abort::OutOfTurn);

/// The store key of machine i.
fn key(i: usize) -> StoreKey {
    StoreKey::new(&fixed("store", i as u64)).unwrap()
}

fn source(world: &World, i: usize, run: u64) -> Source {
    Source::new(&world.seeds.get("host", i, run), world.nodes[i].hedge[..].try_into().unwrap(), 0)
}

fn kem(world: &World, i: usize) -> [u8; 64] {
    world.nodes[i].kem[..].try_into().unwrap()
}

/// The record of the keys of machine i, under this order number and not yet bound.
fn drawn(world: &World, i: usize, order: u64) -> Entry {
    Keys::given(&key(i), &kem(world, i), world.nodes[i].hedge[..].try_into().unwrap(), order)
}

/// The same, bound to this committee at their own index, or in place of lost keys.
fn record(world: &World, i: usize, on: &Committee, tr: Option<&Digest>) -> Entry {
    let stored = drawn(world, i, order(on));
    let own = Keys::read(&key(i), &stored).unwrap().public();
    match (1..=on.n() as u8).find(|&j| on.key(j) == own) {
        Some(index) => Keys::bind((&key(i), &stored), on, index, tr).unwrap(),
        None => Keys::replace((&key(i), &stored), on).unwrap(),
    }
}

/// The keys, read back.
fn bound(world: &World, i: usize, on: &Committee, tr: Option<&Digest>) -> Keys {
    Keys::read(&key(i), &record(world, i, on, tr)).unwrap()
}

fn sent<T>(step: Result<Step<T>, Abort>, keep: impl FnOnce(T)) -> Option<Vec<u8>> {
    Some(match step.ok()? {
        Step::Send(message) => message,
        Step::Done(value, message) => {
            keep(value);
            message
        }
    })
}

type Starts = Vec<(usize, Entry, (Keying, Vec<u8>))>;
type Marked = Vec<(Kept, Result<Digest, Abort>)>;

/// A run that makes or moves a key, with a change of the last reply. Each new share goes through its stored form.
fn run(mut desk: sealed::Keying, starts: Starts, last: fn(&mut Vec<u8>)) -> (Shared, Marked) {
    let (mut parties, mut messages): (Vec<_>, Vec<_>) =
        starts.into_iter().map(|(i, keys, (party, first))| ((i, keys, party, None), Some(first))).unzip();
    let mut seat = None;
    loop {
        match desk.round(&messages).unwrap() {
            Turn::Reply(reply) => parties.iter_mut().enumerate().for_each(|(p, (i, keys, party, held))| {
                let (reply, own) = (reply.to(p), key(*i));
                // An old party has left before the last rounds.
                let Ok(step) = party.round(&reply) else { return messages[p] = None };
                messages[p] = Some(match step {
                    Keyed::Send(message) | Keyed::Leave(message) => message,
                    Keyed::Store => {
                        // Nothing follows beside a share, on bytes under another key or of another seat, and early calls
                        // change nothing.
                        assert_eq!(party.record(&own, (keys, Some(&[]))).err(), REFUSED);
                        let other = seat.take().map(|share: Kept| share.write(&own));
                        let true_bytes = party.record(&own, (keys, None)).unwrap();
                        let apart = Kept::read(&own, &true_bytes).unwrap().write(&key(99));
                        for bytes in [apart].into_iter().chain(other) {
                            assert_eq!(party.stored(&own, &bytes).err(), REFUSED);
                        }
                        assert!(party.confirm(&[0; 4]).err() == EARLY && party.round(&reply).err() == EARLY);
                        let bytes = party.record(&own, (keys, None)).unwrap();
                        let message = party.stored(&own, &bytes).unwrap();
                        assert!(
                            party.stored(&own, &bytes).err() == EARLY && party.confirm(&reply).err() == EARLY
                        );
                        assert_eq!(party.record(&own, (keys, None)).err(), EARLY);
                        (*held, seat) = (Kept::read(&own, &bytes), Kept::read(&own, &bytes));
                        message
                    }
                });
            }),
            Turn::Done(on, reply) => {
                let mut out = Vec::new();
                for (p, (_, _, mut party, held)) in parties.into_iter().enumerate() {
                    let (Some(kept), mut bytes) = (held, reply.to(p)) else { continue };
                    last(&mut bytes);
                    out.push((kept, party.confirm(&bytes)));
                }
                return (on, out);
            }
        }
    }
}

/// What a new party approves.
fn approval(on: &Shared) -> [Digest; 3] {
    [on.name, on.committee.hash(), on.key.tr()]
}

fn keyed(desk: sealed::Keying, starts: Starts) -> (Shared, Vec<(Kept, Digest)>) {
    let (on, held) = run(desk, starts, |_| ());
    (on, held.into_iter().map(|(kept, mark)| (kept, mark.unwrap())).collect())
}

fn making(world: &World, on: &Committee, n: u64) -> (sealed::Keying, Starts) {
    let (desk, task) = sealed::Keying::keygen(on, true);
    let start = |i| {
        let (approved, keys) = (&mut Some(ToMake { to: on.hash() }), bound(world, i, on, None));
        let started = Keying::make(approved, on, (&keys, None), &task, source(world, i, n)).unwrap();
        (i, record(world, i, on, None), started)
    };
    (desk, (0..on.n()).map(start).collect())
}

fn moving(
    world: &World,
    (on, held, file): (&Shared, &[(Kept, Digest)], &[u8]),
    new: &Committee,
    n: u64,
) -> (sealed::Keying, Starts) {
    let (desk, task) = sealed::Keying::reshare(on, &[1, 2, 3], new, true).unwrap();
    let start = |i: usize| {
        let (to, tr) = if i < held.len() { (&on.committee, None) } else { (new, Some(on.key.tr())) };
        let (keys, source) = (bound(world, i, to, tr.as_ref()), source(world, i, n));
        let started = match held.get(i) {
            Some((kept, _)) => Keying::give(
                (kept, &mut Some(ToGive { name: on.name, to: new.hash() })),
                new,
                &keys,
                &task,
                source,
            ),
            None => {
                let approved = &mut Some(ToTake { from: approval(on), to: new.hash() });
                Keying::take((file, approved), new, (&keys, None), &task, source)
            }
        };
        (i, record(world, i, to, tr.as_ref()), started.unwrap())
    };
    (desk, (0..6).map(start).collect())
}

fn made(world: &World, on: &Committee) -> (Shared, Vec<(Kept, Digest)>) {
    let (desk, starts) = making(world, on, 0);
    keyed(desk, starts)
}

/// A batch of this form on the first n parties, with the coordinator's batch before it has judged the last answers.
fn formed(
    world: &World,
    on: &Shared,
    held: &[(Kept, Digest)],
    [first, run]: [usize; 2],
    form: [usize; 4],
) -> (Led, Vec<Ready>) {
    let [n, a, k, w] = form;
    let (mut desk, task) =
        Preparing::start(on, &Vec::from_iter(1..=n as u8), [a, k, w], &[[1; 64], [2; 64]]).unwrap();
    let start = |p: usize| {
        // The machines from 3 on have taken their key.
        let own = bound(world, first + p, &on.committee, (first > 0).then(|| on.key.tr()).as_ref());
        Prepare::start(&held[p].0, &own, &task, source(world, first + p, run as u64)).unwrap()
    };
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..n).map(start).map(|(x, m)| (x, Some(m))).unzip();
    let mut ready = Vec::new();
    loop {
        let places = desk.parties().len();
        let (reply, led) = match desk.round(&messages).ok().unwrap() {
            Turn::Reply(reply) => (reply, None),
            Turn::Done(led, reply) => (reply, Some(led)),
        };
        (0..places).for_each(|p| {
            messages[p] = sent(parties[p].round(&reply.to(p)), |own| ready.extend(own.map(|own| *own)))
        });
        messages.truncate(desk.parties().len());
        if let Some(led) = led {
            assert_eq!(desk.parties().len(), ready.len());
            return (led, ready);
        }
    }
}

fn batch(world: &World, on: &Shared, held: &[(Kept, Digest)], first: usize, run: usize) -> (Led, Vec<Ready>) {
    let (mut led, ready) = formed(world, on, held, [first, run], [3, 8, 0, 0]);
    assert!(led.complaints(&[]).is_none());
    (led, ready)
}

fn signed(
    led: &mut Led,
    mut desk: Online,
    ready: &mut [Ready],
    starts: Vec<(Signing, Vec<u8>)>,
) -> Vec<Vec<u8>> {
    let (mut phases, mut messages): (Vec<_>, Vec<_>) = starts.into_iter().map(|(x, m)| (x, Some(m))).unzip();
    loop {
        match led.round(&mut desk, &messages).ok().unwrap() {
            Turn::Done(signatures, _) => return signatures,
            Turn::Reply(reply) => (0..3).for_each(|p| {
                messages[p] = sent(ready[p].round(&mut phases[p], &reply.to(p)), |_| ());
            }),
        }
    }
}

/// A request of the coordinator, from a copy of its batch that serves this request alone.
fn asked(world: &World, on: &Shared, held: &[(Kept, Digest)], attempt: usize, old: Option<&[u8]>) -> Vec<u8> {
    let mut led = batch(world, on, held, 0, 1).0;
    let numbers = [led.left()[attempt]];
    match old {
        Some(old) => led.ask_key_file(&numbers, old).unwrap().1,
        None => led.ask(&numbers, b"c", b"m").unwrap().1,
    }
}

/// The key file of a sharing, which came from the sharing named old.
fn filed(world: &World, on: &Shared, held: &[(Kept, Digest)], first: usize, old: &[u8]) -> Vec<u8> {
    let (mut led, mut ready) = batch(world, on, held, first, 9);
    let (desk, request) = led.ask_key_file(&led.left(), old).unwrap();
    let start =
        |p: usize, own: &mut Ready| own.sign_key_file(&held[p].0, &key(first + p), &held[p].1, &request);
    let starts = ready.iter_mut().enumerate().map(|(p, own)| start(p, own).unwrap()).collect();
    key_file::write(on, old, &signed(&mut led, desk, &mut ready, starts)[0])
}

#[test]
fn a_key_is_made_used_moved_and_retired() {
    let world = World::new(6, Seeds::Fixed("host"));
    let (old, new) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
    let (on, held) = made(&world, &old);
    let (mut led, mut ready) = batch(&world, &on, &held, 0, 1);
    let (desk, request) = led.ask(&led.left(), b"c", b"m").unwrap();
    let starts = ready.iter_mut().map(|own| own.sign(&on.name, &request, b"c", b"m").unwrap()).collect();
    let signatures = signed(&mut led, desk, &mut ready, starts);
    stock::assert_verifies(on.key.bytes(), b"c", b"m", &signatures[0]);
    let first = filed(&world, &on, &held, 0, &[]);
    let (desk, starts) = moving(&world, (&on, &held, &first), &new, 2);
    let (moved, next) = keyed(desk, starts);
    let files = [first, filed(&world, &moved, &next, 3, &on.name)];
    let retires = |kept: &Kept| files.each_ref().map(|file| kept.retires(file));
    assert_eq!([retires(&held[0].0), retires(&next[0].0)], [[false, true], [false, false]]);
    // The key goes to a higher order alone, and a file of another key retires nothing.
    let back = sealed::Keying::reshare(&moved, &[1, 2, 3], &old, true).unwrap().1;
    assert!(order(&old) < order(&new));
    assert_eq!(
        Keying::give(
            (&next[0].0, &mut Some(ToGive { name: moved.name, to: old.hash() })),
            &old,
            &bound(&world, 3, &new, Some(&on.key.tr())),
            &back,
            source(&world, 3, 3)
        )
        .err(),
        REFUSED
    );
    // A party that has taken the key hands it on, on keys that are bound to this key alone.
    let listed = Vec::from_iter((1..4).map(|i| old.key(i).to_vec()));
    let third = Committee::new(3, &listed, &[7; 96]).unwrap();
    let onward = sealed::Keying::reshare(&moved, &[1, 2, 3], &third, true).unwrap().1;
    let hands = |tr: Option<&Digest>| {
        let approved = &mut Some(ToGive { name: moved.name, to: third.hash() });
        let keys = bound(&world, 3, &new, tr);
        Keying::give((&next[0].0, approved), &third, &keys, &onward, source(&world, 3, 3)).err()
    };
    assert_eq!([hands(Some(&on.key.tr())), hands(None), hands(Some(&[5; 64]))], [None, REFUSED, REFUSED]);
    let take = |from: &[Digest; 3], file: &[u8], to: &Committee, i: usize, task: &[u8]| {
        Keying::take(
            (file, &mut Some(ToTake { from: *from, to: to.hash() })),
            to,
            (&bound(&world, i, to, Some(&on.key.tr())), None),
            task,
            source(&world, i, 3),
        )
        .err()
    };
    assert_eq!(take(&approval(&moved), &files[1], &old, 0, &back), REFUSED);
    // A new party starts on the key file of the approved sharing alone, and a committee of equal order is refused.
    let task = |to| sealed::Keying::reshare(&on, &[1, 2, 3], to, true).unwrap().1;
    let keys = Vec::from_iter((1..4).map(|i| new.key(i).to_vec()));
    let level = Committee::new(3, &keys, &[&[0; 8][..], &[9; 88]].concat().try_into().unwrap()).unwrap();
    assert_eq!(take(&approval(&on), &files[0], &new, 3, &task(&new)), None);
    let mut elsewhere = Some(ToTake { from: approval(&on), to: old.hash() });
    let own = bound(&world, 3, &new, Some(&on.key.tr()));
    let joins =
        Keying::take((&files[0], &mut elsewhere), &new, (&own, None), &task(&new), source(&world, 3, 3));
    assert!(joins.err() == REFUSED && elsewhere.is_some());
    // A refused task spends no approval, and a start spends it.
    let first_keys = bound(&world, 0, &old, None);
    let (mut join, mut hand) = (
        Some(ToTake { from: approval(&on), to: new.hash() }),
        Some(ToGive { name: on.name, to: new.hash() }),
    );
    for (bytes, left) in [(&back, true), (&task(&new), false)] {
        let _ = Keying::take((&files[0], &mut join), &new, (&own, None), bytes, source(&world, 3, 5));
        let _ = Keying::give((&held[0].0, &mut hand), &new, &first_keys, bytes, source(&world, 0, 5));
        assert_eq!([join.is_some(), hand.is_some()], [left; 2]);
    }
    for part in 0..3 {
        let mut other = approval(&on);
        other[part][0] ^= 1;
        assert_eq!(take(&other, &files[0], &new, 3, &task(&new)), REFUSED);
    }
    assert_eq!(take(&approval(&on), &files[0][1..], &new, 3, &task(&new)), REFUSED);
    assert_eq!(take(&approval(&on), &files[0], &level, 3, &task(&level)), REFUSED);
    let give = |name, target: &Committee, to| {
        Keying::give(
            (&held[0].0, &mut Some(ToGive { name, to: target.hash() })),
            to,
            &first_keys,
            &task(to),
            source(&world, 0, 4),
        )
        .err()
    };
    assert_eq!([give(on.name, &new, &new), give(on.name, &level, &level)], [None, REFUSED]);
    assert_eq!([give(moved.name, &new, &new), give(on.name, &old, &new)], [REFUSED; 2]);
    // The test reads the whole key, and serves a share that no longer reads.
    let mut near = on.key.bytes().to_vec();
    assert!(host::retires(&files[1], &near, order(&old)));
    *near.last_mut().unwrap() ^= 1;
    assert!(!host::retires(&files[1], &near, order(&old)));
    let low = Committee::new(3, &keys, &core::array::from_fn(|i| i as u8 + 1)).unwrap();
    assert_eq!(order(&low), 0x0807_0605_0403_0201);
    let other = World::new(3, Seeds::Fixed("other"));
    assert!(!made(&other, &other.committee(3, 0, 3)).1[0].0.retires(&files[1]));
}

#[test]
fn keys_serve_one_description_and_no_run_starts_beside_a_share() {
    let world = World::new(6, Seeds::Fixed("host"));
    let (old, new) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
    let twin = |on: &Committee| {
        let (keys, mut context) = (Vec::from_iter((1..4).map(|i| on.key(i).to_vec())), [9; 96]);
        context[..8].copy_from_slice(&order(on).to_le_bytes());
        Committee::new(3, &keys, &context).unwrap()
    };
    let make = |approved: &mut Option<ToMake>, on: &Committee, keys: &Keys, standing: Option<&[u8]>| {
        let task = sealed::Keying::keygen(on, true).1;
        Keying::make(approved, on, (keys, standing), &task, source(&world, 0, 0)).err()
    };
    let word = |on: &Committee| Some(ToMake { to: on.hash() });
    // A start spends its approval, and a refusal spends none.
    let (own, mut approved) = (bound(&world, 0, &old, None), word(&old));
    assert!(make(&mut approved, &old, &own, Some(&[])) == REFUSED && approved.is_some());
    let refused = Keying::make(&mut approved, &old, (&own, None), &[], source(&world, 0, 0)).err();
    assert!(refused == REFUSED && approved.is_some());
    let (task, hedged) = (sealed::Keying::keygen(&old, true).1, source(&world, 1, 0));
    let refused = Keying::make(&mut approved, &old, (&own, None), &task, hedged).err();
    assert!(refused == REFUSED && approved.is_some(), "the hedge of other keys");
    assert!(make(&mut approved, &old, &own, None).is_none() && approved.is_none());
    assert_eq!([make(&mut None, &old, &own, None), make(&mut word(&new), &old, &own, None)], [REFUSED; 2]);
    // A second description with the same keys and order, and a second use of the first.
    let (second, tr, unbound) = (twin(&old), [5; 64], drawn(&world, 0, order(&old)));
    assert_eq!(make(&mut word(&second), &second, &bound(&world, 0, &second, None), None), None);
    assert_eq!(make(&mut word(&second), &second, &own, None), REFUSED);
    assert_eq!(make(&mut word(&old), &old, &bound(&world, 0, &old, Some(&tr)), None), REFUSED);
    assert_eq!(make(&mut word(&old), &old, &Keys::read(&key(0), &unbound).unwrap(), None), REFUSED);
    // A binding stays, also under another store key.
    let binding = Keys::bind((&key(0), &unbound), &old, 1, None).unwrap();
    let moved = Keys::moved((&key(0), &binding), &key(7)).unwrap();
    for (under, stored) in [(key(0), &binding), (key(7), &moved)] {
        let bind = |to, tr| Keys::bind((&under, stored), to, 1, tr);
        assert_eq!([bind(&second, None).err(), bind(&old, Some(&tr)).err()], [REFUSED; 2]);
        assert!(bind(&old, None).unwrap()[..] == stored[..]);
    }
    assert!(Keys::moved((&key(7), &binding), &key(0)).is_none());
    // The committee has the order number and lists the key at the named index.
    let bind = |i, order, to, index| Keys::bind((&key(i), &drawn(&world, i, order)), to, index, None).err();
    assert_eq!([0, 1, 2, 3, 4].map(|j| bind(2, 0, &old, j)), [REFUSED, REFUSED, REFUSED, None, REFUSED]);
    let near = [order(&new) - 1, order(&new), order(&new) + 1];
    assert_eq!(near.map(|order| bind(3, order, &new, 1)), [REFUSED, None, REFUSED]);
    assert_eq!(Keys::bind((&key(1), &unbound), &old, 1, None).err(), REFUSED);
    // A new party takes the key to which its keys are bound, and none beside a share.
    let (on, held) = made(&world, &old);
    let (file, task) =
        (filed(&world, &on, &held, 0, &[]), sealed::Keying::reshare(&on, &[1, 2, 3], &new, true).unwrap().1);
    let take = |tr: Option<&Digest>, standing: Option<&[u8]>| {
        let mut approved = Some(ToTake { from: approval(&on), to: new.hash() });
        let keys = (&bound(&world, 3, &new, tr), standing);
        let refused = Keying::take((&file, &mut approved), &new, keys, &task, source(&world, 3, 2)).err();
        assert_eq!(refused.is_some(), approved.is_some());
        refused
    };
    let true_tr = on.key.tr();
    assert_eq!(take(Some(&true_tr), None), None);
    let (approved, keys) =
        (&mut Some(ToTake { from: approval(&on), to: new.hash() }), bound(&world, 3, &new, Some(&true_tr)));
    let hedged = Keying::take((&file, approved), &new, (&keys, None), &task, source(&world, 4, 2)).err();
    assert_eq!(hedged, REFUSED, "the hedge of other keys");
    assert_eq!([take(Some(&true_tr), Some(&[1])), take(Some(&tr), None), take(None, None)], [REFUSED; 3]);
    // An old party and a batch run on the keys of their committee, with their hedge.
    let batch = Preparing::start(&on, &[1, 2, 3], [4, 0, 0], &[[1; 64], [2; 64]]).unwrap().1;
    let starts = |keys: &Keys, hedge: usize| {
        let approved = &mut Some(ToGive { name: on.name, to: new.hash() });
        let gives = Keying::give((&held[0].0, approved), &new, keys, &task, source(&world, hedge, 2)).err();
        [gives, Prepare::start(&held[0].0, keys, &batch, source(&world, hedge, 2)).err()]
    };
    let later = Keys::read(&key(0), &unbound).unwrap();
    // Keys that replace lost ones serve batches alone, and keys that the committee lists replace none.
    let fresh = bound(&world, 5, &old, None);
    assert!(starts(&fresh, 5) == [REFUSED, None] && make(&mut word(&old), &old, &fresh, None) == REFUSED);
    let replace = |i, order| Keys::replace((&key(i), &drawn(&world, i, order)), &old).err();
    assert_eq!(
        [replace(0, 0), replace(2, 0), replace(5, 1), replace(5, 0)],
        [REFUSED, REFUSED, REFUSED, None]
    );
    assert_eq!(Keys::replace((&key(5), &record(&world, 5, &old, None)), &second).err(), REFUSED);
    assert_eq!([starts(&own, 0), starts(&own, 1)], [[None; 2], [REFUSED; 2]]);
    assert_eq!([starts(&bound(&world, 0, &second, None), 0), starts(&later, 0)], [[REFUSED; 2]; 2]);
}

/// A share is written on the keys of its own run alone.
#[test]
fn a_record_needs_the_keys_of_the_run() {
    let world = World::new(6, Seeds::Fixed("host"));
    let (old, new) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
    let (on, held) = made(&world, &old);
    let (file, tr) = (filed(&world, &on, &held, 0, &[]), on.key.tr());
    let runs = [
        (making(&world, &old, 0), &old, None),
        (moving(&world, (&on, &held, &file), &new, 2), &new, Some(&tr)),
    ];
    for ((mut desk, starts), to, tr) in runs {
        let (mut parties, mut messages): (Vec<_>, Vec<_>) =
            starts.into_iter().map(|x| (x.2.0, Some(x.2.1))).unzip();
        let first = parties.len() - 3;
        assert_eq!(parties[first].record(&key(first), (&record(&world, first, to, tr), None)).err(), EARLY);
        'run: loop {
            let Ok(Turn::Reply(reply)) = desk.round(&messages) else { panic!("a key on these seeds") };
            for p in 0..parties.len() {
                match parties[p].round(&reply.to(p)) {
                    Ok(Keyed::Send(message) | Keyed::Leave(message)) => messages[p] = Some(message),
                    Ok(Keyed::Store) => break 'run,
                    Err(_) => messages[p] = None,
                }
            }
        }
        let writes = |keys: &[u8]| parties[first].record(&key(first), (keys, None)).err();
        let beside = Keys::moved((&key(first + 1), &record(&world, first + 1, to, tr)), &key(first)).unwrap();
        let other_use = record(&world, first, to, if tr.is_some() { None } else { Some(&[5; 64]) });
        let others = [drawn(&world, first, order(to)), beside, other_use, Entry::default()];
        assert_eq!(others.each_ref().map(|keys| writes(keys)), [REFUSED; 4]);
        assert_eq!(writes(&record(&world, first, to, tr)), None);
    }
}

#[test]
fn keys_follow_from_fresh_bytes_and_the_order_number() {
    let draw = |fresh: u8, order| {
        let keys = Keys::read(&key(0), &Keys::draw(&key(0), &[fresh; 64], order).unwrap()).unwrap();
        [*keys.kem_seed(), *keys.hedge()]
    };
    let part = |label| prf(&[1; 64], label, &[&7u64.to_le_bytes()]).bytes::<64>();
    let due = [part("m/1/host kem"), part("m/1/host hedge")].concat();
    assert!(draw(1, 7).concat() == due && draw(1, 8)[0] != draw(1, 7)[0] && draw(2, 7)[1] != draw(1, 7)[1]);
    assert!(Keys::draw(&key(0), &[0; 64], 7).is_none());
    // The record hides the seeds, and reads under its own store key and kind alone.
    let stored = Keys::draw(&key(0), &[1; 64], 7).unwrap();
    assert!(!due.chunks(16).any(|part| stored.windows(16).any(|window| window == part)));
    let keys = Keys::read(&key(0), &stored).unwrap();
    assert_eq!(keys.public(), moulin_majority::ext::kem_key(keys.kem_seed()));
    let inner = encode(&[keys.kem_seed(), keys.hedge(), &7u64.to_le_bytes(), &[]]);
    let tag: [u8; 64] = prf(&fixed::<64>("store", 0), "m/1/store tag", &[&[1], b"keys", &inner]).bytes();
    assert!(stored[stored.len() - 64..] == tag);
    assert!(Keys::read(&key(1), &stored).is_none() && Kept::read(&key(0), &stored).is_none());
    assert!(Keys::read(&key(0), &key(0).tagged(b"keys", &inner)).is_none());
}

#[test]
fn stored_bytes_need_the_store_key() {
    let world = World::new(3, Seeds::Fixed("host"));
    let held = made(&world, &world.committee(3, 0, 3)).1;
    let stored = held[0].0.write(&key(0));
    assert!(Kept::read(&key(0), &stored).is_some_and(|kept| kept.write(&key(0))[..] == stored[..]));
    assert!(
        Kept::read(&key(1), &stored).is_none() && Kept::read(&key(0), &held[0].0.share().write()).is_none()
    );
    // A record shows no window of its bytes, and two records that differ in one byte share no stream.
    let (plain, inner) = (held[0].0.share().write(), encode(&[&held[0].0.share().write(), &[]]));
    assert!(!plain.chunks(16).any(|part| stored.windows(16).any(|window| window == part)));
    let [x, y] = [0, 1].map(|last| key(0).tagged(b"row", &[&[7; 63][..], &[last]].concat()));
    assert!(x[..16] != y[..16] && key(0).untagged(b"row", &x).unwrap()[..63] == [7; 63]);
    // The form of a record, from the specification: the stream reads the store key and the tag.
    let (raw, form): ([u8; 64], _) = (fixed("store", 0), key(0).tagged(b"row", &[0; 80]));
    let tag: [u8; 64] = prf(&raw, "m/1/store tag", &[&[0], b"row", &[0; 80]]).bytes();
    assert!(form[..] == [&prf(&raw, "m/1/store stream", &[&tag]).bytes::<80>()[..], &tag].concat());
    let other_kind = key(0).tagged(b"share", &inner);
    assert!(
        key(0).untagged(b"share", &other_kind).is_some() && key(0).untagged(b"row", &other_kind).is_none()
    );
    assert!(StoreKey::new(&[0; 64]).is_none());
    // A change of the key takes the old record with its mark, and the same share under the new key.
    let again = |from: usize, mark, to: usize| {
        let [old, new] = [(from, 0), (to, 7)].map(|(share, under)| held[share].0.write(&key(under)));
        Kept::marked_again((&key(0), &old), mark, (&key(7), &new))
    };
    assert!(again(0, &held[1].1, 0).is_none() && again(0, &held[0].1, 1).is_none());
    let (desk, starts) = making(&world, &held[0].0.public().committee, 5);
    let other = keyed(desk, starts).1[0].0.write(&key(7));
    assert!(Kept::marked_again((&key(0), &stored), &held[0].1, (&key(7), &other)).is_none());
    let (mark, moved) = (again(0, &held[0].1, 0).unwrap(), held[0].0.write(&key(7)));
    assert_eq!(Kept::marked_again((&key(7), &moved), &mark, (&key(0), &stored)), Some(held[0].1));
    assert!(Kept::marked_again((&key(7), &stored), &mark, (&key(0), &stored)).is_none());
    assert!(Kept::marked_again((&key(7), &moved), &mark, (&key(0), &moved)).is_none());
    assert!(Kept::read(&key(0), &other_kind).is_none() && Kept::read(&key(0), &stored[..63]).is_none());
}

#[test]
fn a_batch_serves_its_sharing_a_framed_message_and_a_marked_key_file() {
    let world = World::new(3, Seeds::Fixed("host"));
    let (on, held) = made(&world, &world.committee(3, 0, 3));
    let (mut led, mut ready) = batch(&world, &on, &held, 0, 1);
    let left = led.left();
    let request = led.ask(&left[..1], b"c", b"m").unwrap().1;
    assert!(*ready[0].sharing() == on.name && led.ask(&left[1..2], b"c", b"m").err() == EARLY);
    assert_eq!(led.ask_key_file(&left[1..2], &[]).err(), EARLY);
    assert_eq!(ready[0].sign(&[0; 64], &request, b"c", b"m").err(), REFUSED);
    assert_eq!(ready[0].sign(&on.name, &request, b"", b"cm").err(), REFUSED);
    // The mark of another machine, and an old name that the run did not have.
    let file = asked(&world, &on, &held, 1, Some(&[]));
    assert_eq!(ready[0].sign_key_file(&held[0].0, &key(0), &held[1].1, &file).err(), REFUSED);
    // A record of the caller's is no mark, nor is the mark of another sharing of this host, whose share the batch refuses.
    let minted = key(0).tagged(b"mark", &on.name)[64..].try_into().unwrap();
    assert_eq!(ready[0].sign_key_file(&held[0].0, &key(0), &minted, &file).err(), REFUSED);
    let (desk, starts) = making(&world, &on.committee, 5);
    let other = keyed(desk, starts).1;
    assert_eq!(ready[0].sign_key_file(&held[0].0, &key(0), &other[0].1, &file).err(), REFUSED);
    assert_eq!(ready[0].sign_key_file(&other[0].0, &key(0), &other[0].1, &file).err(), REFUSED);
    let false_old = asked(&world, &on, &held, 2, Some(&on.name));
    assert_eq!(ready[0].sign_key_file(&held[0].0, &key(0), &held[0].1, &false_old).err(), REFUSED);
    assert!(ready[0].sign_key_file(&held[0].0, &key(0), &held[0].1, &file).is_ok());
    // A phase of another batch leaves this one, and a failed test of any kind drops it.
    let (mut twin, mut apart) = batch(&world, &on, &held, 0, 2);
    let twins = twin.ask(&twin.left()[..1], b"c", b"m").unwrap().1;
    let mut foreign = apart[1].sign(&on.name, &twins, b"c", b"m").unwrap().0;
    assert_eq!(ready[1].round(&mut foreign, &[0; 68]).err(), REFUSED);
    let mut cut = ready[1].sign(&on.name, &request, b"c", b"m").unwrap().0;
    assert_eq!(ready[1].round(&mut cut, &[0; 5]).err(), Some(Abort::Malformed));
    // The dropped batch leaves the phase of another batch, or of another place, as it is.
    let mut beside = ready[2].sign(&on.name, &request, b"c", b"m").unwrap().0;
    for phase in [&mut foreign, &mut beside] {
        assert!(ready[1].round(phase, &[0; 68]).err() == REFUSED && phase.live() == 1);
    }
    assert_eq!(apart[1].round(&mut foreign, &[0; 68]).err(), Some(Abort::Complaint(1)));
    assert_eq!(ready[1].sign_key_file(&held[1].0, &key(1), &held[1].1, &file).err(), Some(Abort::OutOfTurn));
    let mut phase = ready[0].sign(&on.name, &request, b"c", b"m").unwrap().0;
    assert_eq!(ready[0].round(&mut phase, &[0; 68]).err(), Some(Abort::Complaint(2)));
    let later = asked(&world, &on, &held, 3, None);
    assert_eq!(ready[0].sign(&on.name, &later, b"c", b"m").err(), Some(Abort::OutOfTurn));
}

#[test]
fn no_mark_comes_without_the_last_echo_and_the_stored_share() {
    let world = World::new(6, Seeds::Fixed("host"));
    let (old, new) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
    let mut early = making(&world, &old, 0).1.remove(0).2.0;
    assert!(early.confirm(&[0; 4]).err() == EARLY && early.stored(&key(0), &[]).err() == EARLY);
    // A reply with no tags, and a change in the first byte of the private part.
    let changes: [fn(&mut Vec<u8>); 2] = [
        |x| x.truncate(4),
        |x| {
            let common = u32::from_le_bytes(x[..4].try_into().unwrap()) as usize;
            x[4 + common] ^= 1;
        },
    ];
    let (on, held) = made(&world, &old);
    let file = filed(&world, &on, &held, 0, &[]);
    for (n, change) in changes.into_iter().enumerate() {
        let ((a, x), (b, y)) =
            (making(&world, &old, 0), moving(&world, (&on, &held, &file), &new, 2 + n as u64));
        assert!(run(a, x, change).1.iter().chain(&run(b, y, change).1).all(|(_, mark)| mark.is_err()));
    }
}

#[test]
fn a_share_with_repeated_pair_keys_signs_no_file_on_a_batch_of_another_sharing() {
    let world = World::new(5, Seeds::Fixed("host"));
    let on = world.committee(3, 0, 5);
    let (first, held) = made(&world, &on);
    let ((desk, mut starts), fresh) = (making(&world, &on, 0), making(&world, &on, 6).1);
    starts.splice(3.., fresh.into_iter().skip(3));
    let (second, other) = keyed(desk, starts);
    let (mut led, mut ready) = batch(&world, &first, &held, 0, 1);
    let numbers = led.ask_key_file(&led.left()[..1], &[]).unwrap().1;
    let report = key_file::report(&second, &[]);
    let parts = spans(&numbers, 3).unwrap();
    let request = encode(&[parts[0].of(&numbers), parts[1].of(&numbers), &key_file::message(&report)]);
    assert!(held[0].0.share().pair_keys[..192] == other[0].0.share().pair_keys[..192]);
    assert_eq!(ready[0].sign_key_file(&other[0].0, &key(0), &other[0].1, &request).err(), REFUSED);
}

#[test]
fn the_coordinator_judges_on_the_set_of_its_task_and_drops_a_failed_batch() {
    let world = World::new(5, Seeds::Fixed("host"));
    let (on, held) = made(&world, &world.committee(3, 0, 5));
    // Helper 5 of a packed batch gives party 1 a false view tag.
    let (mut desk, task) = Preparing::start(&on, &[1, 2, 3, 4, 5], [4, 2, 3], &[[1; 64], [2; 64]]).unwrap();
    let keys = |p| bound(&world, p, &on.committee, None);
    let start = |p: usize| Prepare::start(&held[p].0, &keys(p), &task, source(&world, p, 1)).unwrap();
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..5).map(start).map(|(x, m)| (x, Some(m))).unzip();
    let hand = (0..).find_map(|step| match desk.round(&messages) {
        Ok(Turn::Reply(reply)) => {
            (0..5).for_each(|p| messages[p] = sent(parties[p].round(&reply.to(p)), |_| ()));
            messages[4].as_mut().unwrap()[0] ^= (step == 4) as u8;
            None
        }
        Err(sealed::Stop::Hand(hand)) => Some(hand),
        _ => panic!("the tag is handed over"),
    });
    let (hand, party) = (hand.unwrap(), parties.remove(0));
    let Abort::Complaint(named) = party.handed(&hand[0]) else { panic!("party 1 complains") };
    let found = desk.handed(&hand, &[Some(vec![named]), None, None, None, None]);
    assert!(desk.parties().len() == 5 && found.disputes == [(1, 5)] && found.cheaters.is_empty());
    let starts = |x, y| Preparing::start(&on, &[1, 2, 3], [4, 0, 0], &[[x; 64], [y; 64]]).is_some();
    assert!(starts(1, 2) && !starts(1, 0) && !starts(0, 1) && !starts(1, 1));
    // No request goes out before the last answers are judged. A holder may name a helper, and a pair ends the batch.
    let (mut led, _) = formed(&world, &on, &held, [0, 2], [5, 4, 2, 3]);
    assert!(
        led.ask(&led.left(), b"", b"m").err() == EARLY && led.ask_key_file(&led.left(), &[]).err() == EARLY
    );
    assert!(led.complaints(&[None, None, None, Some(vec![1])]).is_none() && !led.left().is_empty());
    let found = led.complaints(&[Some(vec![5]), None, None]);
    assert!(found.unwrap().disputes == [(1, 5)] && led.left().is_empty());
    assert!(led.complaints(&[Some(vec![5]), None, None]).is_none());
    // A complaint inside a phase gives a pair, on a message and on a key file, and a call on an ended phase changes nothing.
    for file in [false, true] {
        let (mut led, mut ready) = formed(&world, &on, &held, [0, 3 + file as usize], [5, 4, 2, 3]);
        assert!(led.complaints(&[]).is_none());
        let left = led.left();
        let (mut ended, request) = led.ask(&left[..1], b"", b"m").unwrap();
        let starts = ready.iter_mut().map(|own| own.sign(&on.name, &request, b"", b"m").unwrap());
        let (mut phases, mut messages): (Vec<_>, Vec<_>) = starts.map(|(x, m)| (x, Some(m))).unzip();
        let mut waits = [true; 3];
        let last = loop {
            match led.round(&mut ended, &messages).ok().unwrap() {
                Turn::Done(_, reply) => break reply,
                Turn::Reply(reply) => (0..3).for_each(|p| {
                    assert!(led.complaints(&[]).is_none() && led.ask(&left[1..2], b"", b"m").err() == EARLY);
                    messages[p] = sent(ready[p].round(&mut phases[p], &reply.to(p)), |_| waits[p] = false);
                }),
            }
        };
        assert_eq!(
            led.ask(&left[1..2], &[0; 256], b"m").err(),
            if last.private.is_empty() { REFUSED } else { EARLY }
        );
        assert!(led.complaints(&[]).is_none() && led.round(&mut ended, &messages).is_err());
        if !waits[0] {
            assert!(ready[0].round(&mut phases[0], &[0; 4]).err() == EARLY);
            assert!(ready[0].sign(&on.name, &request, b"", b"m").err() == REFUSED);
        }
        let asked = if file { led.ask_key_file(&left[1..2], &[]) } else { led.ask(&left[1..2], b"", b"m") };
        assert!(led.round(&mut ended, &messages).is_err() && led.ask(&left[2..3], b"", b"m").err() == EARLY);
        let answers = [Some(vec![5]), None, None];
        let Err(Failure::Found(found)) = led.round(&mut asked.unwrap().0, &answers) else { panic!("a pair") };
        assert!(found.disputes == [(1, 5)] && found.cheaters.is_empty() && led.left().is_empty());
    }
}

#[test]
fn a_party_that_leaves_after_a_complaint_on_nobody_is_silent() {
    let world = World::new(5, Seeds::Fixed("host"));
    let (on, held) = made(&world, &world.committee(3, 0, 5));
    for (run, answer) in [&[][..], &[2], &[9]].into_iter().enumerate() {
        let (mut led, mut ready) = formed(&world, &on, &held, [0, run], [3, 4, 0, 0]);
        assert!(led.complaints(&[None, Some(answer.to_vec()), None]).is_none());
        let (mut phase, request) = led.ask(&led.left()[..1], b"", b"m").unwrap();
        let first = |p: usize| ready[p].sign(&on.name, &request, b"", b"m").unwrap().1;
        let [a, c] = [0, 2].map(first);
        let Err(Failure::Found(found)) = led.round(&mut phase, &[Some(a), None, Some(c)]) else {
            panic!("the phase fails")
        };
        assert!(found.silent == [2] && found.disputes.is_empty() && found.cheaters.is_empty());
        let mut selector = Selector::new(5, 3, 4);
        selector.note(&found);
        assert_eq!(selector.pick(&[1, 2, 3, 4, 5]).unwrap().parties, [1, 3, 4]);
    }
    // After a retired batch, the next pick notes the party that has no channel.
    let mut selector = Selector::new(5, 3, 32);
    let picks = [&[1, 3, 4, 5][..], &[1, 2, 3, 4, 5]].map(|linked| selector.pick(linked).unwrap());
    assert!(picks.iter().all(|pick| pick.parties == [1, 3, 4] && pick.attempts == 4));
}

#[test]
fn a_batch_needs_the_own_key_at_the_own_index_or_at_none() {
    let world = World::new(6, Seeds::Fixed("host"));
    let (on, held) = made(&world, &world.committee(3, 0, 5));
    let task = Preparing::start(&on, &[1, 2, 3, 4, 5], [4, 0, 0], &[[1; 64], [2; 64]]).unwrap().1;
    for (p, (kept, _)) in held.iter().enumerate() {
        let start = |i| {
            Prepare::start(kept, &bound(&world, i, &on.committee, None), &task, source(&world, i, 1)).err()
        };
        for i in 0..5 {
            assert_eq!(start(i), if i == p { None } else { REFUSED });
        }
        assert_eq!(start(5), None, "a replaced key");
    }
}

#[test]
fn period_and_deadline_come_from_one_reading() {
    let clock = Clock { origin: 1_000, period: 60, lifetime: 25 };
    let drawn = |source: Source| source.draw(Kind::Plain, false, b"key").to_vec();
    let at =
        |clock: Clock, now| clock.source(now, &[1; 64], &[2; 64]).map(|(x, deadline)| (drawn(x), deadline));
    let due = |period, deadline| Some((drawn(Source::new(&[1; 64], &[2; 64], period)), deadline));
    assert!(at(clock, 1_000) == due(0, 1_025) && at(clock, 1_059) == due(0, 1_084));
    assert!(at(clock, 1_060) == due(1, 1_085) && at(clock, 1_059) != due(1, 1_084));
    let last = u64::MAX - 25;
    assert!(at(clock, last) == due((last - 1_000) / 60, u64::MAX));
    assert!(at(clock, 999).is_none() && at(clock, last + 1).is_none());
    assert!(at(Clock { period: 0, ..clock }, 1_000).is_none());
    assert!(at(Clock { lifetime: 0, ..clock }, 1_000).is_none());
}
