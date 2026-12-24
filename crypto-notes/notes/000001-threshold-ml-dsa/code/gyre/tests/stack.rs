//! The stack of an honest member keeps nothing that gives the key beside f corrupt members and one signature.
#![allow(unsafe_code)]
#[path = "../examples/support/net.rs"]
mod net;
use gyre::Held;
use gyre::coordinator::{Book, Coordinator, Event};
use gyre::deal::deal;
use gyre::finish::transformed;
use gyre::hash::{batch_seed, digest, hedge, hedge_seed, link_kem_seed, sign_coins, spare_seed};
use gyre::member::{Member, shape_of};
use gyre::message::*;
use gyre::newcomer::{parcel_len, receipt_statement};
use gyre::online::{approval_statement, request};
use gyre::poly::{combine, weights};
use gyre::task::{ID_SIG_BYTES, Identity, Kind, Share};
use gyre::transport::{SEAL_BYTES, link_statement, link_to, put_objection, seals, unseal_link};
use gyre::wire::digest_at;
use harness::Meter;
use harness::seed::Seeds;
use mldsa::Set;
use mldsa::ring::{Poly, Q, add, intt, mul, ntt, sub_product};
use net::{Cheat, Net, Party, Plot};
use std::collections::{BTreeSet, HashSet};
use std::sync::Mutex;
use std::sync::mpsc::channel;

enum Ask {
    Step(Vec<u8>),
    Approve,
    /// Drops the member and its share, leaves these bytes on the stack and copies the stack.
    DropAndLook(Vec<u8>),
}
#[inline(never)]
fn clear_stack() {
    let mut b = [0u8; 1_200_000];
    unsafe {
        for i in 0..b.len() {
            (&raw mut b[i]).write_volatile(0);
        }
    }
}
#[inline(never)]
fn copy_stack() -> Vec<u8> {
    let here = 0u64;
    let p = ((std::hint::black_box(&raw const here) as usize) - 1_200_000) as *const u8;
    let mut out = vec![0u8; 1_200_000];
    for i in 0..1_200_000 {
        out[i] = unsafe { p.add(i).read_volatile() };
    }
    out
}
/// Whether the calls have left zeros alone from this many kB to 304 kB below the test's own frame, or to 816 kB in a
/// build with debug assertions, and have used no frame below their wipes. A wipe leaves a few addresses at its end.
fn wiped(stack: &[u8], from: usize) -> bool {
    let (to, most) = if cfg!(debug_assertions) { (816, 16) } else { (304, 8) };
    let (deep, near) = stack[..stack.len() - from * 1024].split_at(stack.len() - to * 1024);
    let left: Vec<_> = deep.chunks(8).filter(|word| *word != [0; 8]).collect();
    near.iter().all(|&byte| byte == 0) && left.len() <= most && left.iter().all(|word| word[6..] == [0, 0])
}
/// Leaves bytes on the stack, as a call with no wipe can.
#[inline(never)]
fn leave(bytes: &[u8]) {
    let mut room = [0u32; 32_768];
    bytes.chunks(4).zip(&mut room).for_each(|(from, to)| *to = u32::from_le_bytes(from.try_into().unwrap()));
    std::hint::black_box(&mut room);
}
/// Runs a call 8 kB down, so that the frames that follow it do not cover what it left.
#[inline(never)]
fn below<T>(call: impl FnOnce() -> T) -> T {
    let gap = [0u8; 8192];
    std::hint::black_box(&gap);
    let out = call();
    std::hint::black_box(&gap);
    out
}
#[inline(never)]
fn join(
    id: &Identity,
    task: gyre::task::Task,
    party: u32,
    link: &[u8; 64],
    share: &Share,
    fresh: u8,
) -> (Box<Member>, Vec<u8>) {
    let (m, h) = Member::join(id, task, party, link, Held::Whole(share), &[fresh; 64]).unwrap();
    (Box::new(m), h)
}
#[test]
fn the_stack_keeps_no_share_of_a_nonce_or_the_key() {
    for form in [gyre::Form::Short, gyre::Form::Wide] {
        assert_eq!(places(form), [0, 512]);
    }
}

/// The places on the stacks at which shares give an aligned piece of 16 values of a row of the nonce, s1 or
/// s2, or of the transform of a row. The second count follows a call that leaves shares of all 32 rows.
fn places(form: gyre::Form) -> [usize; 2] {
    let (t, n, f) = (5, 7, 2);
    let (mut meter, mut net) = (Meter::new(n), Net::new(n, Seeds::Fixed("stack2")));
    let mut group = net.group(&(0..n).collect::<Vec<_>>(), t, f);
    group.form = form;
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 1, 1);
    for fresh in 0..40u8 {
        let (mut tos, mut gots, mut hs) = (Vec::new(), Vec::new(), Vec::new());
        for i in 0..n {
            let (to, from) = channel::<Ask>();
            let (back, got) = channel::<Option<Vec<u8>>>();
            let (id, link, bytes, own) = (
                Identity::new(&net.seeds.get("identity", i, 0)).unwrap(),
                group.links[i],
                net.parties[i].share.as_ref().unwrap().to_bytes(),
                task.clone(),
            );
            std::thread::Builder::new()
                .stack_size(8 << 20)
                .spawn(move || {
                    let (share, record) = (Share::from_bytes(&bytes).unwrap(), own.committee.name());
                    clear_stack();
                    let (m, hello) = join(&id, own, i as u32 + 1, &link, &share, fresh);
                    let (mut m, mut share) = (Some(m), Some(share));
                    back.send(Some(hello)).unwrap();
                    while let Ok(ask) = from.recv() {
                        match ask {
                            Ask::Step(d) => back.send(m.as_mut().unwrap().step(Some(&id), &d).ok()).unwrap(),
                            Ask::Approve => {
                                assert!(m.as_mut().unwrap().approve(&record, b"", b"m"));
                                back.send(None).unwrap()
                            }
                            Ask::DropAndLook(bytes) => {
                                drop((m.take(), share.take()));
                                if !bytes.is_empty() {
                                    leave(&bytes);
                                }
                                back.send(Some(copy_stack())).unwrap()
                            }
                        }
                    }
                })
                .unwrap();
            hs.push(got.recv().unwrap());
            tos.push(to);
            gots.push(got);
        }
        let mut c = Coordinator::new(task.clone(), Book::new(&group.book.record, n, f), &hs).unwrap();
        let step = |c: &mut Coordinator| -> Vec<(u32, Option<Vec<u8>>)> {
            let out = c.outgoing();
            let who: Vec<u32> = out.iter().map(|x| x.0).collect();
            for (p, d) in out {
                tos[p as usize - 1].send(Ask::Step(d)).unwrap();
            }
            who.into_iter().map(|p| (p, gots[p as usize - 1].recv().unwrap())).collect()
        };
        loop {
            let r = step(&mut c);
            if matches!(c.incoming(r), Event::Ready) {
                break;
            }
        }
        step(&mut c);
        for i in 0..n {
            tos[i].send(Ask::Approve).unwrap();
            gots[i].recv().unwrap();
        }
        c.sign(&request(b"", b"m").unwrap(), &[], &[]);
        let e = loop {
            let r = step(&mut c);
            let e = c.incoming(r);
            if !matches!(e, Event::Continue) {
                break e;
            }
        };
        let Event::Signature(sig, _) = e else { continue };
        // Party 1 is honest, and its member and share are dropped. Parties 6 and 7 are corrupt and read their own memory.
        let look = |party: u32, bytes: Vec<u8>| -> Vec<u32> {
            let untouched = bytes.is_empty();
            tos[party as usize - 1].send(Ask::DropAndLook(bytes)).unwrap();
            let stack = gots[party as usize - 1].recv().unwrap().unwrap();
            assert_eq!(wiped(&stack, 16), untouched);
            stack.chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect()
        };
        let dumps = [1, 6, 7].map(|party| look(party, Vec::new()));
        // The transforms of s1, s2 and y = z - c s1, and then the rows themselves.
        let shares: Vec<_> = net.parties.iter().map(|p| p.share.as_ref().unwrap().s1.copy()).collect();
        let key = transformed(&sharing.key, &combine(&weights(&[1, 2, 3], 0), &shares, 1280).0);
        let mut rows: Vec<Poly> = key.0.chunks(256).map(|row| row.try_into().unwrap()).collect();
        let (mut z, mut hint) = ([[0u32; 256]; 7], [[false; 256]; 8]);
        assert!(mldsa::encode::sig_decode(Set::MlDsa65, &sig, &mut z, &mut hint));
        let mut ch = mldsa::sample::challenge(Set::MlDsa65, &sig[..48]);
        ntt(&mut ch);
        for i in 0..5 {
            ntt(&mut z[i]);
            sub_product(&mut z[i], &ch, &rows[i]);
            rows.push(z[i]);
        }
        for i in 0..16 {
            rows.push(rows[i]);
            intt(&mut rows[16 + i]);
        }
        let (rows, w) = (rows.concat(), weights(&[1, 6, 7], 0));
        let pieces: HashSet<_> = rows.chunks(16).collect();
        let count = |dumps: [Vec<u32>; 3]| {
            let value = |o: usize| (0..3).fold(0, |sum, k| add(sum, mul(w[k], dumps[k][o] % Q)));
            let values: Vec<_> = (0..dumps[0].len()).map(value).collect();
            values.windows(16).filter(|piece| pieces.contains(piece)).count()
        };
        let share = |party: u32| {
            let point = |(j, &value)| add(value, mul(party, add(j as u32, mul(party, 3 * j as u32 + 1))));
            rows.iter().enumerate().map(point).flat_map(u32::to_le_bytes).collect()
        };
        return [count(dumps), count([1, 6, 7].map(|party| look(party, share(party))))];
    }
    panic!("no signature");
}

#[test]
fn calls_leave_no_seed_below_their_caller() {
    let body = || {
        let (mut meter, mut net) = (Meter::new(8), Net::new(8, Seeds::Fixed("frames")));
        let (mut group, mut next) = (net.group(&[0, 1, 2, 3], 3, 1), net.group(&[4, 5, 6, 7], 3, 1));
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        net.link(&mut next, sharing.name, group.committee.name());
        let mut task = Net::task(&group, Kind::Reshare, Some(&sharing), 0, 0);
        task.target = Some(next.committee.clone());
        let gift = net.until(&mut meter, &mut group, &task).unwrap().0.gifts().swap_remove(0).1;
        let (old, new, bytes) =
            (&net.parties[0], &net.parties[4], net.parties[0].share.as_ref().unwrap().to_bytes());
        let (link, fresh, purpose) = (&group.links[0], [5; 64], group.committee.purpose().unwrap());
        let (master, record) = (Box::new(net.seeds.get::<64>("identity", 0, 0)), group.committee.name());
        let receive = || gyre::receive(&new.identity, &task, 1, &next.links[0], Held::Nothing, &gift, &fresh);
        let coins = |i: usize, what| {
            let named = digest(gyre::message::OF_IDENTITY, &net.parties[i].identity.public);
            let seed = net.seeds.get::<64>("identity", i, 0)[32..].try_into().unwrap();
            ("coins", sign_coins(&seed, &named, &fresh, &what).to_vec())
        };
        let hedged = hedge_seed(link, &fresh, &task.name());
        let mut seeds = vec![
            ("master seed", master.to_vec()),
            ("link seed", link.to_vec()),
            ("next link seed", next.links[0].to_vec()),
            ("drawn link seed", old.identity.link_seed(&purpose, &[4; 64]).to_vec()),
            ("KEM seed", link_kem_seed(link).to_vec()),
            ("next KEM seed", link_kem_seed(&next.links[0]).to_vec()),
            ("batch seed", batch_seed(link, &fresh, &task.name()).to_vec()),
            ("spare seed", spare_seed(link, &fresh, &task.name()).to_vec()),
            ("hedge seed", hedged.to_vec()),
            ("hedge", hedge(&hedged, 0).to_vec()),
            coins(0, approval_statement(&record, &sharing.key, &request(b"", b"m").unwrap())),
            coins(0, link_statement(&purpose, group.committee.link_key(1))),
            coins(0, record),
            coins(4, receipt_statement(&receive().unwrap().0.sharing.name, &next.committee.name())),
        ];
        let (mut public, mut secret) = (vec![0; gyre::task::ID_BYTES], vec![0; Set::MlDsa87.sk_len()]);
        assert!(mldsa::keygen(Set::MlDsa87, master[..32].try_into().unwrap(), &mut public, &mut secret));
        seeds.push(("identity key", [&secret[32..64], &secret[128..192]].concat()));
        for giver in &group.links {
            seeds.push(("link secret", link_to(giver, next.committee.link_key(1)).unwrap().1.to_vec()));
        }
        // The seeds of which a call leaves an aligned piece of 16 bytes, and whether it has wiped its frames.
        // Moves of a task and a member take up to 70 kB above them.
        let left = |call: &dyn Fn()| {
            clear_stack();
            call();
            let stack = copy_stack();
            let pieces: HashSet<_> = stack.windows(16).collect();
            let found = seeds.iter().filter(|seed| seed.1.chunks(16).any(|piece| pieces.contains(piece)));
            (found.map(|seed| seed.0).collect::<Vec<_>>(), wiped(&stack, 96))
        };
        let own = std::cell::Cell::new(Some(Box::new(task.clone())));
        let second = std::cell::Cell::new(Some(Box::new(task.clone())));
        let (me, share) = (&old.identity, old.share.as_ref().unwrap());
        // All parcels but the first are torn, so the call opens one and refuses before it signs.
        let (mut torn, size) = (gift.clone(), 64 * 4 + ID_SIG_BYTES + parcel_len());
        (1..gift[128] as usize).for_each(|k| torn[gift.len() - 1 - (k - 1) * size] ^= 1);
        let refuse = || gyre::receive(&new.identity, &task, 1, &next.links[0], Held::Nothing, &torn, &fresh);
        let calls: [&dyn Fn(); 13] = [
            &|| {
                drop(
                    below(|| Member::join(me, *own.take().unwrap(), 1, link, Held::Whole(share), &fresh))
                        .unwrap(),
                )
            },
            // A refused join signs nothing, so no later wipe hides its frames.
            &|| {
                let task = second.take().unwrap();
                assert!(below(|| Member::join(me, *task, 1, link, Held::Nothing, &fresh)).is_none())
            },
            &|| drop(below(|| Share::from_bytes(&bytes)).unwrap()),
            // These two calls need little stack, so marks show whether they wipe.
            &|| {
                leave(&vec![1; 128 * 1024]);
                assert!(below(|| Share::from_bytes(&bytes[..bytes.len() - 1])).is_none());
            },
            &|| {
                leave(&vec![1; 128 * 1024]);
                drop(below(|| share.to_bytes()));
            },
            &|| drop(below(receive).unwrap()),
            &|| drop(below(|| me.link_seed(&purpose, &[4; 64]))),
            &|| drop(below(|| Identity::new(&master)).unwrap()),
            &|| drop(below(|| gyre::link_record(me, link, &purpose, &fresh))),
            &|| drop(below(|| gyre::approval(me, &record, &sharing.key, b"", b"m", &fresh)).unwrap()),
            &|| drop(below(|| me.sign(b"host/link", &record, &fresh))),
            &|| assert!(matches!(below(refuse), Err(Abort::TooFew))),
            &|| {
                leave(&vec![1; 128 * 1024]);
                assert!(
                    below(|| gyre::approval(me, &record, &sharing.key, &[0; 256], b"m", &fresh)).is_none()
                );
            },
        ];
        for (k, call) in calls.into_iter().enumerate() {
            assert_eq!(left(call), (Vec::new(), true), "call {k}");
        }
        let all: Vec<u8> = seeds.iter().flat_map(|seed| seed.1.clone()).collect();
        assert_eq!(left(&|| leave(&all)), (seeds.iter().map(|seed| seed.0).collect(), false));
    };
    std::thread::Builder::new().stack_size(8 << 20).spawn(body).unwrap().join().unwrap();
}

/// The steps of party 1, by the kinds of the first message and of the answer (0 for a refusal), and whether each left
/// its stack wiped.
static STEPS: Mutex<BTreeSet<(u8, u8, bool)>> = Mutex::new(BTreeSet::new());

/// The honest step, on a stack of its own.
fn watched(p: &mut Party, delivery: &[u8]) -> Option<Vec<u8>> {
    let (task, party, _) = p.joined.as_ref()?;
    p.act_as(&task.committee.keys[*party as usize - 1].clone());
    let (member, me) = (p.member.as_mut()?, &p.identity);
    let mut look = |delivery: &[u8]| {
        clear_stack();
        let answer = below(|| member.step(Some(me), delivery)).ok();
        let kind = answer.as_ref().map_or(0, |answer| answer[0]);
        STEPS.lock().unwrap().insert((*delivery.get(8)?, kind, wiped(&copy_stack(), 16)));
        answer
    };
    let step = || {
        // A list with a false signature is refused before the member signs, so no later wipe hides its frames.
        if delivery.get(8) == Some(&START) {
            assert!(look(&[&delivery[..delivery.len() - 1], &[255]].concat()).is_none());
        }
        look(delivery)
    };
    let thread = std::thread::Builder::new().stack_size(8 << 20);
    std::thread::scope(|scope| thread.spawn_scoped(scope, step).unwrap().join().unwrap())
}

/// Deals with a false seal for party 1, and goes on faithfully from that dealing.
fn seals_falsely(p: &mut Party, delivery: &[u8]) -> Option<Vec<u8>> {
    let ((task, party, link), kind) = (p.joined.clone()?, *delivery.get(8)?);
    if kind == START {
        p.notes = vec![delivery.to_vec()];
    } else if kind != TEST {
        return None;
    }
    let shape = shape_of(&task, &p.notes[0][9..])?;
    let mut sealed = seals(&shape, &task.committee, party, &[9; 32], &link);
    sealed[SEAL_BYTES - 1] ^= 1;
    let dealing = deal(&shape, party, &[9; 32], &sealed);
    if kind == START {
        let sig = p.identity.sign_any(HEADER, &shape.named(OF_HEADER, party, &dealing.header), &[0; 64]);
        return Some([&[DEAL], &dealing.header[..], &sig, &dealing.parcels].concat());
    }
    let (body, d) = (&delivery[9..], delivery[9] as usize);
    let (mut at, mut keys) = (1 + d + d * (shape.header_len() + ID_SIG_BYTES), Vec::new());
    for dealer in body[1..1 + d].iter().map(|&s| s as u32) {
        let key =
            || unseal_link(&shape, dealer, party, &link, &body[at..], &digest_at(body, at + SEAL_BYTES));
        keys.push(if dealer == party { [0; 32] } else { key()? });
        at += shape.parcel_len(dealer, party);
    }
    p.member.insert(Member::replay(task, party, shape, [9; 32], dealing, keys)).step(None, delivery).ok()
}

#[test]
fn no_step_has_frames_below_its_wipe() {
    for form in [gyre::Form::Short, gyre::Form::Wide] {
        let (mut meter, mut net) = (Meter::new(5), Net::new(5, Seeds::Fixed("depth")));
        net.parties[0].plot = Some(watched);
        // At 3 of 3, party 3 objects to party 1 and sends false tags, so that signatures take their place.
        let mut three = net.group(&[0, 1, 2], 3, 1);
        net.parties[2].cheat = Some(|p, delivery, mut answer| {
            let (mut objection, who) = (vec![OBJECT], &p.joined.as_ref()?.0.committee);
            put_objection(&mut objection, &p.identity, who, 3, 1, &[0; 64]);
            if answer[0] == TAGS || answer[0] == SHARES {
                let len = answer.len();
                answer[len - 64..].fill(0);
            }
            Some(if delivery.get(8) == Some(&TEST) { objection } else { answer })
        });
        net.keygen(&mut meter, &mut three).unwrap();
        net.parties[2].cheat = None;
        // At 3 of 4, party 1 complains of a false sum, and of a false answer to its objection.
        let false_sum: Cheat = |p, delivery, mut answer| {
            if answer[0] == DEAL {
                let (task, party, _) = p.joined.as_ref()?;
                let shape = shape_of(task, &delivery[9..])?;
                let end = 1 + shape.header_len();
                answer[end - 46] ^= 1;
                let sig =
                    p.identity.sign_any(HEADER, &shape.named(OF_HEADER, *party, &answer[1..end]), &[0; 64]);
                answer[end..end + ID_SIG_BYTES].copy_from_slice(&sig);
            }
            Some(answer)
        };
        let false_answer: Cheat = |_, _, mut answer| {
            answer[1] ^= (answer[0] == ANSWER) as u8;
            Some(answer)
        };
        for (cheat, plot) in [(false_sum, None), (false_answer, Some(seals_falsely as Plot))] {
            let mut group = net.group(&[0, 1, 2, 3], 3, 1);
            (net.parties[1].cheat, net.parties[1].plot) = (Some(cheat), plot);
            net.keygen(&mut meter, &mut group).unwrap();
        }
        net.parties[1].cheat = None;
        // Then it objects to party 2, and takes its keys under a spare key from then on.
        let mut group = net.group(&[0, 1, 2, 3], 3, 1);
        group.form = form;
        net.parties[1].plot = Some(seals_falsely);
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        net.parties[1].plot = None;
        **net.parties[1].share.as_mut().unwrap().link = group.links[1];
        // Party 4 complains in one batch, which ends in votes, and misses a round of the next.
        let task = Net::task(&group, Kind::Sign, Some(&sharing), 12, 2);
        net.parties[3].cheat =
            Some(|_, _, answer| Some(if answer[0] == PARTS { vec![COMPLAINT] } else { answer }));
        let mut spoiled = net.open(&mut meter, &group, &task).unwrap();
        net.drive(&mut meter, &mut group.clone(), &mut spoiled);
        net.parties[3].cheat = Some(|_, delivery, answer| (delivery.get(8) != Some(&SUMS)).then_some(answer));
        let mut batch = net.prepare(&mut meter, &mut group, &task).unwrap();
        let approve = |p: &Party| {
            gyre::approval(&p.identity, &group.committee.name(), &sharing.key, b"", b"m", &[1; 64]).unwrap()
        };
        let approvals: Vec<_> = net.parties[..3].iter().map(approve).collect();
        while batch.sign(&request(b"", b"m").unwrap(), &[1, 2, 3], &approvals) {
            net.drive(&mut meter, &mut group, &mut batch);
            net.sign(&mut meter, &mut group, &mut batch, b"m");
        }
        net.parties[3].cheat = None;
        let mut next = net.group(&[1, 2, 3, 4], 3, 1);
        net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap();
    }
    let steps = STEPS.lock().unwrap();
    assert!(steps.iter().all(|step| step.2), "{steps:?}");
    let early = [(START, 0), (START, DEAL), (TEST, PARTS), (TEST, TAGS), (TEST, OBJECT), (TEST, COMPLAINT)];
    let answers = [(OBJECTED, ANSWER), (ANSWERED, PARTS), (ANSWERED, COMPLAINT), (ATTEST, ATTESTED)];
    let rounds = [(SUMS, PARTS), (AGAIN, PARTS), (SUMS, TAGS), (VOTE, TAGS), (VOTED, SEED), (SIGN, TAGS)];
    let late = [(ECHOED, SHARES), (ECHOED, GIVE), (OPENED, SHARES), (OPENED, MASK), (OPENED, DONE)];
    let all = [&early[..], &answers, &rounds, &late].concat();
    assert!(all.iter().all(|step| steps.contains(&(step.0, step.1, true))), "{steps:?}");
}
