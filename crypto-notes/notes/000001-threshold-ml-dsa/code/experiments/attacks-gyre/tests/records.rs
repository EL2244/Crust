//! Plays on tasks, records, labels, certificates and moves.
mod held;
use attacks_gyre::algebra::{divide, element, key_from_nonce, minus};
use attacks_gyre::desk::{Batch, Side, at};
use attacks_gyre::ext::{KEM_BYTES, kem_key};
use attacks_gyre::field::Shares;
use attacks_gyre::finish::{Key, RESPONSE_VALUES, accepts, signature};
use attacks_gyre::hash::{self, link_kem_seed};
use attacks_gyre::message::*;
use attacks_gyre::newcomer::receipt_statement;
use attacks_gyre::online::{approval_statement, first_accepted, mu_of, request};
use attacks_gyre::outcome::{dropped, dropped_on, line, under};
use attacks_gyre::switch::Switch::{self, *};
use attacks_gyre::transport::{OBJECTION_BYTES, link_record};
use attacks_gyre::world::{NEVER, Process, Record, World};
use attacks_gyre::{Committee, Form, Identity, Kind, Share, Sharing, Task};
use held::*;
use mldsa::ring::{from_signed, mul, multiply_out, ntt, sub};
use mldsa::round::power2round;

const FILE: &str = "records";

/// Some of the rules that a play needs dropped. The play must fail.
fn too_few(name: &str, rules: &[Switch], play: impl Fn() -> String + Sync) {
    let outcome = under(&rules.iter().map(|&rule| (rule, 1)).collect::<Vec<_>>(), &play);
    line(FILE, name, &format!("dropped: {outcome}"));
    assert!(["forgery", "lost", "trusted"].iter().all(|gain| !outcome.starts_with(gain)));
}

/// A key at hosts 0 to 3, at 3 of 4 with f = 1, among n hosts.
fn key(n: usize, corrupt: &[usize], label: &'static str) -> (World, Record, Sharing) {
    let mut world = World::new(n, corrupt, label);
    let mut record = world.record(&[0, 1, 2, 3], 3, 1);
    let sharing = world.keygen(&mut record).unwrap();
    (world, record, sharing)
}

/// The processes of these parties, if none refuses.
fn joined(world: &mut World, record: &Record, task: &Task, parties: &[u32]) -> Option<Vec<Process>> {
    parties.iter().map(|&i| world.join(record, task, i)).collect()
}

/// Parties 1 and 2 also sit in a second committee. Each committee has one corrupt party, at point 4 and at point 3.
/// The task names the second record beside the sharing of the first, and callers approve it and the message. The
/// shares of psi give the share at point 3.
fn other_committee() -> String {
    let (mut world, first, sharing) = key(5, &[3, 4], "other committee");
    let second = world.record(&[0, 1, 4], 3, 1);
    put_share(&mut world, &second, 3, &sharing, vec![0; 1280]);
    let task = second.task(Kind::Sign, Some(&sharing), 1, 1);
    let Some(processes) = joined(&mut world, &second, &task, &[1, 2, 3]) else {
        return world.outcome("honest parties refuse the task");
    };
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    side.lock(&mut world);
    let xi = world.inside(side.process(3)).ready[0].xi.0.clone();
    let (c, psi) = responses(&mut world, &mut side);
    let third = (3, divide(&minus(&at(3, &psi[..2]), &xi), &c, 8));
    let shares = [third, own_share(&mut world, &first, 4)];
    world.judge(&sharing.key, &at(0, &shares))
}

#[test]
fn a_task_under_another_committee() {
    dropped(FILE, "another committee", &[StoredRecord, StoredSeed, ByName], "forgery", other_committee);
    too_few("another committee, the test of the seed kept", &[StoredRecord, ByName], other_committee);
    too_few("another committee, the test of the record kept", &[StoredSeed, ByName], other_committee);
    too_few("another committee, shares found by the pair", &[StoredRecord, StoredSeed], other_committee);
}

fn lowered(task: Task) -> Task {
    Task { committee: Committee { f: 1, ..task.committee.clone() }, ..task }
}

/// The key has f = 2 and two corrupt parties. The task says f = 1, so these two hold the whole nonce.
fn lower_bound() -> String {
    let (mut world, record, sharing) = World::keyed(5, 5, 2, &[4, 5], "lower f");
    let task = lowered(record.task(Kind::Sign, Some(&sharing), 1, 1));
    let Some(processes) = joined(&mut world, &record, &task, &[1, 2, 3, 4, 5]) else {
        return world.outcome("honest parties refuse the task");
    };
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    side.lock(&mut world);
    let xi = [4, 5].map(|i| (i, world.inside(side.process(i)).ready[0].xi.0.clone()));
    let (c, psi) = responses(&mut world, &mut side);
    world.judge(&sharing.key, &key_from_nonce(&at(0, &psi[..3]), &at(0, &xi), &c))
}

/// Both the stored digest and the signatures on link keys cover f.
#[test]
fn a_task_with_a_lower_bound() {
    dropped(FILE, "lower f, signing", &[PurposeF], "forgery", lower_bound);
    dropped(FILE, "lower f, signing, both tests off", &[StoredRecord, LinkSigned], "forgery", lower_bound);
    too_few("lower f, signing, the test of link keys kept", &[StoredRecord], lower_bound);
    too_few("lower f, signing, the test of the record kept", &[LinkSigned], lower_bound);
}

/// The same in a move: the two hold the vector that hides the gifts, and one of them is also a newcomer.
#[test]
fn a_move_with_a_lower_bound() {
    dropped(FILE, "lower f, move", &[PurposeF], "forgery", || {
        let mut world = World::new(7, &[3, 4], "lower f");
        let mut record = world.record(&[0, 1, 2, 3, 4], 5, 2);
        let sharing = world.keygen(&mut record).unwrap();
        let next = world.next_record(&[3, 5, 6], 3, 1, &record, &sharing);
        let task = lowered(record.moving(&sharing, &next));
        let Some(processes) = joined(&mut world, &record, &task, &[1, 2, 3, 4, 5]) else {
            return world.outcome("honest parties refuse the task");
        };
        let mut side = Side::open(&mut world, &task, processes).unwrap();
        let v = [4, 5].map(|i| (i, world.inside(side.process(i)).fresh.0[..1280].to_vec()));
        side.lock(&mut world);
        side.echo(&mut world);
        let points = unwrapped(&side, 1, &world.own(&next, 1).1);
        let shares: Vec<_> = points[..3].iter().map(|(i, point)| (*i, minus(point, &at(*i, &v)))).collect();
        world.judge(&sharing.key, &at(0, &shares))
    });
}

/// No party is corrupt. The task of a move holds the true name and a t with zeros for t0, so the public key stays.
/// The new committee then releases the mask of an attempt that the test under the true t rejects.
#[test]
fn true_shares_move_under_a_false_t() {
    dropped(FILE, "false t in a move", &[StoredT], "true shares", || {
        let (mut world, record, sharing) = key(8, &[], "false t");
        let low: Vec<_> = sharing.key.t().iter().map(|&v| from_signed(power2round(v).1)).collect();
        let key = Key::new(sharing.key.rho(), &minus(sharing.key.t(), &low)).unwrap();
        assert!(key.encoded() == sharing.key.encoded());
        let forged = Sharing { key, name: sharing.name };
        let next = world.next_record(&[4, 5, 6, 7], 3, 1, &record, &forged);
        let task = record.moving(&forged, &next);
        let Some(processes) = joined(&mut world, &record, &task, &[1, 2, 3, 4]) else {
            return world.outcome("honest parties refuse the task");
        };
        let side = give(&mut world, &task, processes).unwrap();
        taken(&mut world, &side, &next);
        let (moved, wrong) = (made(&side), world.with_key(&record, |s1| world.wrong(&next, s1)));
        let task = next.task(Kind::Sign, Some(&moved), 24, 1);
        let processes = world.join_all(&next, &task);
        let mut side = Side::open(&mut world, &task, processes).unwrap();
        side.lock(&mut world);
        side.ask_to_sign(&mut world, b"", b"approved");
        side.echo(&mut world);
        let shown =
            std::iter::from_fn(|| side.finish(&mut world)).find(|shown| shown.mask.is_some()).unwrap();
        // Under the true t the same attempt opens psi' - 16 c t0.
        let (mut truth, challenge) = (shown.responses.clone(), &shown.challenges[0]);
        for i in 0..6 {
            let mut t0 = element(&low, i);
            ntt(&mut t0);
            let shift = multiply_out(&challenge.c, &t0);
            (0..256)
                .for_each(|j| truth[1280 + 256 * i + j] = sub(truth[1280 + 256 * i + j], mul(16, shift[j])));
        }
        world.outcome(match wrong == 0 && !accepts(&sharing.key, challenge, &truth) {
            true => "true shares under a false t, and the mask of an attempt that the true test rejects",
            false => "no such mask",
        })
    });
}

/// The record with a link key of the adversary at one point, under the signature of the true key.
fn swapped(who: &Committee, party: u32, seed: &[u8; 64]) -> Committee {
    let mut who = who.clone();
    who.links[party as usize - 1][..KEM_BYTES].copy_from_slice(&kem_key(&link_kem_seed(seed)));
    who
}

/// Key generation at 3 of 4. Party 3 is corrupt, and the absent party 4 gets a false link key and a false hello.
fn false_member() -> String {
    let mut world = World::new(4, &[2], "false member");
    let (record, seed, stranger) = (world.record(&[0, 1, 2, 3], 3, 1), world.coins(), world.coins());
    let task = record.task(Kind::Keygen, None, 0, 0);
    let task = Task { committee: swapped(&task.committee, 4, &seed), ..task };
    let Some(processes) = joined(&mut world, &record, &task, &[1, 2, 3]) else {
        return world.outcome("honest parties refuse the task");
    };
    let hello = hello(&task, 4, &Identity::new(&stranger).unwrap(), &seed);
    let Some(mut side) = beside(&mut world, &task, processes, (4, &hello), &[]) else {
        return world.outcome("the list is refused");
    };
    let mut held = Held::corrupt(&world, side.process(3));
    held.links.push((4, seed));
    let rho = up_to_t(&mut world, &mut side);
    let (made, certificates) = certify(&mut world, &mut side, &rho, &[1, 2, 3]);
    assert!(world.trusts(&record, &side.batch.task, &made, &certificates, true));
    world.judge(&made.key, &key_of_tape(&side, &held.tape(&side).unwrap()))
}

/// Party 1 sends false masks once, so party 4 objects to it. A later batch lists a false hello of party 4 with this
/// objection, which brings a second point of one honest dealing.
fn false_hello(fault: bool) -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[3], "false hello");
    // Three dealers of four listed parties fill one of two attempts.
    let (task, all) = (record.task(Kind::Sign, Some(&sharing), 2, 1), [1, 2, 3, 4]);
    let mut processes = world.join_all(&record, &task);
    if fault {
        world.plant(&record, 1, FalseMask);
    }
    let batch = Batch::start(&mut world, &task, &mut processes).unwrap();
    let first = Side::test(&mut world, &batch, &all, &all[..3], processes);
    let objection =
        first.replies_of(OBJECT).into_iter().find(|reply| reply.0 == 4).map_or(vec![0], |reply| reply.1);
    assert_eq!(objection.len() - 1, if fault { OBJECTION_BYTES } else { 0 });
    let (spare, stranger) = (world.coins(), world.coins());
    let hello = hello(&task, 4, &Identity::new(&stranger).unwrap(), &spare);
    let processes = joined(&mut world, &record, &task, &[1, 2, 3]).unwrap();
    let Some(mut side) = beside(&mut world, &task, processes, (4, &hello), &objection[1..]) else {
        return world.outcome("the list is refused");
    };
    let mut held = Held::corrupt(&world, side.process(3));
    held.spares.push((4, spare));
    side.lock(&mut world);
    let tape = held.tape_but_one(&side);
    key_from_tape(&mut world, &mut side, tape)
}

/// A move to four newcomers, of which the first is corrupt and the second gets a false link key.
fn false_newcomer() -> String {
    let (mut world, record, sharing) = key(8, &[4], "false newcomer");
    let (next, seed) = (world.next_record(&[4, 5, 6, 7], 3, 1, &record, &sharing), world.coins());
    let task = Task { target: Some(swapped(next.committee(), 2, &seed)), ..record.moving(&sharing, &next) };
    let join = |i| world.join_move(&record, &task, i, &next);
    let Some(processes) = (1..=4).map(join).collect() else {
        return world.outcome("honest parties refuse the task");
    };
    let side = give(&mut world, &task, processes).unwrap();
    let shares = [share_of(&side, 1, &world.own(&next, 1).1), share_of(&side, 2, &seed)];
    world.judge(&sharing.key, &at(0, &shares))
}

#[test]
fn signatures_on_hellos_and_link_keys() {
    dropped(FILE, "false hello and link key", &[HelloSigned, LinkSigned], "forgery", false_member);
    too_few("false hello and link key, the test of hellos kept", &[LinkSigned], false_member);
    too_few("false hello and link key, the test of link keys kept", &[HelloSigned], false_member);
    dropped(FILE, "false link key of a newcomer", &[LinkSigned], "forgery", false_newcomer);
    dropped(FILE, "false hello beside an objection", &[HelloSigned], "forgery", || false_hello(true));
    too_few("false hello with no objection", &[HelloSigned], || false_hello(false));
}

/// The first f' newcomers are corrupt, and interpolate their shares.
#[test]
fn a_resharing_at_a_lower_degree() {
    for f in [1, 2] {
        dropped(FILE, &format!("degree f' - 1, f' = {f}"), &[LowDegree], "forgery", || {
            let hosts: Vec<_> = (4..5 + 2 * f).collect();
            let (mut world, record, sharing) = key(9, &hosts[..f], "low degree");
            let next = world.next_record(&hosts, 2 * f + 1, f, &record, &sharing);
            world.reshare(&record, &sharing, &next).unwrap();
            let shares: Vec<_> = (1..=f as u32).map(|j| own_share(&mut world, &next, j)).collect();
            world.judge(&sharing.key, &at(0, &shares))
        });
    }
}

/// The callers chose seven newcomers with f' = 3. The three corrupt ones sign a record of three under the label.
#[test]
fn a_smaller_record_under_the_true_label() {
    dropped(FILE, "smaller record", &[NotedCounts], "forgery", || {
        let (mut world, record, sharing) = key(11, &[4, 5, 6], "smaller record");
        let next = world.next_record(&[4, 5, 6, 7, 8, 9, 10], 7, 3, &record, &sharing);
        let mut small =
            Committee { f: 1, t: 3, keys: next.committee().keys[..3].to_vec(), ..next.committee().clone() };
        let (purpose, seeds) = (small.purpose().unwrap(), [(); 3].map(|_| world.coins()));
        let entry =
            |j: u32| link_record(&world.own(&next, j).0.identity, &seeds[j as usize - 1], &purpose, &[0; 64]);
        small.links = (1..=3).map(entry).collect();
        let task = Task { target: Some(small), ..record.moving(&sharing, &next) };
        let join = |i| world.join_move(&record, &task, i, &next);
        let Some(processes) = (1..=4).map(join).collect() else {
            return world.outcome("callers refuse the task");
        };
        let side = give(&mut world, &task, processes).unwrap();
        world.judge(&sharing.key, &at(0, &[share_of(&side, 1, &seeds[0]), share_of(&side, 2, &seeds[1])]))
    });
}

/// A corrupt newcomer asks for the highest number that the callers take, and then takes no gift. The callers try again
/// without it, a second later.
#[test]
fn the_highest_number_leaves_no_next_label() {
    dropped(FILE, "highest label", &[LabelClock], "no next label", || {
        let (mut world, record, sharing) = key(9, &[7], "highest label");
        let moved = |world: &mut World, last, numbers: [u64; 2]| {
            let next =
                numbers.iter().find_map(|&n| world.numbered(&[4, 5, 6, last], &record, &sharing, n))?;
            let task = record.moving(&sharing, &next);
            let processes =
                (1..=4).map(|i| world.join_move(&record, &task, i, &next)).collect::<Option<_>>()?;
            let side = give(world, &task, processes)?;
            Some((1..=3 + (last == 8) as u32).all(|j| world.take(&next, &task, j, &gifts(&side, j)).is_ok()))
        };
        let now = world.tick();
        assert!(moved(&mut world, 7, [u64::MAX, now]).unwrap());
        let now = world.tick();
        let again = moved(&mut world, 8, [now, u64::MAX]);
        world.outcome(if again == Some(true) {
            "all newcomers take under the next label"
        } else {
            "no next label"
        })
    });
}

/// A list of three keys under one label, with no link keys yet.
fn listed(keys: [&Vec<u8>; 3]) -> Committee {
    let keys = keys.map(|key| key.clone()).to_vec();
    Committee { f: 1, t: 3, label: [1; 32], origin: [0; 64], parent: [0; 64], keys, links: Vec::new() }
}

/// The corrupt host 2 shows one key to host 0 and another to host 1. If it stays silent, no record forms either, but
/// then the callers know whom they wait for.
#[test]
fn two_keys_use_a_label_up() {
    dropped(FILE, "two keys of one party", &[ComparedPurpose], "used up", || {
        let mut world = World::new(3, &[2], "labels");
        let ids = [(); 2].map(|_| Identity::new(&world.coins()).unwrap());
        let keys = [0, 1].map(|host| world.key_for(host, &[1; 32]));
        let learned = [0, 1].map(|i| listed([&keys[0], &keys[1], &ids[i].public]));
        if !world.compared(&learned) {
            return world.outcome("the comparison fails, and no seed is drawn");
        }
        let given = [0, 1].map(|i| world.entry(i, i as u32 + 1, &learned[i], &learned[i]).unwrap());
        let again = (0..2).any(|i| world.entry(i, i as u32 + 1, &learned[1 - i], &learned[1 - i]).is_some());
        let whole = |k: usize| {
            let own = link_record(&ids[k], &[9; 64], &learned[k].purpose().unwrap(), &[0; 64]);
            Committee { links: [&given[..], &[own]].concat(), ..learned[k].clone() }.valid()
        };
        world.outcome(if again || whole(0) || whole(1) {
            "a valid record"
        } else {
            "used up, seeds under two purposes"
        })
    });
}

/// All three hosts are honest. Strangers hand host 0 a purpose with its label and key beside keys of their own.
#[test]
fn a_second_committee_uses_a_label_up() {
    dropped(FILE, "a second committee under the label", &[NotedPurpose], "used up", || {
        let mut world = World::new(3, &[], "labels");
        let keys = [0, 1, 2].map(|host| world.key_for(host, &[1; 32]));
        let (noted, theirs) = (listed([&keys[0], &keys[1], &keys[2]]), [(); 2].map(|_| world.stranger()));
        world.entry(0, 1, &noted, &listed([&keys[0], &theirs[0].public, &theirs[1].public]));
        let links = (0..3).filter_map(|i| world.entry(i, i as u32 + 1, &noted, &noted)).collect();
        world.outcome(if (Committee { links, ..noted }).valid() { "a valid record" } else { "used up" })
    });
}

/// The key moves to hosts 4 to 7. Strangers move a key with the same rho and t to a record with host 4, whose caller
/// approves, and sign gifts of zero under the batch and view of the true move. Host 4 takes these gifts before or after
/// the true ones. It gives the true record and move, and whether all gifts were stored.
fn worthless(world: &mut World, record: &Record, sharing: &Sharing, early: bool) -> (Record, Side, bool) {
    let next = world.next_record(&[4, 5, 6, 7], 3, 1, record, sharing);
    let task = record.moving(sharing, &next);
    let processes = world.join_all(record, &task);
    let side = give(world, &task, processes).unwrap();
    let (unfit, ids) = strangers(world, [0; 64], [0; 64]);
    let other = world.record_from(&[4, 8, 9], 3, 1, sharing.name, unfit.name());
    let theirs = Task { committee: unfit, target: Some(other.committee().clone()), ..task.clone() };
    let mut stored = true;
    for false_gifts in [early, !early] {
        stored &= match false_gifts {
            true => world.take(&other, &theirs, 1, &planted(&theirs, &side, 1, &ids)).is_ok(),
            false => (1..=4).all(|j| world.take(&next, &task, j, &gifts(&side, j)).is_ok()),
        };
    }
    if stored {
        assert_eq!(world.holders(&other, &made(&side).name), [1]);
    }
    (next, side, stored)
}

fn worthless_in_use() -> String {
    let (mut world, record, sharing) = key(10, &[7], "worthless");
    let (next, side, _) = worthless(&mut world, &record, &sharing, false);
    beside_zero(&mut world, &next, &made(&side), 1, 4, &[1, 2, 3, 4])
}

#[test]
fn a_worthless_share_under_a_live_name() {
    dropped(FILE, "worthless share", &[ByName, StoredRecord, StoredSeed], "forgery", worthless_in_use);
    too_few("worthless share, the tests at a join kept", &[ByName], worthless_in_use);
    let run = |duty| {
        under(&[(NameOnce, duty)], || {
            let (mut world, record, sharing) = key(10, &[], "worthless");
            let (_, _, stored) = worthless(&mut world, &record, &sharing, true);
            world.outcome(if stored { "the true share is stored" } else { "the true share is barred" })
        })
    };
    let (with, without) = (run(1), run(0));
    line(FILE, "worthless share, a name stored once", &format!("with the duty: {with} | without: {without}"));
    assert!(with.contains("barred") && without.contains("stored"));
}

/// One that writes to the store of party 1 and cannot read it puts a share of zeros there, under a digest that fits
/// and a seed of its own. The host passes what it finds under the name.
#[test]
fn a_share_that_is_made_up_without_the_seed() {
    dropped_on(
        FILE,
        "made-up share, on a host that finds it by name",
        &[ByName],
        &[StoredSeed],
        "forgery",
        || {
            let (mut world, record, sharing) = World::keyed(3, 4, 1, &[4], "made up");
            let (committee, s1, link) =
                (record.committee().name(), Shares::zeros(1280), Box::new([9; 64].into()));
            let share = Share { sharing: sharing.clone(), committee, party: 1, form: Form::Short, s1, link };
            let mut store = world.writer(&record, 1, false);
            store.write(0, &share.to_bytes());
            world.load(&store);
            beside_zero(&mut world, &record, &sharing, 1, 4, &[1, 2, 3, 4])
        },
    );
}

/// The coordinator opens links to three parties with the statement of an approval as its challenge.
fn as_approval() -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[], "challenge");
    let (task, body) = (record.task(Kind::Sign, Some(&sharing), 24, 8), request(b"", NEVER).unwrap());
    let challenge = approval_statement(&record.committee().name(), &sharing.key, &body);
    let signed: Vec<_> = (1..=3).flat_map(|i| world.open_link(&record, i, &challenge)).collect();
    let processes = world.join_all(&record, &task);
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    side.lock(&mut world);
    (side.mu, side.view) = (mu_of(&sharing.key, &body), hash::view(&side.view, SIGN, &body));
    if side.send(&mut world, SIGN_APPROVED, |_, _| [&[3, 1, 2, 3], &signed[..], &body].concat()) == 0 {
        return world.outcome("members decline the message");
    }
    side.echo(&mut world);
    let shown = std::iter::from_fn(|| side.finish(&mut world)).find(|shown| shown.mask.is_some()).unwrap();
    let k = first_accepted(&sharing.key, &shown.challenges, &shown.responses);
    let psi = &shown.responses[k * RESPONSE_VALUES..];
    world.judge_signature(
        &sharing.key,
        &signature(&sharing.key, &shown.challenges[k], psi, &shown.mask.unwrap()).unwrap(),
    )
}

/// It drops the gifts of a move, and opens links to the newcomers with the statement of an acknowledgement.
fn as_receipt() -> String {
    let (mut world, record, sharing) = key(8, &[], "challenge");
    let next = world.next_record(&[4, 5, 6, 7], 3, 1, &record, &sharing);
    let task = record.moving(&sharing, &next);
    let processes = world.join_all(&record, &task);
    let side = give(&mut world, &task, processes).unwrap();
    let challenge = receipt_statement(&made(&side).name, &next.committee().name());
    let signed: Vec<_> = (1..=4).map(|j| world.open_link(&next, j, &challenge)).collect();
    (1..=4).for_each(|i| _ = world.erase(&record, i, &task, &proof(&side, &signed)));
    let holders = world.holders(&record, &sharing.name).len() + world.holders(&next, &made(&side).name).len();
    world.outcome(&if holders == 0 {
        "lost, with the gifts dropped".into()
    } else {
        format!("{holders} holders")
    })
}

#[test]
fn a_challenge_under_a_context_of_the_protocol() {
    dropped(FILE, "challenge as approval", &[LinkAsApproval, BareChallenge], "forgery", as_approval);
    too_few("challenge as approval, the hash kept", &[LinkAsApproval], as_approval);
    too_few("challenge as approval, the context kept", &[BareChallenge], as_approval);
    dropped(FILE, "challenge as acknowledgement", &[LinkAsReceipt, BareChallenge], "lost", as_receipt);
    too_few("challenge as acknowledgement, the hash kept", &[LinkAsReceipt], as_receipt);
    too_few("challenge as acknowledgement, the context kept", &[BareChallenge], as_receipt);
}

/// The verifier knows a committee of five with f = 2. Its two cheaters certify a key of their own under a record at
/// f = 1, which lists their keys beside a stranger's, or copies the whole first record with its link keys.
fn second_record(copied: bool) -> String {
    let (mut world, record, _) = World::keyed(5, 5, 2, &[4, 5], "second record");
    let (mut task, key) = (lowered(record.task(Kind::Keygen, None, 0, 0)), own_key(&mut world));
    let mut cheaters = [4, 5].map(|i| (i, world.read_identity(&record, i, "read")));
    if !copied {
        let third = world.stranger();
        task.committee = record_of(&mut world, [&cheaters[0].1, &cheaters[1].1, &third], [0; 64], [0; 64]);
        (cheaters[0].0, cheaters[1].0) = (1, 2);
    }
    world.outcome(trust(world.trusts(&record, &task, &key, &certificates(&task, &key, &cheaters), false)))
}

#[test]
fn two_cheaters_certify_under_a_second_record() {
    dropped(FILE, "second record of three", &[KnownCommittee], "trusted", || second_record(false));
    let name = "copied record, link keys not tested";
    dropped_on(FILE, name, &[LinkSigned], &[KnownCommittee], "trusted", || second_record(true));
    too_few("copied record, link keys tested", &[KnownCommittee], || second_record(true));
}

/// Two key generations run to their last message. Half of the honest members get it from each, beside one cheater or f.
#[test]
fn two_keys_of_one_record() {
    for (t, n, f, c) in [
        (3, 3, 1, 1),
        (3, 4, 1, 1),
        (5, 5, 2, 1),
        (5, 5, 2, 2),
        (5, 7, 2, 1),
        (5, 7, 2, 2),
        (7, 7, 3, 1),
        (7, 7, 3, 3),
    ] {
        dropped(
            FILE,
            &format!("two keys, {t} of {n}, f = {f}, cheaters {c}"),
            &[SmallCount],
            "trusted: 2",
            || {
                let mut world = World::new(n, &(n - c..n).collect::<Vec<_>>(), "two keys");
                let record = world.record(&(0..n).collect::<Vec<_>>(), t, f);
                let (task, honest) = (record.task(Kind::Keygen, None, 0, 0), (n - c) as u32);
                let cheaters: Vec<_> =
                    (honest + 1..=n as u32).map(|i| (i, world.read_identity(&record, i, "read"))).collect();
                let runs = [(); 2].map(|_| {
                    let processes = world.join_all(&record, &task);
                    let mut side = Side::open(&mut world, &task, processes).unwrap();
                    (up_to_t(&mut world, &mut side), side)
                });
                let mut trusted = 0;
                for (half, (rho, mut side)) in runs.into_iter().enumerate() {
                    let to: Vec<_> = (1..=honest).filter(|i| *i as usize % 2 == half).collect();
                    let (made, mut by) = certify(&mut world, &mut side, &rho, &to);
                    by.extend(certificates(&task, &made, &cheaters));
                    trusted += world.trusts(&record, &task, &made, &by, true) as usize;
                }
                world.outcome(&format!("trusted: {trusted} of 2 keys"))
            },
        );
    }
}
