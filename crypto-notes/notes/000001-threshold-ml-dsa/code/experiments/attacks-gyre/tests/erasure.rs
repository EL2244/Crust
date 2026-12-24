//! Plays that lose or freeze the key at a move. Committees have 3 of 4 with f = 1 unless a play says otherwise.
//! Strangers are keys that the adversary makes. As in the theorem of proofs/gyre-erasure.md, callers of newcomers
//! approve each task, also one with a false old record. Callers approve an erasure as B.1 asks, but in the plays
//! that name the switch word-to-erase, which the theorem allows. The judge counts what honest holders can do alone.
use attacks_gyre::deal::{PARCEL_HEAD, total};
use attacks_gyre::desk::{Batch, Side, at, values};
use attacks_gyre::ext::{KEM_BYTES, encapsulate};
use attacks_gyre::finish::Key;
use attacks_gyre::hash::{Digest, digest, give_pad, points};
use attacks_gyre::message::*;
use attacks_gyre::newcomer::{parcel_len, receipt_statement};
use attacks_gyre::online::give_statement;
use attacks_gyre::outcome::{dropped, dropped_on, event, line, under};
use attacks_gyre::switch::Switch::*;
use attacks_gyre::task::ID_SIG_BYTES;
use attacks_gyre::wire::{packed, put_parties};
use attacks_gyre::world::{Record, World};
use attacks_gyre::{Coordinator, Event, Kind, Sharing, Task};
use mldsa::ring::{add, mul};

const FILE: &str = "erasure";
const OLD: [usize; 4] = [0, 1, 2, 3];
const NEW: [usize; 4] = [4, 5, 6, 7];
const THIRD: [usize; 4] = [8, 9, 10, 11];
const STRANGERS: [usize; 4] = [12, 13, 14, 15];
/// The bytes of four digests, one for each party of a record.
const DIGESTS: usize = 256;
/// The batch and the view of a move that ran nowhere.
const NOWHERE: [Digest; 2] = [[1; 64], [2; 64]];

/// A key at the first four of sixteen hosts, of which the last four are strangers.
fn keyed(corrupt: &[usize]) -> (World, Record, Sharing) {
    let mut world = World::new(16, corrupt, "erasure").with_strangers(&STRANGERS);
    let mut old = world.record(&OLD, 3, 1);
    let sharing = world.keygen(&mut old).unwrap();
    (world, old, sharing)
}

/// A batch of a move, which all members run by the rules up to the gifts. The coordinator holds these.
struct Move {
    next: Record,
    task: Task,
    batch: Coordinator,
}

impl Move {
    fn to(world: &mut World, old: &Record, from: &Sharing, hosts: &[usize]) -> Move {
        let next = world.next_record(hosts, 3, 1, old, from);
        Move::on(world, old, from, next)
    }

    fn on(world: &mut World, old: &Record, from: &Sharing, next: Record) -> Move {
        let task = old.moving(from, &next);
        let mut processes = world.join_all(old, &task);
        let mut batch = world.open(old, &task, &processes).unwrap();
        let event =
            world.serve(&mut batch, &mut processes, |world, p, delivery| world.step(p, delivery).ok());
        assert!(matches!(event, Event::Gifts));
        Move { next, task, batch }
    }

    fn gifts(&self, party: u32) -> Vec<u8> {
        self.batch.gifts().remove(party as usize - 1).1
    }

    fn take(&self, world: &mut World, party: u32) -> Vec<u8> {
        world.take(&self.next, &self.task, party, &self.gifts(party)).unwrap()
    }

    /// All newcomers store, which gives the proof.
    fn proof(&self, world: &mut World) -> Vec<u8> {
        let receipts: Vec<_> = self.next.committee().parties().iter().map(|&j| self.take(world, j)).collect();
        self.batch.erasure_proof(&receipts).unwrap()
    }

    /// The batch and its view.
    fn head(&self) -> [Digest; 2] {
        [self.batch.shape.session, self.batch.view]
    }
}

/// Shows the proof to all parties of a record under Rule A.
fn rule_a(world: &mut World, record: &Record, task: &Task, proof: &[u8]) {
    record.committee().parties().into_iter().for_each(|party| _ = world.erase(record, party, task, proof));
}

/// The same under Rule B, for a record whose callers have noted this old record.
fn rule_b(world: &mut World, record: &Record, old: &Record, task: &Task, proof: &[u8]) {
    record
        .committee()
        .parties()
        .into_iter()
        .for_each(|j| _ = world.erase_on_approval(record, j, old, task, proof));
}

/// A signature under the key at a point of a record, which is corrupt or is read now.
fn sign(world: &mut World, record: &Record, party: u32, context: &[u8], what: &Digest) -> Vec<u8> {
    world.reach(record, party, "read").0.identity.sign_any(context, what, &[0; 64])
}

/// The receipt of a point for the name that this batch and view make.
fn receipt(world: &mut World, next: &Record, party: u32, head: [Digest; 2], key: &Key) -> Vec<u8> {
    let name = Sharing::made(&head[0], &head[1], key.clone()).name;
    sign(world, next, party, STORED, &receipt_statement(&name, &next.committee().name()))
}

/// The first part of a proof of a move that ran nowhere. A pair holds a giver and the point whose key signs for it.
fn given(world: &mut World, old: &Record, givers: &[(u32, u32)], task: &Task) -> Vec<u8> {
    let what = give_statement(&task.name(), &NOWHERE[0], &NOWHERE[1], &[0; DIGESTS]);
    let mut proof = NOWHERE.concat();
    put_parties(&mut proof, &givers.iter().map(|pair| pair.0).collect::<Vec<_>>());
    for &(_, signer) in givers {
        proof.extend([0; DIGESTS]);
        proof.extend(sign(world, old, signer, GIVEN, &what));
    }
    proof
}

/// The whole proof, in which the keys of all points of the next record acknowledge.
fn made_up(world: &mut World, old: &Record, givers: &[(u32, u32)], task: &Task, next: &Record) -> Vec<u8> {
    let mut proof = given(world, old, givers, task);
    (1..=4).for_each(|j| proof.extend(receipt(world, next, j, NOWHERE, &task.sharing.as_ref().unwrap().key)));
    proof
}

/// Gifts of the share zero for newcomer j from points 1 to 3, each under the signature that the call gives.
fn worthless(
    task: &Task,
    j: u32,
    head: [Digest; 2],
    mut signed: impl FnMut(u32, &Digest) -> Vec<u8>,
) -> Vec<u8> {
    let mut out = head.concat();
    put_parties(&mut out, &[1, 2, 3]);
    for giver in 1..=3 {
        let (ciphertext, secret) =
            encapsulate(task.target.as_ref().unwrap().link_key(j), &[giver as u8; 32]).unwrap();
        let pad = give_pad(&secret, &ciphertext, &head[0], &head[1], giver, j);
        let parcel = [ciphertext, packed(&pad.0)].concat();
        let digests = digest(OF_GIFT, &parcel).repeat(4);
        let signature = signed(giver, &give_statement(&task.name(), &head[0], &head[1], &digests));
        out.extend([digests, signature, parcel].concat());
    }
    out
}

/// The key has moved to a live committee. Strangers pose as the old committee, and prove a move under a higher label,
/// to themselves or to a record of the live holders, who take shares of zero there.
fn strangers_pose(to_the_holders: bool) -> String {
    let (mut world, old, sharing) = keyed(&[]);
    let live = Move::to(&mut world, &old, &sharing, &NEW);
    let proof = live.proof(&mut world);
    rule_a(&mut world, &old, &live.task, &proof);
    let posing = world.record(&STRANGERS, 3, 1);
    let next = world.next_record(if to_the_holders { &NEW } else { &STRANGERS }, 3, 1, &posing, &sharing);
    let task = posing.moving(&sharing, &next);
    let mut proof = given(&mut world, &posing, &[(1, 1), (2, 2)], &task);
    for j in 1..=4 {
        let gifts = worthless(&task, j, NOWHERE, |giver, what| sign(&mut world, &posing, giver, GIVEN, what));
        proof.extend(world.take(&next, &task, j, &gifts).unwrap());
    }
    rule_b(&mut world, &live.next, &old, &task, &proof);
    world.standing(&[&old, &live.next, &next], &sharing.key)
}

/// The true gifts are held back. Newcomers take shares of zero from strangers under the batch and view of the true
/// move, at the true next record or at a second record of the same hosts. Their receipts go into the true proof.
fn worthless_under_the_true_name(second_record: bool) -> String {
    let (mut world, old, sharing) = keyed(&[]);
    let held = Move::to(&mut world, &old, &sharing, &NEW);
    let posing = world.record(&STRANGERS, 3, 1);
    let next = match second_record {
        true => world.record_on_keys(&held.next, sharing.name, posing.committee().name()),
        false => held.next.clone(),
    };
    let task = posing.moving(&sharing, &next);
    let mut receipts = Vec::new();
    for j in 1..=4 {
        let gifts =
            worthless(&task, j, held.head(), |giver, what| sign(&mut world, &posing, giver, GIVEN, what));
        receipts.push(world.take(&next, &task, j, &gifts).unwrap_or(vec![0; ID_SIG_BYTES]));
    }
    rule_a(&mut world, &old, &held.task, &held.batch.erasure_proof(&receipts).unwrap());
    world.standing(&[&old, &next], &sharing.key)
}

#[test]
fn the_old_record() {
    for (name, rule) in [("parent", Parent), ("parent-of-abandoned", ParentOfAbandoned)] {
        let name = |case: &str| format!("{name}, strangers pose, {case}");
        dropped_on(FILE, &name("to themselves, word-to-erase"), &[WordToErase], &[rule], "lost", || {
            strangers_pose(false)
        });
        dropped(FILE, &name("to the holders"), &[rule], "lost", || strangers_pose(true));
        line(FILE, &name("to themselves, approvals of B.1"), &under(&[(rule, 1)], || strangers_pose(false)));
    }
    dropped(FILE, "parent, worthless shares", &[Parent], "lost", || worthless_under_the_true_name(false));
    let second = || worthless_under_the_true_name(true);
    dropped_on(FILE, "receipt-record, one-master", &[OneMaster], &[ReceiptRecord], "lost", second);
    line(FILE, "receipt-record, a master seed for each label", &under(&[(ReceiptRecord, 1)], second));
}

/// Two moves from one name. With a late newcomer, the first is given up and its proof comes last.
fn siblings(late: bool) -> String {
    let (mut world, old, sharing) = keyed(&[]);
    let first = Move::to(&mut world, &old, &sharing, &NEW);
    let mut receipts: Vec<_> = (1..=4 - late as u32).map(|j| first.take(&mut world, j)).collect();
    let second = Move::to(&mut world, &old, &sharing, &THIRD);
    let proof = second.proof(&mut world);
    rule_a(&mut world, &old, &second.task, &proof);
    rule_b(&mut world, &first.next, &old, &second.task, &proof);
    receipts.extend(late.then(|| first.take(&mut world, 4)));
    rule_b(&mut world, &second.next, &old, &first.task, &first.batch.erasure_proof(&receipts).unwrap());
    world.standing(&[&old, &first.next, &second.next], &sharing.key)
}

/// The proof of a move is shown to its own newcomers.
fn its_own_proof() -> String {
    let (mut world, old, sharing) = keyed(&[]);
    let live = Move::to(&mut world, &old, &sharing, &NEW);
    let proof = live.proof(&mut world);
    rule_a(&mut world, &old, &live.task, &proof);
    rule_b(&mut world, &live.next, &old, &live.task, &proof);
    world.standing(&[&old, &live.next], &sharing.key)
}

#[test]
fn the_order_of_labels() {
    dropped(FILE, "label-order, whole siblings", &[LabelOrder], "lost", || siblings(false));
    dropped(FILE, "label-order, late receipts", &[LabelOrder], "lost", || siblings(true));
    dropped(FILE, "equal-labels", &[EqualLabels], "lost", its_own_proof);
}

/// One record of five makes two keys, among parties 1, 2, 5 and among 3, 4, 5, where party 5 is corrupt. Each moves.
fn two_keys() -> String {
    let mut world = World::new(13, &[4], "two keys");
    let old = world.record(&[0, 1, 2, 3, 4], 3, 1);
    let task = old.task(Kind::Keygen, None, 0, 0);
    let mut keys = Vec::new();
    for parties in [[1, 2, 5], [3, 4, 5]] {
        let mut run = parties.map(|i| world.join(&old, &task, i).unwrap());
        let mut batch = world.open(&old, &task, &run).unwrap();
        let event = world.serve(&mut batch, &mut run, |world, p, delivery| world.step(p, delivery).ok());
        let Event::Key(sharing, ..) = event else { panic!("no key") };
        keys.push((sharing, world.own(&old, 5).0.share.take()));
    }
    let mut moves = Vec::new();
    for ((sharing, share), hosts) in keys.into_iter().zip([[5, 6, 7, 8], [9, 10, 11, 12]]) {
        world.own(&old, 5).0.share = share;
        let moved = Move::to(&mut world, &old, &sharing, &hosts);
        let proof = moved.proof(&mut world);
        (1..=4).for_each(|party| _ = world.erase(&old, party, &moved.task, &proof));
        moves.push((moved, proof, sharing));
    }
    rule_b(&mut world, &moves[0].0.next, &old, &moves[1].0.task, &moves[1].1);
    world.standing(&[&old, &moves[0].0.next], &moves[0].2.key)
}

/// A record for a key generation names a sharing and a record of strangers as its source, which its callers note.
fn a_parent_for_a_fresh_key() -> String {
    let mut world = World::new(16, &[], "fresh").with_strangers(&STRANGERS);
    let posing = world.record(&STRANGERS, 3, 1);
    let mut fresh = world.record_from(&OLD, 3, 1, [7; 64], posing.committee().name());
    let Some(made) = world.keygen(&mut fresh) else { return world.outcome("the record is refused") };
    let source = Sharing { key: made.key.clone(), name: [7; 64] };
    let next = world.next_record(&STRANGERS, 3, 1, &posing, &source);
    let task = posing.moving(&source, &next);
    let proof = made_up(&mut world, &posing, &[(1, 1), (2, 2)], &task, &next);
    rule_b(&mut world, &fresh, &posing, &task, &proof);
    world.standing(&[&fresh], &made.key)
}

/// Strangers name the live sharing as their source and sign receipts.
fn no_giver() -> String {
    let (mut world, old, sharing) = keyed(&[]);
    let next = world.next_record(&STRANGERS, 3, 1, &old, &sharing);
    let task = old.moving(&sharing, &next);
    let proof = made_up(&mut world, &old, &[], &task, &next);
    rule_a(&mut world, &old, &task, &proof);
    world.standing(&[&old], &sharing.key)
}

#[test]
fn the_source_and_the_givers() {
    dropped(FILE, "origin", &[Origin], "lost", two_keys);
    dropped(FILE, "zeros", &[Zeros], "lost", a_parent_for_a_fresh_key);
    dropped(FILE, "givers", &[Givers], "lost", no_giver);
}

/// All newcomers acknowledge the first name, and the coordinator hides the receipt of the last. Callers approve a move
/// without it. Two newcomers get the gifts of one batch of this move, or three those of a batch each. The old members
/// get the proof of the first move.
fn stored_next(apart: bool) -> String {
    let (mut world, old, sharing) = keyed(&[]);
    let first = Move::to(&mut world, &old, &sharing, &NEW);
    let proof = first.proof(&mut world);
    let mut second = Move::to(&mut world, &old, &sharing, &[4, 5, 6, 8]);
    for j in 1..=2 + apart as u32 {
        world.take_next(&second.next, &second.task, j, &second.gifts(j), &first.next);
        second = if apart { Move::on(&mut world, &old, &sharing, second.next) } else { second };
    }
    rule_a(&mut world, &old, &first.task, &proof);
    world.standing(&[&old, &first.next, &second.next], &sharing.key)
}

#[test]
fn an_abandoned_name_goes_at_the_next_store() {
    dropped(FILE, "erase-at-store, one batch", &[EraseAtStore], "frozen", || stored_next(false));
    dropped(FILE, "erase-at-store, three batches", &[EraseAtStore], "lost", || stored_next(true));
}

/// Parties 1 and 2 of the old record have not erased. Keys of the corrupt hosts, and that of party 2 if its disk is
/// read, sign a move to strangers. A read leaves the caller of the party honest.
fn old_keys(corrupt: &[usize], read: bool) -> String {
    let (mut world, old, sharing) = keyed(corrupt);
    let live = Move::to(&mut world, &old, &sharing, &NEW);
    let proof = live.proof(&mut world);
    (3..=4).for_each(|party| assert!(world.erase(&old, party, &live.task, &proof)));
    let next = world.next_record(&STRANGERS, 3, 1, &old, &sharing);
    let task = old.moving(&sharing, &next);
    let second = if read || corrupt.len() == 2 { 2 } else { 1 };
    let proof = made_up(&mut world, &old, &[(1, 1), (2, second)], &task, &next);
    rule_b(&mut world, &live.next, &old, &task, &proof);
    world.standing(&[&old, &live.next], &sharing.key)
}

#[test]
fn committees_beyond_their_bound() {
    event(FILE, "P1, two corrupt parties", &[], "lost", |two| {
        old_keys(if two { &[0, 1] } else { &[0] }, false)
    });
    event(FILE, "P1, a read, word-to-erase", &[(WordToErase, 1)], "lost", |read| old_keys(&[0], read));
    dropped(FILE, "word-to-erase, beside a read where the caller stands", &[WordToErase], "lost", || {
        old_keys(&[0], true)
    });
    // The next record holds four strangers, or one beside three honest parties that get no gift.
    event(FILE, "P2, an unfit next record", &[], "lost", |unfit| {
        let (mut world, old, sharing) = keyed(&[]);
        let moved = Move::to(&mut world, &old, &sharing, if unfit { &STRANGERS } else { &[12, 5, 6, 7] });
        let by = |j| if unfit { j } else { 1 };
        let receipts: Vec<_> =
            (1..=4).map(|j| receipt(&mut world, &moved.next, by(j), moved.head(), &sharing.key)).collect();
        rule_a(&mut world, &old, &moved.task, &moved.batch.erasure_proof(&receipts).unwrap());
        world.standing(&[&old, &moved.next], &sharing.key)
    });
}

/// Old party 4 and newcomer 4 are corrupt. The dealer moves each point of party 3 by one, so that the gifts of parties
/// 1, 2 and 3 leave their line by a known error. Each honest newcomer gets the gifts of another pair, and one that
/// fits. There are three pairs, and two newcomers on one pair would still interpolate to the key.
fn points_off_the_line() -> String {
    let (mut world, old, sharing) = keyed(&[3, 7]);
    let next = world.next_record(&NEW, 3, 1, &old, &sharing);
    let task = old.moving(&sharing, &next);
    let mut processes = world.join_all(&old, &task);
    let mut batch = Batch::start(&mut world, &task, &mut processes).unwrap();
    let (shape, true_parcel) = (batch.shape.clone(), batch.parcel(4, 3).to_vec());
    let moved: Vec<_> = values(&true_parcel, PARCEL_HEAD).iter().map(|&v| add(v, 1)).collect();
    let parcel = [&true_parcel[..PARCEL_HEAD], &packed(&moved)].concat();
    let dealing = world.inside(&mut processes[3]).dealing.as_mut().unwrap();
    dealing.header[64 * 2..64 * 3].copy_from_slice(&digest(OF_PARCEL, &parcel));
    let gamma = shape.gamma(4, &dealing.header);
    let sum =
        |to: u32| total(&points(&dealing.links[to as usize - 1], &shape.session, 4, to, shape.len).0, &gamma);
    let header = [&dealing.header[..DIGESTS], &packed(&[sum(1), sum(2)].concat())].concat();
    dealing.header = header.clone();
    let signature = sign(&mut world, &old, 4, HEADER, &shape.named(OF_HEADER, 4, &header));
    batch.deals[3].1 =
        [&[DEAL], &header[..], &signature, batch.parcel(4, 1), batch.parcel(4, 2), &parcel].concat();

    let mut side = Side::test(&mut world, &batch, &[1, 2, 3, 4], &[1, 2, 3], processes);
    side.echo(&mut world);
    side.echo(&mut world);
    let (mut gifts, head, from) =
        (side.replies_of(GIVE), [shape.session, side.view], 1 + DIGESTS + ID_SIG_BYTES);
    let pairs = if gifts.len() == 4 { [[1, 2], [1, 3], [2, 3]] } else { [[1, 2]; 3] };
    // The error is j 4^(c mod 3) at value c of the gift of party 3 to j, by the weights of the extraction.
    let own = &mut gifts.last_mut().unwrap().1;
    for (j, pair) in (1..).zip(pairs) {
        let at_four = at(4, &pair.map(|giver| (giver, vec![(giver == 3) as u32])))[0];
        let parcel = &mut own[from + (j - 1) * parcel_len()..from + j * parcel_len()];
        let fit = |(c, v): (usize, u32)| add(v, mul(at_four, (j as u32) << (2 * (c % 3))));
        let fitted: Vec<_> = values(parcel, KEM_BYTES).into_iter().enumerate().map(fit).collect();
        parcel[KEM_BYTES..].copy_from_slice(&packed(&fitted));
        let named = digest(OF_GIFT, parcel);
        own[1 + 64 * (j - 1)..1 + 64 * j].copy_from_slice(&named);
    }
    let signature = sign(
        &mut world,
        &old,
        4,
        GIVEN,
        &give_statement(&task.name(), &head[0], &head[1], &own[1..1 + DIGESTS]),
    );
    own[1 + DIGESTS..from].copy_from_slice(&signature);
    let of = |giver: u32| &gifts.iter().find(|gift| gift.0 == giver).unwrap().1;
    let mut proof = [&head.concat()[..], &[2, 1, 2], &of(1)[1..from], &of(2)[1..from]].concat();
    for (j, pair) in (1..).zip(pairs) {
        let mut body = [&head.concat()[..], &[3, pair[0] as u8, pair[1] as u8, 4]].concat();
        for gift in [of(pair[0]), of(pair[1]), of(4)] {
            body.extend([&gift[1..from], &gift[from + (j - 1) * parcel_len()..][..parcel_len()]].concat());
        }
        proof.extend(world.take(&next, &task, j as u32, &body).unwrap());
    }
    proof.extend(receipt(&mut world, &next, 4, head, &sharing.key));
    rule_a(&mut world, &old, &task, &proof);
    world.standing(&[&old, &next], &sharing.key)
}

#[test]
fn givers_on_no_common_polynomial() {
    dropped(FILE, "P4, degree-test", &[DegreeTest], "lost", points_off_the_line);
}

#[test]
fn signatures_that_are_made_up() {
    dropped(FILE, "P3, receipts-unsigned", &[ReceiptsUnsigned], "lost", || {
        let (mut world, old, sharing) = keyed(&[]);
        let held = Move::to(&mut world, &old, &sharing, &NEW);
        rule_a(
            &mut world,
            &old,
            &held.task,
            &held.batch.erasure_proof(&vec![vec![0; ID_SIG_BYTES]; 4]).unwrap(),
        );
        world.standing(&[&old, &held.next], &sharing.key)
    });
    dropped(FILE, "P3, gifts-unsigned", &[GiftsUnsigned], "lost", || {
        let (mut world, old, sharing) = keyed(&[]);
        let held = Move::to(&mut world, &old, &sharing, &NEW);
        let gifts = |j| worthless(&held.task, j, held.head(), |_, _| vec![0; ID_SIG_BYTES]);
        let take = |j| world.take(&held.next, &held.task, j, &gifts(j)).unwrap_or(vec![0; ID_SIG_BYTES]);
        let receipts: Vec<_> = (1..=4).map(take).collect();
        rule_a(&mut world, &old, &held.task, &held.batch.erasure_proof(&receipts).unwrap());
        world.standing(&[&old, &held.next], &sharing.key)
    });
}

#[test]
fn hosts_that_break_their_duty() {
    // Newcomers 2 to 4 crash before their writes end.
    dropped(FILE, "P5, receipt-first", &[ReceiptFirst], "lost", || {
        let (mut world, old, sharing) = keyed(&[]);
        let moved = Move::to(&mut world, &old, &sharing, &NEW);
        let mut receipts = vec![moved.take(&mut world, 1)];
        for j in 2..=4 {
            let left = world.take_and_crash(&moved.next, &moved.task, j, &moved.gifts(j));
            receipts.push(left.unwrap_or(vec![0; ID_SIG_BYTES]));
        }
        rule_a(&mut world, &old, &moved.task, &moved.batch.erasure_proof(&receipts).unwrap());
        world.standing(&[&old, &moved.next], &sharing.key)
    });
    // Four batches of one task give four names. Newcomer j decodes the first and the j-th side by side.
    dropped(FILE, "P5, store-race", &[StoreRace], "lost", || {
        let (mut world, old, sharing) = keyed(&[]);
        let first = Move::to(&mut world, &old, &sharing, &NEW);
        let mut receipts = vec![first.take(&mut world, 1)];
        for j in 2..=4 {
            let other = Move::on(&mut world, &old, &sharing, first.next.clone());
            let [left, _] = world.take_two(&first.next, &first.task, j, [&first.gifts(j), &other.gifts(j)]);
            receipts.push(left.unwrap());
        }
        rule_a(&mut world, &old, &first.task, &first.batch.erasure_proof(&receipts).unwrap());
        world.standing(&[&old, &first.next], &sharing.key)
    });
    event(FILE, "P5, restored disks", &[], "lost", |restored| {
        let (mut world, old, sharing) = keyed(&[]);
        let moved = Move::to(&mut world, &old, &sharing, &NEW);
        let images: Vec<_> = (2..=4).map(|j| world.image(&moved.next, j)).collect();
        let proof = moved.proof(&mut world);
        rule_a(&mut world, &old, &moved.task, &proof);
        images.into_iter().filter(|_| restored).for_each(|image| world.restore(image));
        world.standing(&[&old, &moved.next], &sharing.key)
    });
    // Each of three holders also sits at point 4 among strangers, takes a share of zero there under the true name,
    // and is shown a move of that node.
    dropped(FILE, "P5, erase-by-name", &[EraseByName], "lost", || {
        let (mut world, old, sharing) = keyed(&[]);
        let live = Move::to(&mut world, &old, &sharing, &NEW);
        let proof = live.proof(&mut world);
        rule_a(&mut world, &old, &live.task, &proof);
        for host in [4, 5, 6] {
            let posing = world.record(&STRANGERS, 3, 1);
            let beside = world.next_record(&[12, 13, 14, host], 3, 1, &posing, &sharing);
            let task = posing.moving(&sharing, &beside);
            let gifts = worthless(&task, 4, live.head(), |i, what| sign(&mut world, &posing, i, GIVEN, what));
            world.take(&beside, &task, 4, &gifts).unwrap();
            let named = Sharing::made(&live.head()[0], &live.head()[1], sharing.key.clone());
            let last = world.next_record(&STRANGERS, 3, 1, &beside, &named);
            let task = beside.moving(&named, &last);
            let proof = made_up(&mut world, &beside, &[(1, 1), (2, 2)], &task, &last);
            assert!(world.erase_beside(&beside, 4, &task, &proof, &live.next));
        }
        world.standing(&[&old, &live.next], &sharing.key)
    });
}

/// The coordinator holds back the gifts of honest newcomer 4, and offers a committee without it. Host 4 is corrupt.
fn faked_silence() -> String {
    let (mut world, old, sharing) = keyed(&[4]);
    let first = Move::to(&mut world, &old, &sharing, &NEW);
    (1..=3).for_each(|j| _ = first.take(&mut world, j));
    let offered = world.next_record(&NEW[..3], 3, 1, &old, &sharing);
    if !world.callers_take(&offered) {
        return format!("the move is refused: {}", world.standing(&[&old, &first.next], &sharing.key));
    }
    let second = Move::on(&mut world, &old, &sharing, offered);
    let proof = second.proof(&mut world);
    rule_a(&mut world, &old, &second.task, &proof);
    rule_b(&mut world, &first.next, &old, &second.task, &proof);
    world.standing(&[&old, &first.next, &second.next], &sharing.key)
}

#[test]
fn a_committee_shrinks() {
    dropped(FILE, "small-target", &[SmallTarget], "frozen", faked_silence);
}

/// Moves under a lower and a higher label have both given their gifts. The lower one ends, and the old name goes.
fn lower_and_higher() -> (World, Record, Move, Move, Vec<u8>) {
    let (mut world, old, sharing) = keyed(&[]);
    let lower = Move::to(&mut world, &old, &sharing, &NEW);
    let higher = Move::to(&mut world, &old, &sharing, &THIRD);
    let proof = lower.proof(&mut world);
    rule_a(&mut world, &old, &lower.task, &proof);
    (world, old, lower, higher, proof)
}

#[test]
fn a_move_under_a_higher_label() {
    let key = |of: &Move| of.task.sharing.as_ref().unwrap().key.clone();
    // Three newcomers store before their callers give the purpose up, or none. All proofs that exist are shown.
    event(FILE, "higher label, three have stored", &[], "2 of its names", |early| {
        let (mut world, old, lower, higher, proof) = lower_and_higher();
        (1..=3).filter(|_| early).for_each(|j| _ = higher.take(&mut world, j));
        (1..=4).for_each(|j| world.give_up(&higher.next, j));
        assert!(world.take(&higher.next, &higher.task, 4, &higher.gifts(4)).is_err());
        rule_b(&mut world, &higher.next, &old, &lower.task, &proof);
        world.standing(&[&lower.next, &higher.next], &key(&lower))
    });
    // The proof of the higher move comes after the lower name has moved on, or before its move has begun.
    event(FILE, "higher label, the lower name has moved", &[], "2 of its names", |moved| {
        let (mut world, old, lower, higher, _) = lower_and_higher();
        let named = Sharing::made(&lower.head()[0], &lower.head()[1], key(&lower));
        let (child, late) = (world.next_record(&OLD, 3, 1, &lower.next, &named), higher.proof(&mut world));
        if moved {
            let on = Move::on(&mut world, &lower.next, &named, child.clone());
            let proof = on.proof(&mut world);
            rule_a(&mut world, &lower.next, &on.task, &proof);
            rule_b(&mut world, &higher.next, &old, &on.task, &proof);
        }
        rule_b(&mut world, &lower.next, &old, &higher.task, &late);
        rule_b(&mut world, &child, &lower.next, &higher.task, &late);
        assert!(world.join_all(&lower.next, &lower.next.moving(&named, &child)).is_empty());
        world.standing(&[&lower.next, &higher.next, &child], &key(&lower))
    });
    event(FILE, "higher label, erased by command", &[], "lost", |command| {
        let (mut world, old, lower, higher, _) = lower_and_higher();
        let proof = higher.proof(&mut world);
        (1..=4).filter(|_| command).for_each(|j| world.erase_by_command(&higher.next, j));
        rule_b(&mut world, &lower.next, &old, &higher.task, &proof);
        world.standing(&[&lower.next, &higher.next], &key(&lower))
    });
    // Newcomer 1 has stored. The disks of the others are read before or after their seeds are erased.
    event(FILE, "higher label, keys fall before they are erased", &[], "lost", |early| {
        let (mut world, old, lower, higher, _) = lower_and_higher();
        let mut receipts = vec![higher.take(&mut world, 1)];
        for j in 2..=4 {
            if !early {
                world.give_up(&higher.next, j);
            }
            receipts.push(receipt(&mut world, &higher.next, j, higher.head(), &key(&lower)));
        }
        rule_b(&mut world, &lower.next, &old, &higher.task, &higher.batch.erasure_proof(&receipts).unwrap());
        world.standing(&[&lower.next, &higher.next], &key(&lower))
    });
}
