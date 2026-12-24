//! A dishonest coordinator, in some tests beside a corrupt party. Each refusal has a twin that passes.
#[path = "../examples/support/net.rs"]
mod net;
use gyre::Held;
use gyre::coordinator::{Coordinator, Event};
use gyre::deal::Shape;
use gyre::finish::Key;
use gyre::hash::digest;
use gyre::links::{Request, Topic};
use gyre::member::{HELLO_HEAD, Member, shape_of};
use gyre::message::*;
use gyre::newcomer::{may_erase, parcel_len, receive};
use gyre::online::{approval, approval_statement, request};
use gyre::task::{ID_SIG_BYTES, Kind, Share, Sharing, Task, certified};
use gyre::transport::{SEAL_BYTES, link_record, put_objection};
use gyre::wire::{packed, packed_len, unpack};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring::add;
use net::{Group, Net};

type Answer = Result<Vec<u8>, Abort>;

/// A member that lacks valid tags, or declines a message, answers LACK. The tests read that as TooFew.
fn read(answer: Answer) -> Answer {
    answer.and_then(|bytes| if bytes[0] == LACK { Err(Abort::TooFew) } else { Ok(bytes) })
}

fn frame(number: u32, kind: u8, body: &[u8]) -> Vec<u8> {
    [&number.to_le_bytes()[..], &(body.len() as u32 + 1).to_le_bytes(), &[kind], body].concat()
}

fn number(delivery: &[u8]) -> u32 {
    u32::from_le_bytes(delivery[..4].try_into().unwrap())
}

/// Gives the sharing a key whose seed or vector differs in these bits of the first place.
fn rekey(sharing: &mut Sharing, seed: u8, vector: u32) {
    let (mut rho, mut t) = (*sharing.key.rho(), sharing.key.t().to_vec());
    (rho[0], t[0]) = (rho[0] ^ seed, t[0] ^ vector);
    sharing.key = Key::new(&rho, &t).unwrap();
}

/// A batch at 3 of 4 under the test's hand. Party 4 runs twice on the same fresh bytes, as a corrupt party can.
struct Lab {
    net: Net,
    group: Group,
    sharing: Option<Sharing>,
    coordinator: Coordinator,
    double: Member,
}

impl Lab {
    fn new(kind: Kind, attempts: usize, label: &'static str) -> Lab {
        let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed(label)));
        let mut group = net.group(&[0, 1, 2, 3], 3, 1);
        let sharing = (kind == Kind::Sign).then(|| net.keygen(&mut meter, &mut group).unwrap());
        Lab::on(meter, net, group, kind, sharing, attempts)
    }

    fn on(
        mut meter: Meter,
        mut net: Net,
        group: Group,
        kind: Kind,
        sharing: Option<Sharing>,
        attempts: usize,
    ) -> Lab {
        let task = Net::task(&group, kind, sharing.as_ref(), attempts, (kind == Kind::Sign) as usize);
        let coordinator = net.open(&mut meter, &group, &task).unwrap();
        let (last, fresh) = (&net.parties[3], net.seeds.get("join", 3, net.batches));
        let double =
            Member::join(&last.identity, task, 4, &group.links[3], last.under(&group.links[3]), &fresh)
                .unwrap()
                .0;
        Lab { net, group, sharing, coordinator, double }
    }

    fn ask(&mut self, party: u32, delivery: &[u8]) -> Answer {
        read(self.net.parties[party as usize - 1].step(delivery))
    }

    fn ask_double(&mut self, delivery: &[u8]) -> Answer {
        read(self.double.step(Some(&self.net.parties[3].identity), delivery))
    }

    /// The next deliveries, by number less one.
    fn next(&self) -> Vec<Vec<u8>> {
        self.coordinator.outgoing().into_iter().map(|pair| pair.1).collect()
    }

    /// One honest round. It gives the answers too.
    fn round(&mut self) -> (Event, Vec<Vec<u8>>) {
        let deliveries = self.next();
        let _ = self.ask_double(&deliveries[3]);
        let answers: Vec<_> = (1..=4).map(|s| self.ask(s, &deliveries[s as usize - 1]).unwrap()).collect();
        (self.coordinator.incoming((1..=4).zip(answers.iter().cloned().map(Some)).collect()), answers)
    }

    /// Honest rounds until a message of this kind is next, after skipping some. It gives the last answers.
    fn until(&mut self, kind: u8, mut skip: usize) -> Vec<Vec<u8>> {
        let mut answers = Vec::new();
        loop {
            if self.next()[0][8] == kind {
                if skip == 0 {
                    return answers;
                }
                skip -= 1;
            }
            answers = self.round().1;
        }
    }

    /// A signing batch that all have locked, with the number of the next message.
    fn locked(attempts: usize, label: &'static str) -> (Lab, u32) {
        let mut lab = Lab::new(Kind::Sign, attempts, label);
        lab.until(OPENED, 0);
        let deliveries = lab.next();
        for party in 1..=4 {
            assert_eq!(lab.ask(party, &deliveries[party as usize - 1]), Ok(vec![DONE]));
        }
        lab.ask_double(&deliveries[3]).unwrap();
        (lab, number(&deliveries[0]) + 1)
    }

    fn approve(&mut self, party: usize, message: &[u8]) {
        self.net.parties[party - 1].member.as_mut().unwrap().approve(
            &self.group.committee.name(),
            b"",
            message,
        );
    }
}

/// The tag for a receiver in an answer that ends with three tags.
fn tag(answer: &[u8], sender: u32, receiver: u32) -> &[u8] {
    let place = receiver as usize - 1 - (receiver > sender) as usize;
    &answer[answer.len() - 96 + 32 * place..][..32]
}

/// A list of tags for a receiver, from pairs of sender and answer.
fn tags(receiver: u32, from: &[(u32, &Vec<u8>)]) -> Vec<u8> {
    let mut out = vec![from.len() as u8];
    out.extend(from.iter().map(|pair| pair.0 as u8));
    out.extend(from.iter().flat_map(|pair| tag(pair.1, pair.0, receiver).to_vec()));
    out
}

#[test]
fn lists_of_hellos() {
    let mut net = Net::new(5, Seeds::Fixed("lists"));
    let group = net.group(&[0, 1, 2, 3, 4], 3, 1);
    let second = net.group(&[0, 1, 2, 3, 4], 3, 1).committee;
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    let mut other = task.clone();
    other.at_once = 1;
    let join = |task: &Task, s: usize, fresh| {
        Member::join(
            &net.parties[s - 1].identity,
            task.clone(),
            s as u32,
            &group.links[s - 1],
            Held::Nothing,
            &[fresh; 64],
        )
        .unwrap()
    };
    let start = |list: &[(u8, Vec<u8>)]| {
        let body = [
            vec![list.len() as u8],
            list.iter().map(|p| p.0).collect(),
            list.iter().flat_map(|p| p.1.clone()).collect(),
        ];
        join(&task, 1, 0).0.step(Some(&net.parties[0].identity), &frame(0, START, &body.concat()))
    };
    let hello = |s: u8| (s, join(&task, s as usize, 0).1);
    let good = start(&[hello(1), hello(2), hello(5)]).unwrap();
    assert!(start(&[hello(1), hello(2), hello(3), hello(4)]).is_ok());
    for bad in [
        vec![hello(1), hello(2)],
        vec![hello(1), hello(2), hello(3), hello(4), hello(5)],
        vec![hello(2), hello(3), hello(4)],
        vec![hello(2), hello(1), hello(3)],
        vec![hello(1), hello(2), hello(2)],
        vec![hello(1), hello(2), (3, hello(4).1)],
        vec![hello(1), hello(2), (3, join(&other, 3, 0).1)],
        vec![(1, join(&task, 1, 7).1), hello(2), hello(3)],
    ] {
        assert_eq!(start(&bad), Err(Abort::Malformed));
    }
    // A signed hello must hold a key of ML-KEM.
    for fits in [true, false] {
        let mut head = hello(5).1[..HELLO_HEAD].to_vec();
        head[64..66].iter_mut().filter(|_| !fits).for_each(|byte| *byte = 255);
        let what = digest(OF_HELLO, &[&task.name()[..], &[5], &head].concat());
        head.extend(net.parties[4].identity.sign_any(HELLO, &what, &[0; 64]));
        assert_eq!(start(&[hello(1), hello(2), (5, head)]).is_ok(), fits);
    }
    // Objections follow the hellos. They must hold, rise and lie among the listed parties.
    let objection = |signer: usize, by, against| {
        let mut out = Vec::new();
        put_objection(&mut out, &net.parties[signer - 1].identity, &group.committee, by, against, &[0; 64]);
        out
    };
    let with = |tail: Vec<u8>| start(&[hello(1), hello(2), (5, [hello(5).1, tail].concat())]);
    assert_ne!(with([objection(2, 2, 1), objection(5, 5, 1)].concat()).unwrap()[1..], good[1..]);
    // The batch's name covers an objection among others too.
    let list = [&[3, 1, 2, 5][..], &hello(1).1, &hello(2).1, &hello(5).1].concat();
    let name = |tail: &[u8]| shape_of(&task, &[&list[..], tail].concat()).unwrap().session;
    assert!(name(&[]) != name(&objection(5, 5, 2)) && name(&objection(5, 5, 2)) != name(&objection(2, 2, 5)));
    let (mut moved, mut foreign) = (objection(5, 5, 1), Vec::new());
    moved[1] = 2;
    put_objection(&mut foreign, &net.parties[4].identity, &second, 5, 1, &[0; 64]);
    for bad in [
        moved,
        foreign,
        objection(5, 5, 3),
        objection(5, 2, 1),
        objection(3, 3, 1),
        objection(2, 2, 2),
        [objection(5, 5, 1), objection(2, 2, 1)].concat(),
        [objection(5, 5, 1), objection(5, 5, 1)].concat(),
        vec![0],
    ] {
        assert_eq!(with(bad), Err(Abort::Malformed));
    }
    // An old hello of another party is valid, and names another batch. So repeated fresh bytes give another dealing.
    let replayed = start(&[hello(1), hello(2), (5, join(&task, 5, 7).1)]).unwrap();
    assert!(replayed[1..65] == good[1..65] && replayed[65..129] != good[65..129]);
    assert_eq!(start(&[hello(1), hello(2), hello(5)]).unwrap(), good);
}

#[test]
fn joining_needs_the_named_share_and_the_record() {
    let mut lab = Lab::new(Kind::Sign, 1, "join");
    let task = Net::task(&lab.group, Kind::Sign, lab.sharing.as_ref(), 1, 1);
    let join = |lab: &Lab, task: &Task, id: usize, number, link: usize, share: Option<usize>| {
        let share = share.map_or(Held::Nothing, |i| Held::Whole(lab.net.parties[i].share.as_ref().unwrap()));
        Member::join(
            &lab.net.parties[id].identity,
            task.clone(),
            number,
            &lab.group.links[link],
            share,
            &[0; 64],
        )
        .is_some()
    };
    assert!(join(&lab, &task, 0, 1, 0, Some(0)));
    for (number, link, share) in
        [(1, 0, None), (1, 0, Some(1)), (2, 1, Some(1)), (1, 1, Some(0)), (0, 0, Some(0)), (5, 0, Some(0))]
    {
        assert!(!join(&lab, &task, 0, number, link, share));
    }
    // The share names the party's own number.
    lab.net.parties[0].share.as_mut().unwrap().party = 2;
    assert!(!join(&lab, &task, 0, 1, 0, Some(0)));
    lab.net.parties[0].share.as_mut().unwrap().party = 1;
    let changes: [fn(&mut Task); 15] = [
        |t| t.committee.label[0] ^= 1,
        |t| t.form = gyre::Form::Wide,
        |t| t.sharing.as_mut().unwrap().name[0] ^= 1,
        |t| rekey(t.sharing.as_mut().unwrap(), 0, 1),
        |t| rekey(t.sharing.as_mut().unwrap(), 1, 0),
        |t| t.committee.t = 4,
        |t| t.committee.f = 2,
        |t| t.committee.origin[0] ^= 1,
        |t| t.committee.parent[0] ^= 1,
        |t| t.committee.keys[3] = t.committee.keys[2].clone(),
        |t| t.committee.links[3] = t.committee.links[2].clone(),
        |t| t.committee.links.truncate(3),
        |t| t.attempts = 65,
        |t| t.at_once = 0,
        |t| t.kind = Kind::Reshare,
    ];
    for change in changes {
        let mut changed = task.clone();
        change(&mut changed);
        assert!(!join(&lab, &changed, 0, 1, 0, Some(0)));
    }
    // A link seed that holds a share makes no second key, and a fresh record does.
    let again = Net::task(&lab.group, Kind::Keygen, None, 0, 0);
    assert!(!join(&lab, &again, 0, 1, 0, Some(0)) && join(&lab, &again, 0, 1, 0, None));
    assert!(!join(&lab, &again, 0, 1, 1, None), "a seed off the record joins");
    lab.group = lab.net.group(&[0, 1, 2, 3], 3, 1);
    assert!(join(&lab, &Net::task(&lab.group, Kind::Keygen, None, 0, 0), 0, 1, 0, None));
    // A valid task under another label, T, f or N does not fit the stored share. The cases on T and f keep the label
    // and the fresh bytes of the first.
    let mut net = Net::new(7, Seeds::Fixed("join"));
    let mut share = Share::from_bytes(&lab.net.parties[0].share.as_ref().unwrap().to_bytes()).unwrap();
    for (k, (t, f, n)) in [(5, 1, 7), (5, 1, 7), (6, 1, 7), (5, 2, 7), (5, 1, 6)].into_iter().enumerate() {
        net.records = (k == 1) as u64;
        let group = net.group(&(0..n).collect::<Vec<_>>(), t, f);
        if k == 0 {
            share.committee = group.committee.name();
        }
        **share.link = group.links[0];
        let changed = Task { committee: group.committee, ..task.clone() };
        let joined = Member::join(
            &net.parties[0].identity,
            changed.clone(),
            1,
            &group.links[0],
            Held::Whole(&share),
            &[0; 64],
        );
        assert!(changed.valid() && joined.is_some() == (k == 0));
    }
}

#[test]
fn only_stated_statements_are_attested() {
    let mut lab = Lab::new(Kind::Keygen, 0, "attest");
    let ask = |lab: &mut Lab, statement: &[u8]| lab.ask(1, &frame(u32::MAX, ATTEST, statement));
    let start = lab.next().swap_remove(0);
    let session = shape_of(&lab.net.parties[0].joined.as_ref().unwrap().0, &start[9..]).unwrap().session;
    let vote = Topic { kind: ON_VOTE, session, view: [0; 64] }.on(&[0; 64]);
    lab.until(SUMS, 1);
    assert_eq!(ask(&mut lab, &vote), Err(Abort::OutOfTurn));
    let at = number(&lab.next()[0]);
    let votes: Vec<_> = (1..=3).map(|s| lab.ask(s, &frame(at, VOTE, &[])).unwrap()).collect();
    assert_eq!(ask(&mut lab, &[0; 64]), Err(Abort::OutOfTurn));
    assert_eq!(ask(&mut lab, &vote[1..]), Err(Abort::Malformed));
    assert_eq!(lab.ask(1, &frame(u32::MAX, VOTE, &vote)), Err(Abort::Malformed));
    assert_eq!(lab.ask(1, &[0; 5]), Err(Abort::Malformed));
    let one = ask(&mut lab, &vote).unwrap();
    let two = lab.ask(2, &frame(u32::MAX, ATTEST, &vote)).unwrap();
    assert!(one[0] == ATTESTED && votes[0][0] == TAGS);
    // A second request meets other coins.
    assert_ne!(ask(&mut lab, &vote).unwrap(), one);
    // Signatures count as tags do: once for each other member, on this statement alone.
    let approval = lab.net.parties[1].identity.sign_any(APPROVAL, &vote, &[0; 64]);
    for bad in [
        [&[1, 1][..], &one[1..]].concat(),
        [&[2, 1, 2][..], &two[1..], &one[1..]].concat(),
        [&[2, 1, 2][..], &one[1..], &approval].concat(),
    ] {
        assert_eq!(lab.ask(3, &frame(at + 1, VOTED, &bad)), Err(Abort::TooFew));
    }
    assert_eq!(
        lab.ask(1, &frame(at + 1, VOTED, &[&[2, 1, 2][..], &one[1..], &two[1..]].concat())),
        Err(Abort::TooFew)
    );
    assert_eq!(
        lab.ask(3, &frame(at + 1, VOTED, &[&[2, 1, 2][..], &one[1..], &two[1..]].concat())).unwrap()[0],
        SEED
    );
}

#[test]
fn altered_dealings_are_refused_and_change_nothing() {
    let mut lab = Lab::new(Kind::Keygen, 0, "test step");
    lab.until(TEST, 0);
    let good = lab.next().swap_remove(0);
    let header = (good.len() - 9, 64 * 4 + packed_len(32) + ID_SIG_BYTES);
    // A digest in its own header, its own signature, another's sum, a ciphertext, an item and the request.
    let parcels = 9 + 5 + 4 * header.1;
    for at in [
        14 + 70,
        14 + header.1 - 1,
        14 + 2 * header.1 - ID_SIG_BYTES - 2,
        parcels,
        parcels + 2000,
        good.len() - 1,
    ] {
        let mut bad = good.clone();
        bad[at] ^= 1;
        assert_eq!(lab.ask(1, &bad), Err(Abort::Malformed), "{at}");
    }
    assert_eq!(lab.ask(1, &good[..good.len() - 1]), Err(Abort::Malformed));
    assert_eq!(lab.ask(1, &frame(1, VOTE, &[])), Err(Abort::OutOfTurn));
    assert_eq!(lab.ask(1, &frame(2, TEST, &good[9..])), Err(Abort::Malformed));
    assert_eq!(lab.ask(1, &good).unwrap()[0], PARTS);
}

/// The sum of the parts of block 1 under an active list of three.
fn block_sum(lab: &mut Lab, at: u32, active: [u32; 3], n: usize) -> Vec<u32> {
    let mut body = Vec::new();
    Request { active: active.to_vec(), blocks: vec![1] }.put(&mut body);
    let parts = active.map(|s| unpack(&lab.ask(s, &frame(at, AGAIN, &body)).unwrap(), 1, n / 4).unwrap());
    (0..n / 4).map(|v| add(parts[0][v], add(parts[1][v], parts[2][v]))).collect()
}

#[test]
fn reruns_agree_on_one_view_and_show_noise_on_two() {
    for split in [false, true] {
        let mut lab = Lab::new(Kind::Keygen, 0, "views");
        lab.until(SUMS, 0);
        let deliveries = lab.next();
        let at = number(&deliveries[0]);
        for party in 1..=4 {
            let mut delivery = deliveries[party as usize - 1].clone();
            // The top bit of the last masked square but one of round 1, as party 1 sees it.
            let place = delivery.len() - 13;
            delivery[place] ^= (split && party == 1) as u8;
            lab.ask(party, &delivery).unwrap();
        }
        let with = block_sum(&mut lab, at + 1, [1, 2, 3], 5640);
        lab.ask(4, &frame(at + 1, AGAIN, &[3, 1, 2, 3, 0])).unwrap();
        let without = block_sum(&mut lab, at + 2, [2, 3, 4], 5640);
        let equal = with.iter().zip(&without).filter(|(a, b)| a == b).count();
        assert!(if split { equal < 2 } else { equal == 1410 }, "{equal}");
    }
}

#[test]
fn sums_are_taken_once_and_no_round_returns() {
    let mut lab = Lab::new(Kind::Keygen, 0, "once");
    let first = lab.until(SUMS, 0).swap_remove(0);
    let sums = lab.next().swap_remove(0);
    let (at, request) = (number(&sums), &sums[sums.len() - 10..]);
    assert_eq!(lab.ask(1, &frame(at, AGAIN, request)).unwrap(), first);
    let second = lab.ask(1, &frame(at + 1, SUMS, &sums[9..])).unwrap();
    assert_eq!(lab.ask(1, &frame(at + 1, SUMS, &sums[9..])), Err(Abort::OutOfTurn));
    assert_eq!(lab.ask(1, &frame(at + 2, SUMS, &sums[9..])), Err(Abort::Malformed));
    assert_eq!(lab.ask(1, &frame(at + 2, AGAIN, request)).unwrap(), second);
    for bad in [&[2, 1, 2, 1, 1][..], &[3, 1, 2, 5, 1, 1], &[3, 1, 2, 3, 1, 5], &[3, 1, 2, 3, 1, 1, 0]] {
        assert_eq!(lab.ask(1, &frame(at + 3, AGAIN, bad)), Err(Abort::Malformed));
    }
    assert_eq!(lab.ask(1, &[]).unwrap(), [&[SEEN][..], &(at + 3).to_le_bytes()].concat());
}

#[test]
fn a_party_on_another_view_shows_no_end() {
    for split in [false, true] {
        let mut lab = Lab::new(Kind::Keygen, 0, "last view");
        lab.until(SUMS, 6);
        let mut deliveries = lab.next();
        deliveries[0][9] ^= split as u8;
        let echo: Vec<_> = (1..=4).map(|s| lab.ask(s, &deliveries[s as usize - 1]).unwrap()).collect();
        let body = tags(1, &[(2, &echo[1]), (3, &echo[2]), (4, &echo[3])]);
        let answer = lab.ask(1, &frame(number(&deliveries[0]) + 1, ECHOED, &body));
        assert_eq!(answer.map(|a| a[0]), if split { Err(Abort::TooFew) } else { Ok(SHARES) });
    }
}

#[test]
fn tags_count_in_one_place_alone() {
    let mut other = Lab::new(Kind::Keygen, 0, "another batch");
    let foreign = other.until(ECHOED, 0);
    let mut lab = Lab::new(Kind::Keygen, 0, "tags");
    let echo = lab.until(ECHOED, 0);
    let at = number(&lab.next()[0]);
    let reflected = [&[2, 2, 3][..], tag(&echo[0], 1, 2), tag(&echo[0], 1, 3)].concat();
    let for_another = [&[2, 2, 3][..], tag(&echo[1], 2, 4), tag(&echo[2], 3, 4)].concat();
    let own = [&[2, 1, 2][..], tag(&echo[0], 1, 2), tag(&echo[1], 2, 1)].concat();
    let twice = [&[2, 2, 2][..], tag(&echo[1], 2, 1), tag(&echo[1], 2, 1)].concat();
    let few = tags(1, &[(2, &echo[1])]);
    for bad in [reflected, for_another, own, twice, few, tags(1, &[(2, &foreign[1]), (3, &foreign[2])])] {
        assert_eq!(lab.ask(1, &frame(at, ECHOED, &bad)), Err(Abort::TooFew));
    }
    let old = tags(1, &[(2, &echo[1]), (3, &echo[2])]);
    lab.round();
    let uses = lab.until(ECHOED, 0);
    let at = number(&lab.next()[0]);
    assert_eq!(lab.ask(1, &frame(at, ECHOED, &old)), Err(Abort::TooFew));
    assert_eq!(lab.ask(1, &frame(at, ECHOED, &tags(1, &[(2, &uses[1]), (3, &uses[2])]))).unwrap()[0], SHARES);
}

#[test]
fn a_batch_is_never_both_used_and_disclosed() {
    for lockers in 0..4u32 {
        let mut lab = Lab::new(Kind::Keygen, 0, "both");
        lab.until(OPENED, 0);
        let ends = lab.next();
        let at = number(&ends[0]);
        let vote = frame(at, VOTE, &[]);
        // The first parties lock and echo, the other honest parties vote, and party 4 does both.
        let mut said: Vec<_> = (1..=3)
            .map(|s| lab.ask(s, if s <= lockers { &ends[s as usize - 1] } else { &vote }).unwrap())
            .collect();
        let (echo, voted) = (lab.ask(4, &ends[3]).unwrap(), lab.ask_double(&vote).unwrap());
        for party in 1..=3 {
            let locked = party <= lockers;
            said.push(if locked { echo.clone() } else { voted.clone() });
            let from: Vec<_> = (1..=4).filter(|&s| s != party).map(|s| (s, &said[s as usize - 1])).collect();
            let body = tags(party, &from);
            said.pop();
            let other = if locked {
                frame(at + 1, VOTE, &[])
            } else {
                frame(at + 1, OPENED, &ends[party as usize - 1][9..])
            };
            assert_eq!(lab.ask(party, &other), Err(Abort::OutOfTurn));
            let answer =
                lab.ask(party, &frame(at + 1, if locked { ECHOED } else { VOTED }, &body)).map(|a| a[0]);
            let expected = match (locked, lockers >= 2) {
                (true, true) => Ok(SHARES),
                (false, false) => Ok(SEED),
                _ => Err(Abort::TooFew),
            };
            assert_eq!(answer, expected, "{lockers} lock, party {party}");
        }
    }
}

#[test]
fn an_attempt_meets_one_message() {
    let (mut lab, at) = Lab::locked(1, "messages");
    let (one, two) =
        (frame(at, SIGN, &request(b"", b"one").unwrap()), frame(at, SIGN, &request(b"", b"two").unwrap()));
    assert_eq!(lab.ask(1, &one), Err(Abort::TooFew));
    for (party, message) in [(1, b"one"), (2, b"one"), (3, b"two"), (4, b"one")] {
        lab.approve(party, message);
    }
    lab.double.approve(&lab.group.committee.name(), b"", b"two");
    assert_eq!(lab.ask(1, &two), Err(Abort::TooFew));
    assert_eq!(lab.ask(1, &frame(at, SIGN, &request(b"c", b"one").unwrap())), Err(Abort::TooFew));
    assert_eq!(lab.ask(1, &frame(at, SIGN, &[])), Err(Abort::TooFew));
    let echo = [lab.ask(1, &one), lab.ask(2, &one), lab.ask(3, &two), lab.ask(4, &one)].map(Result::unwrap);
    let second = lab.ask_double(&two).unwrap();
    lab.approve(1, b"two");
    assert_eq!(lab.ask(1, &frame(at + 1, SIGN, &two[9..])), Err(Abort::OutOfTurn));
    let body = tags(3, &[(1, &echo[0]), (2, &echo[1]), (4, &second)]);
    assert_eq!(lab.ask(3, &frame(at + 1, ECHOED, &body)), Err(Abort::TooFew));
    let body = tags(1, &[(2, &echo[1]), (3, &echo[2]), (4, &echo[3])]);
    assert_eq!(lab.ask(1, &frame(at + 1, ECHOED, &body)).unwrap()[0], SHARES);
}

#[test]
fn signed_approvals_oblige_every_member() {
    let (mut lab, at) = Lab::locked(1, "approvals");
    let (key, body) = (lab.sharing.clone().unwrap().key, request(b"", b"m").unwrap());
    let sig = |lab: &Lab, s: usize, purpose, body: &[u8]| {
        lab.net.parties[s - 1].identity.sign_any(
            purpose,
            &approval_statement(&lab.group.committee.name(), &key, body),
            &[0; 64],
        )
    };
    let [a, b, c] = [2, 3, 4].map(|s| sig(&lab, s, APPROVAL, &body));
    let (foreign, record) = (Key::new(&[0; 32], key.t()).unwrap(), lab.group.committee.name());
    let other_record = approval(&lab.net.parties[3].identity, &[1; 64], &key, b"", b"m", &[0; 64]).unwrap();
    let other_key = approval(&lab.net.parties[3].identity, &record, &foreign, b"", b"m", &[0; 64]).unwrap();
    assert_eq!(approval(&lab.net.parties[3].identity, &record, &key, b"", b"m", &[0; 64]).as_ref(), Some(&c));
    // Approved bytes must have the form of a request.
    for bytes in [&[1, 0, 7][..], &[0, 2, 7], &[0]] {
        let signed = [2, 3, 4].map(|s| sig(&lab, s, APPROVAL, bytes)).concat();
        let offered = frame(at, SIGN_APPROVED, &[&[3, 2, 3, 4], &signed[..], bytes].concat());
        assert_eq!(lab.ask(1, &offered), Err(Abort::TooFew));
    }
    let (elsewhere, purpose) = (sig(&lab, 4, APPROVAL, b"\0\0n"), sig(&lab, 4, STORED, &body));
    for bad in [
        [&[2, 2, 3][..], &a, &b, &body].concat(),
        [&[3, 2, 3, 4][..], &a, &b, &elsewhere, &body].concat(),
        [&[3, 2, 3, 4][..], &a, &b, &purpose, &body].concat(),
        [&[3, 1, 2, 3][..], &c, &a, &b, &body].concat(),
        [&[3, 2, 3, 4][..], &a, &b, &c].concat(),
        [&[3, 2, 3, 4][..], &a, &b].concat(),
        [&[3, 2, 3, 4][..], &a, &b, &other_key, &body].concat(),
        [&[3, 2, 3, 4][..], &a, &b, &other_record, &body].concat(),
    ] {
        assert_eq!(lab.ask(1, &frame(at, SIGN_APPROVED, &bad)), Err(Abort::TooFew));
    }
    assert!(lab.coordinator.sign(&body, &[2, 3, 4], &[a, b, c]));
    assert!(lab.round().1.iter().all(|answer| answer[0] == TAGS));
    assert!(lab.round().1.iter().all(|answer| answer[0] == SHARES));
}

/// An opening for a receiver through the vector of one base party, with the tags of all others that answered.
fn opening(answers: &[Vec<u8>], receiver: u32, base: u32) -> Vec<u8> {
    let vector = &answers[base as usize - 1];
    [&[1, base as u8][..], &vector[1..vector.len() - 96], &others(answers, receiver)].concat()
}

fn others(answers: &[Vec<u8>], receiver: u32) -> Vec<u8> {
    let parties = (1..=answers.len() as u32).filter(|&s| s != receiver);
    tags(receiver, &parties.map(|s| (s, &answers[s as usize - 1])).collect::<Vec<_>>())
}

#[test]
fn false_and_old_openings_release_nothing() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("openings")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    // Party 4 holds a false share, so it tags false responses.
    net.parties[3].share.as_mut().unwrap().s1.0[0] ^= 1;
    let mut lab = Lab::on(meter, net, group, Kind::Sign, Some(sharing), 2);
    lab.until(OPENED, 0);
    let lock = lab.next();
    let mut at = number(&lock[0]);
    // One step for the first count parties.
    let mut all = |lab: &mut Lab, count: u32, kind, body: &dyn Fn(u32) -> Vec<u8>| {
        at += 1;
        (at, (1..=count).map(|s| lab.ask(s, &frame(at - 1, kind, &body(s))).unwrap()).collect::<Vec<_>>())
    };
    let open = |answers: &[Vec<u8>], s: u32| opening(answers, s, if s == 2 { 1 } else { 2 });
    all(&mut lab, 4, OPENED, &|s| lock[s as usize - 1][9..].to_vec());
    (1..=4).for_each(|party| lab.approve(party, b"m"));
    let (_, echo) = all(&mut lab, 4, SIGN, &|_| request(b"", b"m").unwrap());
    let (_, digits) = all(&mut lab, 4, ECHOED, &|s| others(&echo, s));
    let (next, psi) = all(&mut lab, 4, OPENED, &|s| open(&digits, s));
    for (receiver, base) in [(1, 4), (1, 1), (4, 2)] {
        let answer = lab.ask(receiver, &frame(next, OPENED, &opening(&psi, receiver, base)));
        assert_eq!(answer, Err(Abort::TooFew));
    }
    let (_, mut digits) = all(&mut lab, 3, OPENED, &|s| open(&psi, s));
    if digits[0][0] == MASK {
        (1..=3).for_each(|party| lab.approve(party, b"m"));
        let (_, echo) = all(&mut lab, 3, SIGN, &|_| request(b"", b"m").unwrap());
        digits = all(&mut lab, 3, ECHOED, &|s| others(&echo, s)).1;
    }
    let (next, later) = all(&mut lab, 3, OPENED, &|s| open(&digits, s));
    assert_eq!(lab.ask(1, &frame(next, OPENED, &open(&psi, 1))), Err(Abort::TooFew));
    let last = lab.ask(1, &frame(next, OPENED, &open(&later, 1))).unwrap();
    assert!(last[0] == MASK || last[0] == DONE);
    // Both attempts are spent.
    lab.approve(1, b"m");
    assert_eq!(lab.ask(1, &frame(next + 1, SIGN, &request(b"", b"m").unwrap())), Err(Abort::OutOfTurn));
}

#[test]
fn wide_openings_need_their_tags() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("wide openings")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    group.form = gyre::circuit::Form::Wide;
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let mut lab = Lab::on(meter, net, group, Kind::Sign, Some(sharing), 1);
    lab.until(OPENED, 0);
    let lock = lab.next();
    let at = number(&lock[0]);
    let all = |lab: &mut Lab, at, kind, body: &dyn Fn(u32) -> Vec<u8>| -> Vec<_> {
        (1..=4).map(|s| lab.ask(s, &frame(at, kind, &body(s))).unwrap()).collect()
    };
    all(&mut lab, at, OPENED, &|s| lock[s as usize - 1][9..].to_vec());
    (1..=4).for_each(|party| lab.approve(party, b"m"));
    let echo = all(&mut lab, at + 1, SIGN, &|_| request(b"", b"m").unwrap());
    let mut shown = all(&mut lab, at + 2, ECHOED, &|s| others(&echo, s));
    // The digits, the responses and the masks on the band open in turn.
    for step in 3..6 {
        assert!(shown.iter().all(|answer| answer[0] == SHARES && answer.len() > 97));
        let (mut changed, few) = (opening(&shown, 1, 2), opening(&shown[..2], 1, 2));
        changed[2] ^= 1;
        for body in [changed, few] {
            assert_eq!(lab.ask(1, &frame(at + step, OPENED, &body)), Err(Abort::TooFew), "{step}");
        }
        shown = all(&mut lab, at + step, OPENED, &|s| opening(&shown, s, if s == 2 { 1 } else { 2 }));
    }
    assert!(shown[0][0] == MASK || shown[0][0] == DONE);
}

#[test]
fn ends_that_do_not_meet_lock_nobody() {
    for spoiled in [false, true] {
        let mut lab = Lab::new(Kind::Keygen, 0, "ends");
        lab.until(SUMS, 6);
        // All parties see the same sums of the last fold, true or false.
        let mut sums = lab.next().swap_remove(0);
        sums[9] ^= spoiled as u8;
        let at = number(&sums);
        let echo: Vec<_> = (1..=4).map(|s| lab.ask(s, &sums).unwrap()).collect();
        let ends: Vec<_> =
            (1..=4).map(|s| lab.ask(s, &frame(at + 1, ECHOED, &others(&echo, s))).unwrap()).collect();
        let answer = lab.ask(1, &frame(at + 2, OPENED, &opening(&ends, 1, 2))).unwrap();
        assert_eq!(answer[0], if spoiled { COMPLAINT } else { TAGS });
        assert_eq!(lab.ask(1, &frame(at + 3, VOTE, &[])).is_ok(), spoiled);
    }
}

#[test]
fn a_party_uses_its_points_only_under_its_own_header() {
    let mut lab = Lab::new(Kind::Keygen, 0, "own header");
    let start = lab.next().swap_remove(0);
    lab.until(TEST, 0);
    let good = lab.next().swap_remove(0);
    let shape = shape_of(&lab.net.parties[0].joined.as_ref().unwrap().0, &start[9..]).unwrap();
    let size = shape.header_len();
    // The same identity signs a header, as a second process of the party could.
    let resigned = |lab: &Lab, change: u8| {
        let mut delivery = good.clone();
        delivery[14 + 70] ^= change;
        let sig = lab.net.parties[0].identity.sign_any(
            HEADER,
            &shape.named(OF_HEADER, 1, &delivery[14..14 + size]),
            &[0; 64],
        );
        delivery[14 + size..14 + size + ID_SIG_BYTES].copy_from_slice(&sig);
        delivery
    };
    assert_eq!(lab.ask(1, &resigned(&lab, 1)), Err(Abort::Malformed));
    // Two dealers are below T, and they allow no request with 2f + 1 active members.
    let signed = size + ID_SIG_BYTES;
    let parcel = &good[14 + 4 * signed..][..shape.parcel_len(2, 1)];
    let two = [&[2, 1, 2][..], &good[14..14 + 2 * signed], parcel, &[2, 1, 2, 0]].concat();
    assert_eq!(lab.ask(1, &frame(1, TEST, &two)), Err(Abort::Malformed));
    assert_eq!(lab.ask(1, &resigned(&lab, 0)).unwrap()[0], PARTS);
    // One list and one set of headers are taken.
    assert_eq!(lab.ask(1, &frame(2, START, &start[9..])), Err(Abort::OutOfTurn));
    assert_eq!(lab.ask(1, &frame(2, TEST, &good[9..])), Err(Abort::OutOfTurn));
}

/// A test for party 1 with some of the dealers, cut from the true one.
fn cut_test(shape: &Shape, good: &[u8], dealers: &[u32], active: &[u8]) -> Vec<u8> {
    let (m, signed) = (shape.listed.len(), shape.header_len() + ID_SIG_BYTES);
    let parcel = |d: u32| 10 + m + m * signed + (1..d).map(|s| shape.parcel_len(s, 1)).sum::<usize>();
    let mut body = [vec![dealers.len() as u8], dealers.iter().map(|&d| d as u8).collect()].concat();
    body.extend(dealers.iter().flat_map(|&d| good[10 + m + (d as usize - 1) * signed..][..signed].to_vec()));
    body.extend(dealers.iter().flat_map(|&d| good[parcel(d)..parcel(d + 1)].to_vec()));
    frame(1, TEST, &[&body[..], &[active.len() as u8], active, &[0]].concat())
}

#[test]
fn a_test_needs_t_dealers_with_the_member_among_them() {
    let (mut meter, mut net) = (Meter::new(6), Net::new(6, Seeds::Fixed("dealers")));
    let group = net.group(&[0, 1, 2, 3, 4, 5], 4, 1);
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    let mut batch = net.open(&mut meter, &group, &task).unwrap();
    let shape = shape_of(&task, &batch.outgoing()[0].1[9..]).unwrap();
    net.round(&mut meter, &group, &mut batch);
    let good = batch.outgoing().swap_remove(0).1;
    for dealers in [&[1, 2, 3][..], &[2, 3, 4, 5]] {
        let active: Vec<_> = dealers[..3].iter().map(|&d| d as u8).collect();
        assert_eq!(net.parties[0].step(&cut_test(&shape, &good, dealers, &active)), Err(Abort::Malformed));
    }
    // A signed sum must hold values below q.
    let (size, mut high) = (shape.header_len(), good.clone());
    let at = 15 + size + ID_SIG_BYTES;
    high[at + 320..at + 323].fill(255);
    let sig =
        net.parties[1].identity.sign_any(HEADER, &shape.named(OF_HEADER, 2, &high[at..at + size]), &[0; 64]);
    high[at + size..at + size + ID_SIG_BYTES].copy_from_slice(&sig);
    assert_eq!(net.parties[0].step(&high), Err(Abort::Malformed));
    assert_eq!(net.parties[0].step(&cut_test(&shape, &good, &[1, 2, 3, 5], &[1, 2, 3])).unwrap(), [PARTS]);
}

#[test]
fn a_test_in_signing_needs_dealers_for_one_attempt() {
    for (attempts, fills) in [(1, false), (2, true)] {
        let mut lab = Lab::new(Kind::Sign, attempts, "tape");
        let (task, start) = (lab.net.parties[0].joined.clone().unwrap().0, lab.next().swap_remove(0));
        let shape = shape_of(&task, &start[9..]).unwrap();
        lab.until(TEST, 0);
        let test = cut_test(&shape, &lab.next()[0], &[1, 2, 3], &[1, 2, 3]);
        assert_eq!(lab.ask(1, &test).is_ok(), fills);
    }
}

#[test]
fn the_first_reply_of_a_party_stands() {
    let mut lab = Lab::new(Kind::Keygen, 0, "twice");
    let deliveries = lab.next();
    let mut replies: Vec<_> = (1..=4).map(|s| (s, lab.ask(s, &deliveries[s as usize - 1]).ok())).collect();
    replies.push((2, Some(vec![DEAL])));
    assert!(matches!(lab.coordinator.incoming(replies), Event::Continue));
    assert_eq!(lab.coordinator.book().lied, [false; 4]);
}

#[test]
fn an_objector_takes_the_answers_that_it_asked_for() {
    let mut lab = Lab::new(Kind::Keygen, 0, "answers");
    let (task, start) = (lab.net.parties[0].joined.clone().unwrap().0, lab.next().swap_remove(0));
    let shape = shape_of(&task, &start[9..]).unwrap();
    lab.until(TEST, 0);
    // Party 2 signs a header for a parcel whose sealed key is false.
    let (mut test, size) = (lab.next().swap_remove(0), shape.header_len());
    let (header, parcel) = (14 + size + ID_SIG_BYTES, 14 + 4 * (size + ID_SIG_BYTES));
    test[parcel + SEAL_BYTES - 1] ^= 1;
    let named = digest(OF_PARCEL, &test[parcel..parcel + shape.parcel_len(2, 1)]);
    test[header..header + 64].copy_from_slice(&named);
    let what = shape.named(OF_HEADER, 2, &test[header..header + size]);
    let sig = lab.net.parties[1].identity.sign_any(HEADER, &what, &[0; 64]);
    test[header + size..header + size + ID_SIG_BYTES].copy_from_slice(&sig);
    assert_eq!(lab.ask(1, &test).unwrap()[..3], [OBJECT, 1, 2]);
    // A dealer answers the objections against itself alone.
    let mut objection = Vec::new();
    put_objection(&mut objection, &lab.net.parties[0].identity, &task.committee, 1, 2, &[0; 64]);
    let deliveries = lab.next();
    for (party, size) in [(2, 1 + SEAL_BYTES), (3, 1)] {
        lab.ask(party, &deliveries[party as usize - 1]).unwrap();
        assert_eq!(lab.ask(party, &frame(2, OBJECTED, &objection)).unwrap().len(), size);
    }
    let answers = |from: &[u8]| {
        frame(
            2,
            ANSWERED,
            &[&[from.len() as u8], from, &vec![0; from.len() * SEAL_BYTES], &[3, 1, 2, 3, 0]].concat(),
        )
    };
    for from in [&[][..], &[3], &[2, 3]] {
        assert_eq!(lab.ask(1, &answers(from)), Err(Abort::Malformed));
    }
    assert_eq!(lab.ask(1, &answers(&[2])).unwrap(), [COMPLAINT]);
}

#[test]
fn the_last_attempt_ends_a_batch() {
    let (mut seen, body) = ([false; 2], request(b"", b"m").unwrap());
    for count in 0.. {
        let (mut lab, at) = Lab::locked(1, format!("last {count}").leak());
        (1..=4).for_each(|party| lab.approve(party, b"m"));
        assert!(lab.coordinator.sign(&body, &[], &[]));
        let (event, psi) = (0..3).map(|_| lab.round()).last().unwrap();
        let answer = lab.ask(1, &frame(at + 3, OPENED, &opening(&psi, 1, 2))).unwrap();
        // A rejected attempt shows no mask, and after either end no message is taken.
        let rejected = matches!(event, Event::Exhausted(1));
        assert_eq!(answer[0], if rejected { DONE } else { MASK });
        let key = &lab.sharing.as_ref().unwrap().key;
        let approvals = [0, 1, 2].map(|i| {
            approval(&lab.net.parties[i].identity, &lab.group.committee.name(), key, b"", b"m", &[0; 64])
                .unwrap()
        });
        lab.approve(1, b"m");
        assert_eq!(lab.ask(1, &frame(at + 4, SIGN, &body)), Err(Abort::OutOfTurn));
        let approved = [&[3, 1, 2, 3], &approvals.concat()[..], &body].concat();
        assert_eq!(lab.ask(1, &frame(at + 4, SIGN_APPROVED, &approved)), Err(Abort::OutOfTurn));
        seen[rejected as usize] = true;
        if seen == [true; 2] {
            break;
        }
    }
}

/// No party vouches for the points that these bodies give. The rules on the list refuse alone in records.rs.
#[test]
fn false_lists_and_swapped_vectors_open_nothing() {
    let (mut meter, mut net) = (Meter::new(7), Net::new(7, Seeds::Fixed("bases")));
    let group = net.group(&[0, 1, 2, 3, 4, 5, 6], 5, 2);
    let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
    while batch.outgoing()[0].1[8] != OPENED {
        net.round(&mut meter, &group, &mut batch);
    }
    let good = batch.outgoing().swap_remove(0).1;
    let (at, size) = (number(&good), packed_len(48));
    let (first, second, rest) =
        (&good[12..12 + size], &good[12 + size..12 + 2 * size], &good[12 + 2 * size..]);
    assert_eq!(good[9..12], [2, 2, 3]);
    for bad in [
        [&[1, 2][..], first, rest].concat(),
        [&[2, 2, 2][..], first, first, rest].concat(),
        [&[2, 1, 2][..], first, first, rest].concat(),
        [&[2, 2, 3][..], second, first, rest].concat(),
        [&[3, 2, 3, 4][..], first, second, second, rest].concat(),
    ] {
        assert_eq!(read(net.parties[0].step(&frame(at, OPENED, &bad))), Err(Abort::TooFew));
    }
    assert_eq!(net.parties[0].step(&good).unwrap()[0], TAGS);
}

#[test]
fn gifts_and_proofs_of_erasure() {
    let (mut meter, mut net) = (Meter::new(8), Net::new(8, Seeds::Fixed("gifts")));
    let (mut group, mut next) = (net.group(&[0, 1, 2, 3], 3, 1), net.group(&[4, 5, 6, 7], 3, 1));
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let mut task = Net::task(&group, Kind::Reshare, Some(&sharing), 0, 0);
    // A record that was signed for key generation serves no resharing.
    task.target = Some(next.committee.clone());
    assert!(!task.valid());
    task.target.as_mut().unwrap().origin = sharing.name;
    assert!(!task.valid());
    net.link(&mut next, sharing.name, group.committee.name());
    task.target = Some(next.committee.clone());
    let (coordinator, _) = net.until(&mut meter, &mut group, &task).unwrap();
    let gifts: Vec<_> = coordinator.gifts().into_iter().map(|pair| pair.1).collect();
    let take = |task: &Task, k: usize, link: usize, held: Held<&Share>, body: &[u8]| {
        receive(&net.parties[4 + k].identity, task, k as u32 + 1, &next.links[link], held, body, &[0; 64])
    };
    let (head, size) = (133, 64 * 4 + ID_SIG_BYTES + parcel_len());
    let first = |count: usize| {
        [&gifts[0][..128], &[count as u8], &gifts[0][129..129 + count], &gifts[0][head..head + count * size]]
            .concat()
    };
    let flip = |places: &[usize]| {
        let mut body = gifts[0].clone();
        places.iter().for_each(|&at| body[at] ^= 1);
        body
    };
    let share = take(&task, 0, 0, Held::Nothing, &gifts[0]).unwrap().0;
    for good in [first(3), flip(&[head + size - 1]), flip(&[head + 300])] {
        assert_eq!(take(&task, 0, 0, Held::Nothing, &good).unwrap().0.s1.0, share.s1.0);
    }
    // One shift of all encrypted shares would fit a polynomial, and the signed digests refuse it.
    let mut shifted = gifts[0].clone();
    for k in 1..=4 {
        let at = head + k * size - packed_len(1280);
        let mut values = unpack(&shifted, at, 1280).unwrap();
        values[0] = add(values[0], 1);
        shifted[at..head + k * size].copy_from_slice(&packed(&values));
    }
    let two = flip(&[head + size - 1, head + 2 * size - 1]);
    for bad in [first(2), flip(&[0]), flip(&[64]), two, gifts[1].clone(), shifted] {
        assert_eq!(take(&task, 0, 0, Held::Nothing, &bad).err(), Some(Abort::TooFew));
    }
    assert_eq!(take(&task, 0, 0, Held::Nothing, &gifts[0][1..]).err(), Some(Abort::Malformed));
    assert_eq!(take(&task, 0, 1, Held::Nothing, &gifts[0]).err(), Some(Abort::NotApproved));
    assert_eq!(take(&task, 0, 0, Held::Whole(&share), &gifts[0]).err(), Some(Abort::NotApproved));
    // A link key in the new record that its party did not sign stops old members and newcomers.
    let (old, purpose) = (&net.parties[0], next.committee.purpose().unwrap());
    let joins = |task: &Task| {
        Member::join(
            &old.identity,
            task.clone(),
            1,
            &group.links[0],
            Held::Whole(old.share.as_ref().unwrap()),
            &[0; 64],
        )
    };
    for signer in [7, 6] {
        let mut forged = task.clone();
        forged.target.as_mut().unwrap().links[3] =
            link_record(&net.parties[signer].identity, &[5; 64], &purpose, &[0; 64]);
        assert_eq!(joins(&forged).is_some(), signer == 7);
        let expected = if signer == 7 { Abort::TooFew } else { Abort::NotApproved };
        assert_eq!(take(&forged, 0, 0, Held::Nothing, &gifts[0]).err(), Some(expected));
        forged.target.as_mut().unwrap().links[3][1568..].fill(0);
        assert!(
            joins(&forged).is_none()
                && take(&forged, 0, 0, Held::Nothing, &gifts[0]).err() == Some(Abort::NotApproved)
        );
    }
    // Two parties that sign one link key make no record.
    let mut twice = task.clone();
    twice.target.as_mut().unwrap().links[3] =
        link_record(&net.parties[7].identity, &next.links[2], &purpose, &[0; 64]);
    assert!(joins(&twice).is_none());
    let receipts: Vec<_> = (0..4).map(|k| take(&task, k, k, Held::Nothing, &gifts[k]).unwrap().1).collect();
    let proof = coordinator.erasure_proof(&receipts).unwrap();
    let old = net.parties[0].share.as_ref().unwrap();
    assert!(may_erase(old, &task, &proof));
    for at in [0, 64, 140, 131 + 256 + 9, proof.len() - 1] {
        let mut bad = proof.clone();
        bad[at] ^= 1;
        assert!(!may_erase(old, &task, &bad), "{at}");
    }
    assert!(!may_erase(old, &task, &coordinator.erasure_proof(&receipts[..3]).unwrap()));
    // Receipts for the same name under another record free nothing.
    for (record, frees) in [(next.committee.name(), true), ([1; 64], false)] {
        let what = gyre::newcomer::receipt_statement(&share.sharing.name, &record);
        let signed: Vec<_> =
            (4..8).map(|i| net.parties[i].identity.sign_any(STORED, &what, &[0; 64])).collect();
        assert_eq!(may_erase(old, &task, &coordinator.erasure_proof(&signed).unwrap()), frees);
    }
    // One giver is too few, and the records must hold.
    let one =
        [&proof[..128], &[1], &proof[129..130], &proof[131..131 + 256 + ID_SIG_BYTES], &receipts.concat()]
            .concat();
    let mut unsigned = task.clone();
    unsigned.target.as_mut().unwrap().links[0][1568..].fill(0);
    assert!(!may_erase(old, &task, &one) && !may_erase(old, &unsigned, &proof));
    assert!(!may_erase(old, &task, &[&proof[..128], &[0], &receipts.concat()].concat()));
    // The proof frees the share that the task names, and no other.
    let mut moved = Share::from_bytes(&old.to_bytes()).unwrap();
    moved.committee[0] ^= 1;
    assert!(!may_erase(&share, &task, &proof) && !may_erase(&moved, &task, &proof));
    (moved.committee, moved.sharing.name[0]) = (old.committee, 1 ^ moved.sharing.name[0]);
    assert!(!may_erase(&moved, &task, &proof));
    for (id, number) in [(5, 1), (4, 0), (4, 5)] {
        let taken = receive(
            &net.parties[id].identity,
            &task,
            number,
            &next.links[0],
            Held::Nothing,
            &gifts[0],
            &[0; 64],
        );
        assert_eq!(taken.err(), Some(Abort::NotApproved));
    }
    let mut other = task.clone();
    rekey(other.sharing.as_mut().unwrap(), 1, 0);
    assert!(!may_erase(old, &other, &proof));
}

#[test]
fn a_key_counts_on_f_plus_one_certificates() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("certificates")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    let Some((_, Event::Key(sharing, _, sigs))) = net.until(&mut meter, &mut group, &task) else {
        panic!("no key")
    };
    let list = |parties: &[u8], from: &[usize]| {
        [vec![parties.len() as u8], parties.to_vec(), from.iter().flat_map(|&k| sigs[k].clone()).collect()]
            .concat()
    };
    let good = list(&[2, 4], &[1, 3]);
    assert!(
        certified(&task, &sharing, &good) && certified(&task, &sharing, &list(&[1, 2, 3, 4], &[0, 1, 2, 3]))
    );
    let long = [&good[..], &[0]].concat();
    for bad in [
        list(&[], &[]),
        list(&[2], &[1]),
        list(&[2, 2], &[1, 1]),
        list(&[2, 4], &[1, 2]),
        list(&[2, 4], &[1]),
        long,
    ] {
        assert!(!certified(&task, &sharing, &bad));
    }
    let (mut renamed, mut rekeyed, mut unsigned) = (*sharing.clone(), *sharing.clone(), task.clone());
    renamed.name[0] ^= 1;
    rekey(&mut rekeyed, 1, 0);
    unsigned.committee.links[0][1568..].fill(0);
    assert!(!certified(&task, &renamed, &good) && !certified(&task, &rekeyed, &good));
    assert!(
        !certified(&unsigned, &sharing, &good)
            && !certified(&Task { at_once: 1, ..task.clone() }, &sharing, &good)
    );
    // Signatures under a task of signing certify nothing.
    let signing = Net::task(&group, Kind::Sign, Some(&sharing), 1, 1);
    let sign = |i: usize| {
        net.parties[i].identity.sign_any(CERTIFICATE, &sharing.certificate(&signing.name()), &[0; 64])
    };
    assert!(!certified(&signing, &sharing, &[vec![2, 1, 2], sign(0), sign(1)].concat()));
}
