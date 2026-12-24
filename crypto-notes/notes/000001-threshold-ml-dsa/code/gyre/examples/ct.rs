//! Short runs at 3 of 4 for the check on secrets: objections, a stored share, both forms of signing, a false gift, each kind of
//! complaint, signatures in place of tags, and approvals.
#[path = "support/net.rs"]
mod net;
use gyre::circuit::Form;
use gyre::coordinator::Event;
use gyre::deal::{Dealing, Shape, deal};
use gyre::member::{Member, shape_of};
use gyre::message::*;
use gyre::online::{approval, request};
use gyre::task::{ID_SIG_BYTES, Kind, Share};
use gyre::transport::{SEAL_BYTES, put_objection, seals, unseal_link};
use gyre::wire::digest_at;
use harness::Meter;
use harness::seed::Seeds;
use net::{Cheat, Net, Party, Plot};

/// A dealing with a false seal for party 1.
fn false_seal(p: &Party, start: &[u8]) -> (Shape, Dealing) {
    let (task, party, link) = p.joined.as_ref().unwrap();
    let shape = shape_of(task, &start[9..]).unwrap();
    let mut sealed = seals(&shape, &task.committee, *party, &[9; 32], link);
    sealed[SEAL_BYTES - 1] ^= 1;
    let dealing = deal(&shape, *party, &[9; 32], &sealed);
    ct::open_slice(&dealing.header);
    (shape, dealing)
}

/// Sends that dealing under a true signature, and goes on faithfully from it.
fn deals_falsely(p: &mut Party, delivery: &[u8]) -> Option<Vec<u8>> {
    let (task, party, link) = p.joined.clone().unwrap();
    if delivery.get(8) == Some(&START) {
        let (shape, dealing) = false_seal(p, delivery);
        p.notes = vec![delivery.to_vec()];
        let sig = p.identity.sign_any(HEADER, &shape.named(OF_HEADER, party, &dealing.header), &[0; 64]);
        return Some([&[DEAL], &dealing.header[..], &sig, &dealing.parcels].concat());
    }
    if delivery.get(8) != Some(&TEST) {
        return None;
    }
    let ((shape, dealing), body) = (false_seal(p, &p.notes[0]), &delivery[9..]);
    let d = body[0] as usize;
    let (mut at, mut keys) = (1 + d + d * (shape.header_len() + ID_SIG_BYTES), Vec::new());
    for dealer in body[1..1 + d].iter().map(|&s| s as u32) {
        let name = || digest_at(body, at + SEAL_BYTES);
        let key = || unseal_link(&shape, dealer, party, &link, &body[at..], &name()).unwrap();
        keys.push(if dealer == party { [0; 32] } else { key() });
        at += shape.parcel_len(dealer, party);
    }
    p.member.insert(Member::replay(task, party, shape, [9; 32], dealing, keys)).step(None, delivery).ok()
}

/// Flips one bit in each answer of this kind.
fn spoils<const KIND: u8>(_: &mut Party, _: &[u8], mut answer: Vec<u8>) -> Option<Vec<u8>> {
    if answer[0] == KIND {
        answer[1] ^= 1;
    }
    Some(answer)
}

/// Signs a header whose sum is false at one seeded point, so that all receivers but f complain.
fn false_sum(p: &mut Party, delivery: &[u8], mut answer: Vec<u8>) -> Option<Vec<u8>> {
    if answer[0] == DEAL {
        let (task, party, _) = p.joined.as_ref()?;
        let shape = shape_of(task, &delivery[9..])?;
        let end = 1 + shape.header_len();
        answer[1 + 64 * shape.listed.len()] ^= 1;
        let sig = p.identity.sign_any(HEADER, &shape.named(OF_HEADER, *party, &answer[1..end]), &[0; 64]);
        answer[end..end + ID_SIG_BYTES].copy_from_slice(&sig);
    }
    Some(answer)
}

fn false_tags(_: &mut Party, _: &[u8], mut answer: Vec<u8>) -> Option<Vec<u8>> {
    if answer[0] == TAGS || answer[0] == SHARES {
        let len = answer.len();
        answer[len - 64..].fill(0);
    }
    Some(answer)
}

/// One batch of key generation beside party 2. It tells whether a key came out.
fn beside(places: &[usize], cheat: Option<Cheat>, plot: Option<Plot>) -> bool {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("beside")));
    let mut group = net.group(places, 3, 1);
    (net.parties[1].cheat, net.parties[1].plot) = (cheat, plot);
    let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
    matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Key(..))
}

/// A coordinator that opens the ends of a batch with false parts to party 1, which then complains.
fn false_ends() -> Vec<u8> {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("ends")));
    let group = net.group(&[0, 1, 2, 3], 3, 1);
    net.parties[1].cheat = Some(spoils::<PARTS>);
    let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
    loop {
        let sent = batch.outgoing();
        let replies: Vec<_> =
            sent.iter().map(|(s, m)| net.parties[*s as usize - 1].step(m).unwrap()).collect();
        replies.iter().for_each(|reply| ct::open_slice(reply));
        if replies[0][0] == SHARES {
            let (third, fourth) = (&replies[2], &replies[3]);
            let (vector, tags) = third[1..].split_at(third.len() - 97);
            let last = &fourth[fourth.len() - 96..][..32];
            let body = [&[OPENED, 1, 3], vector, &[2, 3, 4], &tags[..32], last].concat();
            let number = u32::from_le_bytes(sent[0].1[..4].try_into().unwrap()) + 1;
            let frame = [&number.to_le_bytes()[..], &(body.len() as u32).to_le_bytes(), &body].concat();
            return net.parties[0].step(&frame).unwrap();
        }
        batch.incoming((1..=4).zip(replies.into_iter().map(Some)).collect());
    }
}

fn main() {
    let (mut meter, mut net) = (Meter::new(5), Net::new(5, Seeds::Fixed("vectors")));
    let mut first = net.group(&[0, 1, 2, 3], 3, 1);
    net.parties[3].cheat = Some(|p, delivery, answer| {
        let (mut objection, who) = (vec![OBJECT], &p.joined.as_ref()?.0.committee);
        put_objection(&mut objection, &p.identity, who, 4, 1, &[0; 64]);
        Some(if delivery[8] == TEST { objection } else { answer })
    });
    let sharing = net.keygen(&mut meter, &mut first).unwrap();
    net.parties[3].cheat = None;
    // A share goes to bytes and back, as a party stores it, and damaged bytes are refused.
    let mut stored = net.parties[1].share.as_ref().unwrap().to_bytes();
    net.parties[1].share = Some(Share::from_bytes(&stored).unwrap());
    stored[8000] ^= 1;
    assert!(Share::from_bytes(&stored).is_none());
    let task = Net::task(&first, Kind::Sign, Some(&sharing), 4, 2);
    net.sign_many(&mut meter, &mut first, &task, 1).unwrap();
    net.parties[0].share.as_mut().unwrap().s1.0[0] = 7;
    let mut second = net.group(&[1, 2, 3, 4], 3, 1);
    let (sharing, _) = net.reshare(&mut meter, &mut first, &mut second, &sharing).unwrap();
    net.parties[4].cheat =
        Some(|_, _, answer| Some(if answer.len() == 97 { vec![COMPLAINT] } else { answer }));
    net.reshare(&mut meter, &mut second, &mut first, &sharing).unwrap();
    assert_eq!(net.failed, 1);
    let mut wide = net.group(&[0, 1, 2, 3], 3, 1);
    wide.form = Form::Wide;
    let sharing = net.keygen(&mut meter, &mut wide).unwrap();
    let task = Net::task(&wide, Kind::Sign, Some(&sharing), 4, 2);
    net.sign_many(&mut meter, &mut wide, &task, 1).unwrap();
    // A message that all decline, a count, and then a message with signed approvals.
    let mut batch = net.prepare(&mut meter, &mut wide, &task).unwrap();
    let (record, body) = (wide.committee.name(), request(b"c", b"m").unwrap());
    assert!(batch.sign(&body, &[], &[]));
    assert!(matches!(net.drive(&mut meter, &mut wide, &mut batch), Event::Declined));
    assert_eq!(net.parties[0].step(&[]).unwrap()[0], SEEN);
    let approve = |i| {
        let hedge = net.seeds.get("approval", i, 0);
        let signed = approval(&net.parties[i].identity, &record, &sharing.key, b"c", b"m", &hedge).unwrap();
        ct::open_slice(&signed);
        signed
    };
    let approvals: Vec<_> = (0..3).map(approve).collect();
    assert!(batch.sign(&body, &[1, 2, 3], &approvals));
    let event = net.drive(&mut meter, &mut wide, &mut batch);
    assert!(matches!(event, Event::Signature(..) | Event::Exhausted(_)));
    // A true objection with a true answer and with a false one, a false sum, false parts and false tags.
    let all = [0, 1, 2, 3];
    assert!(beside(&all, None, Some(deals_falsely)));
    assert!(!beside(&all, Some(spoils::<ANSWER>), Some(deals_falsely)));
    assert!(!beside(&all, Some(false_sum), None));
    assert!(!beside(&all, Some(spoils::<PARTS>), None));
    assert!(beside(&all[..3], Some(false_tags), None));
    assert_eq!(false_ends(), [COMPLAINT]);
}
