//! A reader that did not relay a complaint convicts its dealer, and no honest one.
mod common;
use common::{Committee, committee, evil, terms};
use harness::seed::Seeds;
use range_keys::coordinator::Opened;
use range_keys::deal::{DEAL, parcel_len};
use range_keys::judge::Complaint;
use range_keys::keygen::{COMPLAINT, JOIN};
use range_keys::shape::{DEGREE_TESTS, EK_LEN, ONCE_LEN, SEAL_LEN};
use range_keys::{Digest, Group, Identity, Shape, Terms, label};

/// An item of this shape ends in fill bits.
const SHAPE: Shape = Shape { nonces: 2, spare_nonces: 2, spare_keys: 1 };

type Change<'a> = &'a dyn Fn(&mut Complaint);

fn seven() -> Committee {
    committee(7, Seeds::Fixed("judge"))
}

/// The reply of dealer i in round 3, as its own step gives it.
fn honest(c: &Committee, i: usize) -> Vec<u8> {
    let request = &evil::invites(c, SHAPE, None)[i - 1];
    evil::join(c, SHAPE, i - 1).0.deal(&c.group, request, &[3; 64], &[4; 32], &[5; 32]).unwrap().1
}

/// The complaint of party l on this dealing of dealer i in the first session, with the seed of its key for this dealer.
fn complaint(c: &Committee, dealing: &[u8], i: usize, l: usize) -> Complaint {
    let (g, lives, join) = (&c.group, evil::lives(c), evil::join(c, SHAPE, i - 1).1);
    let mut keys: Vec<_> = join[..6 * EK_LEN].chunks(EK_LEN).map(label::key).collect();
    keys.insert(i - 1, [0; 64]);
    let (head, len) = (g.header_len(), |k| parcel_len(g, &SHAPE, i, k));
    let end = head + SEAL_LEN + 64 * SHAPE.lots(g) + SHAPE.body_at(g, SHAPE.lots(g));
    let at = end + (1..l).filter(|k| *k != i).map(len).sum::<usize>();
    let (seed, lasting) = (c.seeds.get("join", l - 1, 0), c.seeds.get("lasting", l - 1, 0));
    Complaint {
        shape: SHAPE,
        terms: terms(),
        dealer: i,
        sender: l,
        keys: keys.concat(),
        signature: join[6 * EK_LEN..].to_vec(),
        header: dealing[..head].to_vec(),
        seal: dealing[head..head + SEAL_LEN].to_vec(),
        parcel: dealing[at..at + len(l)].to_vec(),
        seed: label::kem_seed(&seed, &lasting, &evil::sid(c, SHAPE, &lives), l as u8, i as u8),
        lives,
    }
}

fn sid(g: &Group, x: &Complaint) -> Digest {
    label::session(&g.name(), &g.rule(), &x.shape.encode(), &x.lives, &x.terms.encode())
}

/// The leaf of the sender is set on its parcel, and the header is sealed again under this one-time key.
fn seal(g: &Group, x: &mut Complaint, once: &Identity) {
    let key = label::key(&kem::public_key(kem::Set::MlKem1024, &x.seed));
    x.header[64 + 64 * x.sender..128 + 64 * x.sender].copy_from_slice(&label::leaf(&key, &x.parcel));
    let digest = label::header(&sid(g, x), x.dealer as u8, &x.header);
    x.seal = [once.public_key(), &once.sign(&DEAL, &digest, &[0; 32]).unwrap()].concat();
}

/// Dealer 1 signs its join and seals its header for the session that the complaint names.
fn sign_all(c: &Committee, x: &mut Complaint) {
    let joined = label::join(&sid(&c.group, x), 1, &x.keys);
    x.signature = c.signers[0].sign(&JOIN, &joined, &[0; 32]).unwrap();
    seal(&c.group, x, &evil::once(c, 1));
}

/// Party 5 gets a false item or a malformed one, and party 2 a ciphertext on another secret.
#[test]
fn the_judge_agrees_with_party_and_coordinator() {
    let c = seven();
    let (g, lives) = (&c.group, evil::lives(&c));
    let changes: [fn(&mut [u8]); 4] = [evil::first_value, evil::fill_bit, |x| x[0] ^= 1, |_| ()];
    for (victim, change) in [5, 5, 2, 0].into_iter().zip(changes) {
        let (p, joins): (Vec<_>, Vec<_>) = (0..7).map(|i| evil::join(&c, SHAPE, i)).unzip();
        let (opened, asks) = Opened::new(g, SHAPE, &terms(), &lives, &joins).unwrap();
        let deal = |(i, p): (usize, range_keys::keygen::Joined)| {
            p.deal(g, &asks[i], &[3; 64], &[4; 32], &[5; 32]).unwrap()
        };
        let (p, mut dealings): (Vec<_>, Vec<_>) = p.into_iter().enumerate().map(deal).unzip();
        let (sid, once) = (evil::sid(&c, SHAPE, &lives), evil::once(&c, 1));
        dealings[0] = evil::deal_with(&c, SHAPE, sid, &once, 1, &asks[0], 1, |_| (), victim, change);
        let cases: Vec<_> = (2..8).map(|l| complaint(&c, &dealings[0], 1, l)).collect();
        let (checking, asks) = opened.check(g, dealings).unwrap();
        let verdicts: Vec<_> = p.into_iter().zip(&asks).map(|(p, ask)| p.check(g, ask).unwrap().1).collect();
        for case in &cases {
            let verdict = &verdicts[case.sender - 1];
            assert_eq!(case.convicts(g), case.sender == victim);
            assert_eq!(verdict[0] == COMPLAINT && verdict[7..] == case.seed, case.sender == victim);
        }
        let named = checking.count(g, &verdicts, &[], &[0; 32]).unwrap().0.named;
        assert_eq!(named, if victim > 0 { vec![1] } else { vec![] });
    }
}

/// Each change makes the test of round 4 fail, on bytes that the dealer did not sign.
#[test]
fn no_change_convicts_an_honest_dealer() {
    let c = seven();
    let (g, dealing) = (&c.group, honest(&c, 1));
    let stranger = Identity::from_seed(mldsa::Set::MlDsa87, &[9; 32]).unwrap();
    let changes: [(&str, Change); 13] = [
        ("no change", &|_| ()),
        ("the scores", &|x| *x.header.last_mut().unwrap() ^= 1),
        ("the parcel", &|x| x.parcel[0] ^= 1),
        ("the seed", &|x| x.seed[0] ^= 1),
        ("a seal under another key", &|x| {
            x.parcel[0] ^= 1;
            seal(g, x, &stranger);
        }),
        ("the same, with the true key in front", &|x| {
            let once = x.seal[..ONCE_LEN].to_vec();
            x.parcel[0] ^= 1;
            seal(g, x, &stranger);
            x.seal[..ONCE_LEN].copy_from_slice(&once);
        }),
        ("a life that no join backs", &|x| {
            x.lives[..64].copy_from_slice(&label::key(stranger.public_key()));
            seal(g, x, &stranger);
        }),
        ("the same, under the join of another party", &|x| {
            x.lives[..64].copy_from_slice(&label::key(stranger.public_key()));
            seal(g, x, &stranger);
            x.signature = c.signers[6].sign(&JOIN, &label::join(&sid(g, x), 1, &x.keys), &[0; 32]).unwrap();
        }),
        ("a shape with the same bytes", &|x| x.shape.spare_keys += 1 << 16),
        ("another such shape", &|x| x.shape.nonces += 1 << 32),
        ("another shape", &|x| x.shape.spare_nonces += 1),
        ("other terms", &|x| x.terms.not_after += 1),
        ("another sender", &|x| x.sender = if x.sender == 2 { 3 } else { 6 }),
    ];
    for l in [2, 5] {
        for (name, change) in changes {
            let mut case = complaint(&c, &dealing, 1, l);
            change(&mut case);
            assert!(!case.convicts(g), "{name}, party {l}");
        }
    }
}

/// The dealer cheats and signs all that it can. The judge convicts on fields in their form alone, on its own group.
#[test]
fn each_field_has_its_form() {
    let c = seven();
    let (g, request) = (&c.group, &evil::invites(&c, SHAPE, None)[0]);
    let dealing = evil::deal(&c, SHAPE, 1, request, 1, |_| (), 5);
    let convicts = |change: Change, signed: bool| {
        let mut case = complaint(&c, &dealing, 1, 5);
        change(&mut case);
        if signed {
            sign_all(&c, &mut case);
        }
        case.convicts(g)
    };
    let note = |len| move |x: &mut Complaint| x.terms = Terms { note: vec![7; len], ..terms() };
    assert!(convicts(&|_| (), false) && convicts(&|_| (), true) && convicts(&note(255), true));
    assert!(!convicts(&note(256), true));
    assert!(!convicts(&|x| x.shape.nonces = 0, true) && !convicts(&|x| x.shape.nonces = usize::MAX, false));
    // Party 7 gets an item, as the dealer's own place would.
    assert!(convicts(&|x| x.sender = 7, true) && !convicts(&|x| x.sender = 1, true));
    for number in [0, 8, 255, 256, 257, usize::MAX] {
        assert!(!convicts(&|x| x.dealer = number, false) && !convicts(&|x| x.sender = number, false));
    }
    // The digest of the bodies lies where a leaf of party 0 would.
    assert!(!convicts(&|x| x.sender = 0, true));
    let fields: [fn(&mut Complaint) -> &mut Vec<u8>; 6] = [
        |x| &mut x.lives,
        |x| &mut x.keys,
        |x| &mut x.header,
        |x| &mut x.parcel,
        |x| &mut x.signature,
        |x| &mut x.seal,
    ];
    for (k, field) in fields.into_iter().enumerate() {
        assert!(!convicts(&|x| field(x).clear(), false), "field {k}");
        assert!(!convicts(&|x| field(x).push(0), k < 4), "field {k}");
        assert!(!convicts(&|x| _ = field(x).pop(), k < 4), "field {k}");
    }
    assert!(!convicts(&|x| x.parcel.truncate(100), true) && !convicts(&|x| x.header.truncate(500), true));

    let case = complaint(&c, &dealing, 1, 5);
    let others = [Group::new(&[8; 32], &c.list).unwrap(), committee(8, Seeds::Fixed("judge")).group];
    assert!(others.iter().all(|other| !case.convicts(other)));
}

/// Each dealer in turn cheats one party, which reads a stream or takes an item, or seals scores of q or more.
#[test]
fn each_place_is_judged_on_its_own_fields() {
    let c = seven();
    let (g, asks, sid) = (&c.group, evil::invites(&c, SHAPE, None), evil::sid(&c, SHAPE, &evil::lives(&c)));
    for i in 1..8 {
        let once = evil::once(&c, i);
        for victim in [i % 7 + 1, (i + 4) % 7 + 1] {
            let dealing =
                evil::deal_with(&c, SHAPE, sid, &once, i, &asks[i - 1], 1, |_| (), victim, |x| x[0] ^= 1);
            for l in (1..8).filter(|l| *l != i) {
                let mut case = complaint(&c, &dealing, i, l);
                assert_eq!(case.convicts(g), l == victim, "dealer {i}, party {l}");
                case.header[128 + 64 * 7..131 + 64 * 7].fill(255);
                assert!(!case.convicts(g));
                seal(g, &mut case, &once);
                assert!(case.convicts(g));
            }
        }
    }
}

/// Dealer 1 seals scores that miss the points of party 2 in one repeat, or in two repeats by the same bit.
#[test]
fn each_repeat_of_the_degree_test_counts() {
    let c = seven();
    let (g, once) = (&c.group, evil::once(&c, 1));
    let mut case = complaint(&c, &honest(&c, 1), 1, 2);
    let header = case.header.clone();
    seal(g, &mut case, &once);
    assert!(!case.convicts(g));
    // Party 2 is the first point of the base after zero, so the second row of scores is its own.
    let bit = |r: usize| 8 * (128 + 64 * 7) + 23 * (DEGREE_TESTS + r % DEGREE_TESTS);
    for r in 0..DEGREE_TESTS {
        case.header.clone_from(&header);
        for at in [bit(r), bit(r + 1)] {
            case.header[at / 8] ^= 1 << (at % 8);
            seal(g, &mut case, &once);
            assert!(case.convicts(g), "repeat {r}, bit {at}");
        }
    }
}

/// Party 1 seals a header of dealer 3 under its own one-time key, first at its own life and then under its own join.
#[test]
fn no_party_frames_another_with_its_own_keys() {
    let c = seven();
    let (g, dealing, once) = (&c.group, honest(&c, 3), evil::once(&c, 1));
    let mut case = complaint(&c, &dealing, 3, 1);
    *case.header.last_mut().unwrap() ^= 1;
    seal(g, &mut case, &once);
    assert!(!case.convicts(g));
    case.lives[128..192].copy_from_slice(&label::key(once.public_key()));
    seal(g, &mut case, &once);
    case.signature = c.signers[0].sign(&JOIN, &label::join(&sid(g, &case), 3, &case.keys), &[0; 32]).unwrap();
    assert!(!case.convicts(g));
}
