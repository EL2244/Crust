//! Each rule on records, tasks and keys refuses alone, beside a twin that passes.
#[path = "../examples/support/net.rs"]
mod net;
use gyre::Held;
use gyre::circuit::Form;
use gyre::circuit::attempt_values;
use gyre::finish::Key;
use gyre::links::{Links, Topic};
use gyre::member::Member;
use gyre::message::LINK;
use gyre::online::request;
use gyre::task::{Committee, Kind, Sharing, Task};
use gyre::transport::{link_record, link_statement};
use gyre::wire::{numbers, packed};
use harness::seed::Seeds;
use mldsa::ring::Q;
use net::Net;

#[test]
fn sizes_of_committees() {
    let mut net = Net::new(129, Seeds::Fixed("sizes"));
    let mut valid = |t, f, n: usize| net.group(&(0..n).collect::<Vec<_>>(), t, f).committee.valid();
    assert!(valid(3, 1, 3) && valid(4, 1, 4) && valid(127, 63, 128));
    assert!(!valid(3, 0, 4) && !valid(2, 1, 4) && !valid(4, 2, 5) && !valid(5, 1, 4) && !valid(127, 63, 129));
    assert!(!Committee { f: usize::MAX / 2 + 2, ..net.group(&[0, 1, 2], 3, 1).committee }.valid());
}

#[test]
fn entries_of_records() {
    let mut net = Net::new(4, Seeds::Fixed("entries"));
    let group = net.group(&[0, 1, 2, 3], 3, 1);
    // One party at two places, each with a link key of its own.
    let mut twice = net.group(&[0, 1, 2, 2], 3, 1).committee;
    twice.links[3] = link_record(&net.parties[2].identity, &[1; 64], &twice.purpose().unwrap(), &[0; 64]);
    assert!(group.committee.valid() && !twice.valid());
    // The same with the places apart, and one link key under two identities at places apart.
    let mut apart = net.group(&[0, 1, 2, 1], 3, 1).committee;
    apart.links[3] = link_record(&net.parties[1].identity, &[1; 64], &apart.purpose().unwrap(), &[0; 64]);
    assert!(!apart.valid());
    for (seed, fits) in [(2, true), (1, false)] {
        let mut shared = group.committee.clone();
        let purpose = shared.purpose().unwrap();
        shared.links[1] = link_record(&net.parties[1].identity, &[1; 64], &purpose, &[0; 64]);
        shared.links[3] = link_record(&net.parties[3].identity, &[seed; 64], &purpose, &[0; 64]);
        assert_eq!(shared.valid(), fits);
    }
    let changes: [fn(&mut Committee); 5] = [
        |c| c.keys[3].push(0),
        |c| c.links[3].push(0),
        |c| c.links[0].truncate(9),
        |c| c.links[3].truncate(9),
        |c| c.links.push(c.links[0].clone()),
    ];
    for change in changes {
        let mut changed = group.committee.clone();
        change(&mut changed);
        assert!(!changed.valid());
    }
    // A signed link key must be a key of ML-KEM.
    for fits in [true, false] {
        let mut changed = group.committee.clone();
        if !fits {
            changed.links[3][..2].fill(255);
        }
        let what = link_statement(&changed.purpose().unwrap(), &changed.links[3][..1568]);
        let sig = net.parties[3].identity.sign_any(LINK, &what, &[0; 64]);
        changed.links[3][1568..].copy_from_slice(&sig);
        assert_eq!(changed.valid(), fits);
    }
}

#[test]
fn fields_of_tasks() {
    let mut net = Net::new(4, Seeds::Fixed("tasks"));
    let (group, mut next) = (net.group(&[0, 1, 2, 3], 3, 1), net.group(&[0, 1, 2, 3], 3, 1));
    let sharing = Sharing { key: Key::new(&[0; 32], &[0; 1536]).unwrap(), name: [5; 64] };
    net.link(&mut next, sharing.name, group.committee.name());
    let task = |group, kind, keyed: bool, attempts, at_once, target: bool| Task {
        target: target.then(|| next.committee.clone()),
        ..Net::task(group, kind, keyed.then_some(&sharing), attempts, at_once)
    };
    let valid =
        |kind, keyed, attempts, at_once, target| task(&group, kind, keyed, attempts, at_once, target).valid();
    assert!(valid(Kind::Keygen, false, 0, 0, false) && valid(Kind::Reshare, true, 0, 0, true));
    assert!(valid(Kind::Sign, true, 1, 1, false) && valid(Kind::Sign, true, 64, 8, false));
    for (attempts, at_once) in [(0, 1), (65, 1), (1, 0), (1, 9)] {
        assert!(!valid(Kind::Sign, true, attempts, at_once, false));
    }
    assert!(!valid(Kind::Keygen, true, 0, 0, false) && !valid(Kind::Keygen, false, 0, 0, true));
    assert!(!valid(Kind::Sign, false, 1, 1, false) && !valid(Kind::Sign, true, 1, 1, true));
    assert!(!valid(Kind::Reshare, false, 0, 0, true) && !valid(Kind::Reshare, true, 0, 0, false));
    // A record that takes its shares from a sharing makes no key.
    assert!(!task(&next, Kind::Keygen, false, 0, 0, false).valid());
    // Records that are signed for another parent, or name one without a signature, fit no task.
    let (mut stray, mut orphan, mut heir) = (next.clone(), group.clone(), group.clone());
    let resharing = |to: &net::Group| Task {
        target: Some(to.committee.clone()),
        ..task(&group, Kind::Reshare, true, 0, 0, true)
    };
    net.link(&mut stray, sharing.name, [1; 64]);
    net.link(&mut orphan, [0; 64], [1; 64]);
    assert!(stray.committee.valid() && !resharing(&stray).valid() && resharing(&next).valid());
    assert!(orphan.committee.valid() && !task(&orphan, Kind::Keygen, false, 0, 0, false).valid());
    stray.committee.parent = group.committee.name();
    assert!(!resharing(&stray).valid());
    // Nor do records with the right parent that are signed for another origin.
    net.link(&mut stray, [1; 64], group.committee.name());
    net.link(&mut heir, [1; 64], [0; 64]);
    assert!(stray.committee.valid() && !resharing(&stray).valid());
    assert!(heir.committee.valid() && !task(&heir, Kind::Keygen, false, 0, 0, false).valid());
    // Only the holder of the identity key joins at a number.
    let keygen = task(&group, Kind::Keygen, false, 0, 0, false);
    let join = |id: usize| {
        Member::join(&net.parties[id].identity, keygen.clone(), 1, &group.links[0], Held::Nothing, &[0; 64])
    };
    assert!(join(0).is_some() && join(1).is_none());
    // A batch of signing shrinks with its dealers.
    let sign = task(&group, Kind::Sign, true, 6, 1, false);
    assert_eq!([4, 3, 1].map(|dealers| sign.attempts_with(4, dealers)), [6, 3, 0]);
    // Other tasks prepare no attempt, also where they name one and the dealers give enough values.
    for other in [keygen, resharing(&next)] {
        let one = Task { attempts: 1, ..other };
        assert!(one.valid() && one.rows(4) * 255 >= one.check_values() + attempt_values(one.form));
        assert_eq!(one.attempts_with(4, 256), 0);
    }
}

#[test]
fn keys_and_requests() {
    assert!(Key::new(&[0; 32], &[Q - 1; 1536]).is_some() && Key::new(&[0; 32], &[Q; 1536]).is_none());
    assert!(Key::new(&[0; 32], &[&[Q][..], &[0; 1535]].concat()).is_none());
    assert!(Key::new(&[0; 32], &[0; 1535]).is_none() && Key::new(&[0; 32], &[0; 1537]).is_none());
    assert!(request(&[0; 255], b"m").is_some() && request(&[0; 256], b"m").is_none());
}

#[test]
fn edges_of_the_wide_test() {
    use gyre::band::{inside, verdict};
    let q = Q as i64;
    assert!(inside(1568) && !inside(1567) && inside(q - 1569) && !inside(q - 1568));
    // The offset of D is 0 for flush and -255 for low.
    let (flush, low, middle) = (Q - 25_600, Q - 25_855, 16 * 261_880);
    for (d, inside, outside) in
        [(flush, 3136, 3135), (low, 8_377_025, 8_377_026), (low, 3024, 3023), (flush, 8_377_151, 8_377_152)]
    {
        assert!(verdict(d, 0, 0, inside).is_some() && verdict(d, 0, 0, outside).is_none(), "{inside}");
    }
    for (w1, without, with) in [(0, 261_888, 261_889), (0, -261_888, -261_889), (1, -261_887, -261_888)] {
        assert_eq!(
            (verdict(flush, w1, without, middle), verdict(flush, w1, with, middle)),
            (Some(false), Some(true))
        );
    }
}

#[test]
fn the_band_reaches_as_far_as_the_greatest_masks() {
    let band = |at: usize, value: u32| {
        let mut psi = [Q / 2; 2816];
        psi[at] = value;
        gyre::band::Band::of(&[Q - 25_600; 1536], &[0; 1536], &[0; 1536], &psi).len()
    };
    let (edge, low) = (1568 + 8 * 32_767, 3136 + 16 * 8191);
    assert_eq!([band(0, edge), band(0, edge - 1)], [0, 1]);
    assert_eq!([band(1280, low), band(1280, low - 1)], [0, 1]);
}

#[test]
fn the_name_of_a_task_holds_its_form() {
    let group = Net::new(4, Seeds::Fixed("names")).group(&[0, 1, 2, 3], 3, 1);
    let name = |form| Task { form, ..Net::task(&group, Kind::Keygen, None, 0, 0) }.name();
    assert!(name(Form::Short) == name(Form::Short) && name(Form::Short) != name(Form::Wide));
}

#[test]
fn the_wide_test_takes_55_hints() {
    let (band, psi) = (gyre::band::Band { z: Vec::new(), r: Vec::new() }, [Q / 2; 2816]);
    let hints = |count: usize| [vec![300_000; count], vec![0; 1536 - count]].concat();
    let accepts = |count| band.accepts(&[0; 1536], &[0; 1536], &hints(count), &psi, &[]);
    assert!(accepts(55) && !accepts(56));
}

#[test]
fn the_first_accepted_attempt_is_chosen() {
    use gyre::finish::{Doubt, challenge};
    use gyre::online::{first_accepted, first_cleared};
    let key = Key::new(&[0; 32], &[0; 1536]).unwrap();
    let drawn = || challenge(&[0; 64], &[0; 1536], &[(1 << 20) - 1; 308]);
    // Responses in the middle of their ranges, but for count values of psi.
    let psi =
        |count: usize, value| [vec![value; count], vec![Q / 2; 1280 - count], vec![Q / 2; 1536]].concat();
    let (good, bad) = (psi(0, 0), psi(1, 0));
    assert_eq!(first_accepted(&key, &[drawn(), drawn(), drawn()], &[&bad[..], &good, &good].concat()), 1);
    assert_eq!(first_accepted(&key, &[drawn(), drawn()], &[&bad[..], &bad].concat()), 2);
    let doubt = |psi: &[u32]| Doubt::new(&key, &drawn(), &[0; 1536], psi);
    assert_eq!(first_cleared(&[doubt(&bad), doubt(&good), doubt(&good)], &[0]), 1);
    assert_eq!(first_cleared(&[doubt(&bad), doubt(&bad)], &[0, 0]), 2);
    // A band above 120 places opens nothing and fails, whatever its masks are.
    assert_eq!((doubt(&psi(120, 2000)).opens(), doubt(&psi(121, 2000)).opens()), (120, 0));
    assert!(doubt(&psi(120, 2000)).accepts(&[0; 120]) && !doubt(&psi(121, 2000)).accepts(&[0; 121]));
}

fn keyless(f: usize) -> Committee {
    let (keys, links) = (Vec::new(), Vec::new());
    Committee { f, t: 2 * f + 1, label: [0; 32], origin: [0; 64], parent: [0; 64], keys, links }
}

/// An opening at party 1 of 2f + 2, in which parties 2 to 2f + 1 vouch for vectors of eight zeros.
fn open(f: usize, own: u32, head: &[u8], vectors: &[u8], tail: &[u8]) -> Option<Vec<u32>> {
    let (all, keys) = (numbers(2 * f + 2), vec![[1; 32]; 2 * f + 2]);
    let links = |me| Links::new(&[0; 64], me, &all, &keys, &keys);
    let topic = Topic { kind: 2, session: [0; 64], view: [0; 64] };
    let statement = topic.on(&gyre::hash::digest(gyre::message::OF_BODY, &packed(&[0; 8])));
    let mut body = [head, vectors].concat();
    gyre::wire::put_parties(&mut body, &all[1..2 * f + 1]);
    for &from in &all[1..2 * f + 1] {
        let at = body.len();
        links(from).tags(&mut body, &statement);
        body.truncate(at + 32);
    }
    links(1).open(&keyless(f), &[&body, tail].concat(), &topic, &[own; 8])
}

#[test]
fn an_opening_refuses_the_own_vector_and_values_out_of_range() {
    let zeros = packed(&[0; 8]);
    assert_eq!(open(1, 0, &[1, 2], &zeros, &[]), Some(vec![0; 8]));
    assert_eq!(open(1, 5, &[1, 1], &zeros, &[]), None);
    assert_eq!(open(1, 0, &[1, 2], &packed(&[Q; 8]), &[]), None);
    assert_eq!(open(1, 0, &[2, 2], &packed(&[3; 8]), &[]), None);
    assert_eq!(open(1, 0, &[1, 2], &zeros, &[0]), None);
    assert!(gyre::transport::objections_at(&keyless(1), &[1], &[], 0).is_some());
    assert!(gyre::transport::objections_at(&keyless(1), &[1], &[], 1).is_none());
}

/// On vectors of zeros each list gives the points that the tags cover, so the rules on the list refuse alone.
#[test]
fn an_opening_takes_f_vectors_of_distinct_others() {
    let zeros = packed(&[0; 16]);
    assert_eq!(open(2, 0, &[2, 2, 3], &zeros, &[]), Some(vec![0; 8]));
    assert_eq!(open(2, 0, &[2, 5, 6], &zeros, &[]), Some(vec![0; 8]));
    for head in [[2, 2, 2], [2, 3, 2], [2, 1, 2], [2, 2, 7], [1, 2, 3]] {
        assert_eq!(open(2, 0, &head, &zeros, &[]), None, "{head:?}");
    }
    assert_eq!(open(2, 0, &[3, 2, 3], &[&[4], &zeros[1..]].concat(), &[]), None);
}

#[test]
fn headers_and_parcels_have_one_form() {
    use gyre::deal::{PARCEL_HEAD, Shape, deal, header_parses, parcel_fits};
    let shape = Shape {
        session: [7; 64],
        listed: vec![1, 2, 3, 4],
        spare: Vec::new(),
        objections: Vec::new(),
        f: 1,
        len: 24,
    };
    let dealing = deal(&shape, 2, &[1; 32], &[0; 4 * gyre::transport::SEAL_BYTES]);
    assert!(
        header_parses(&shape, &dealing.header)
            && !header_parses(&shape, &[&dealing.header[..], &[0]].concat())
    );
    let mut high = dealing.header.clone();
    high[256..259].fill(255);
    assert!(!header_parses(&shape, &high));
    // The header names each parcel below by its true digest.
    let fits = |parcel: &[u8]| {
        let header =
            [&gyre::hash::digest(gyre::message::OF_PARCEL, parcel)[..], &dealing.header[64..]].concat();
        parcel_fits(&shape, 2, 1, &header, parcel)
    };
    let mut parcel = dealing.parcels[..shape.parcel_len(2, 1)].to_vec();
    assert!(fits(&parcel) && !fits(&[&parcel[..], &[0]].concat()));
    parcel[PARCEL_HEAD..PARCEL_HEAD + 3].fill(255);
    assert!(!fits(&parcel));
}
