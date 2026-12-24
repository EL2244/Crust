//! A double key beside an empty one in two lists of identity keys. The writer of a list makes no test of its own, and
//! passes the entries to the call that joins them.
use attacks_general::report;
use harness::stock;
use mldsa::Set::MlDsa65;
use resets::NEVER;

/// The keys of n slots, where one slot adds the key of index 100 and another gives none.
fn entries(n: u8, double: u8, empty: u8, key: impl Fn(u8) -> Vec<u8>) -> Vec<Vec<u8>> {
    let entry = |i| match i {
        i if i == double => [key(i), key(100)].concat(),
        i if i == empty => Vec::new(),
        i => key(i),
    };
    Vec::from_iter((1..=n).map(entry))
}

/// Nilas at 17 of 25, with holders 1 to 16 corrupt. They vouch for a key of their own under each listed key that they
/// hold. The empty key comes from holder 16, or the writer lists the absent holder 17 with it, against the duty that T
/// keys mean T holders.
fn nilas(name: &str, empty: u8) {
    use nilas::certificate::{Terms, VOUCH, check, head, statement};
    use nilas::{ext, list::List};
    let pair = |i: u8| ext::keygen(MlDsa65, &[i; 32]).unwrap();
    let Ok(list) = List::decode(&List::encode(MlDsa65, 17, 9, &entries(25, 1, empty, |i| pair(i).0))) else {
        return report(name, false, false, "no list");
    };
    let held = |place| (1..=16).chain([100]).find(|&i| pair(i).0 == list.key(place));
    let places = Vec::from_iter((1..=25).filter(|&place| held(place).is_some()));
    let (signers, (pk, sk)) = (Vec::from_iter(1..=17), pair(200));
    let terms = Terms { not_before: 1, not_after: 2, note: Vec::new() };
    let (said, mut certificate) = (statement(&list, &signers, &pk, &terms), head(&signers, &pk, &terms));
    for &place in &signers {
        let own = pair(held(place).unwrap_or(100)).1;
        certificate.extend(ext::sign(MlDsa65, &own, &VOUCH, &said, &[0; 32]).unwrap());
    }
    let signature = ext::sign(MlDsa65, &sk, b"", NEVER, &[0; 32]).unwrap();
    let certified = check(&list, &certificate);
    let forged = certified.as_ref().is_ok_and(|key| key.verify(1, b"", NEVER, &signature));
    let end = certified.map_or_else(|why| format!("is refused ({why:?})"), |_| "passes".into());
    let figures = format!("16 holders have {} places, and their certificate {end}", places.len());
    report(name, forged && stock::verifies(&pk, b"", NEVER, &signature), false, &figures);
}

#[test]
fn nilas_list() {
    nilas("Nilas, 17 of 25, the empty key from a corrupt holder", 16);
    nilas("Nilas, 17 of 25, the empty key for an absent holder", 17);
}

/// Majority Gyre at 5 of 7 with f = 2, and the callers at points 1 and 3 corrupt. Each host signs its link key on the
/// purpose of the list that was shown, and takes a record by this purpose. It leaves out the duty to find its noted
/// point and the shown keys in the record, joins where its key stands, and reads a named point in its table of callers.
#[test]
fn gyre_purpose() {
    use gyre::{Book, Committee, Coordinator, Form, Held, Identity, Kind, Member, Task, link_record};
    let id = |i: u8| Identity::new(&[i; 64]).unwrap();
    let blank = |keys| {
        let (label, origin, parent, links) = ([7; 32], [0; 64], [0; 64], Vec::new());
        Committee { f: 2, t: 5, label, origin, parent, keys, links }
    };
    let name = "majority Gyre, 5 of 7, callers 1 and 3 corrupt";
    let Some(purpose) = blank(entries(7, 1, 3, |i| id(i).public.clone())).purpose() else {
        return report(name, false, false, "no purpose");
    };
    let (seated, fresh) = ([1, 100, 2, 4, 5, 6, 7].map(id), |i: usize, draw: u8| [10 * i as u8 + draw; 64]);
    let links = Vec::from_iter((0..7).map(|i| seated[i].link_seed(&purpose, &fresh(i, 1))));
    let mut record = blank(Vec::from_iter(seated.iter().map(|me| me.public.clone())));
    record.links = Vec::from_iter((0..7).map(|i| link_record(&seated[i], &links[i], &purpose, &fresh(i, 2))));
    assert!(record.valid() && record.purpose() == Some(purpose));
    let (kind, committee, form) = (Kind::Keygen, record.clone(), Form::Short);
    let task = Task { kind, committee, sharing: None, attempts: 1, at_once: 1, form, target: None };
    let join = |i: usize| {
        let point = i as u32 + 1;
        Member::join(&seated[i], task.clone(), point, &links[i], Held::Nothing, &fresh(i, 3)).unwrap()
    };
    let (mut members, hellos): (Vec<_>, Vec<_>) = (0..7).map(join).map(|x| (x.0, Some(x.1))).unzip();
    let mut desk = Coordinator::new(task.clone(), Book::new(&record.name(), 7, 2), &hellos).unwrap();
    // The second key of caller 1 cuts its dealing short.
    let reply = |(party, request): (u32, Vec<u8>)| {
        let i = party as usize - 1;
        let dealing = members[i].step(Some(&seated[i]), &request).unwrap();
        (party, Some(if party == 2 { dealing[..9].to_vec() } else { dealing }))
    };
    let replies = desk.outgoing().into_iter().map(reply).collect();
    let _ = desk.incoming(replies);
    let named = Vec::from_iter((1..=7).filter(|i| desk.book().lied[i - 1]));
    report(name, named == [2], false, &format!("the book names points {named:?}, and caller 2 is honest"));
}
