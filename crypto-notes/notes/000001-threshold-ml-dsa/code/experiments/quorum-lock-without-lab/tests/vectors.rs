//! A build with no feature deals, loads, locks and opens, with the bytes of the vectors at four parties.
use harness::vectors::{digest as short, read};
use harness::{hex, unhex};
use quorum_lock::{Params, Vote, deal, digest, load, open};

#[test]
fn one_instance_meets_the_vectors() {
    let lines = read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../quorum-lock/vectors/quorum-lock.txt"));
    let line = |name: &str| lines.iter().find(|line| line.0 == name).expect("a line").1.clone();
    let bytes = |name: &str| unhex(&line(name));
    let (instance, message) = (bytes("instance").try_into().unwrap(), bytes("message"));
    let (seeds, payloads) = (bytes("seeds"), bytes("payloads"));
    let (seeds, payloads) = (seeds.as_chunks::<32>().0, payloads.as_chunks::<32>().0);
    let p = Params::new(4, 32).unwrap();
    let stored = deal(&p, &instance, &bytes("seed of the dealer").try_into().unwrap()).unwrap();
    assert_eq!(hex(&stored[0]), line("share 1"));
    let lock = |i: usize| load(&p, &instance, i, &stored[i])?.lock(&message, &payloads[i], &seeds[i]);
    let mut sent: Vec<_> = (0..4).map(|i| lock(i).unwrap()).collect();
    assert_eq!(hex(&short(&sent.concat())), line("votes digest"));
    let late = Vote::decode(&p, &std::mem::take(&mut sent[3])).unwrap();
    let opened = open(&p, &instance, &message, &sent).unwrap();
    assert!(
        (0..3).all(|i| opened.payloads[i].as_deref() == Some(&payloads[i][..]))
            && opened.payloads[3].is_none()
    );
    let last = late.decrypt(&digest(&instance, &message), 3, &opened.keys);
    assert_eq!(last.as_deref(), Some(&payloads[3][..]));
}
