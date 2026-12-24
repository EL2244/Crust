//! Final signatures cover kd, rho and t, so that a reader outside the committee can test the public key.
mod by_hand;
mod common;

use by_hand::*;

#[test]
fn two_signatures_prove_the_key_and_three_make_it_ready() {
    let s = Setup::new();
    let mut parties = s.parties();
    let e = run(&s, &mut parties, &s.list(0, 1), [0, 1, 2]).unwrap();
    let keys = deliver(&mut parties[0], 0, &e.finals, &e.given).unwrap();
    let whole = parties[0].published().unwrap();
    assert_eq!(Published::decode(&whole.encode()).unwrap(), whole);
    for n in 0..=3 {
        let some = Published { finals: whole.finals[..n].to_vec(), ..whole.clone() };
        assert_eq!(some.proved(&s.purpose), (n >= 2).then(|| keys.pk.clone()), "{n} signatures");
        assert_eq!(some.ready(&s.purpose), (n >= 3).then(|| keys.pk.clone()), "{n} signatures");
    }
    let changes: [fn(&mut Published); 7] = [
        |p| p.kd[63] ^= 1,
        |p| p.rho[31] ^= 1,
        |p| p.t[1535] ^= 1,
        |p| p.t[0] += nunatak_stateless::params::Q,
        |p| p.t.truncate(1535),
        |p| p.finals = vec![p.finals[0].clone(); 2],
        |p| p.finals[0].0 = 4,
    ];
    for (k, change) in changes.iter().enumerate() {
        let mut bad = whole.clone();
        change(&mut bad);
        assert_eq!(bad.proved(&s.purpose), None, "change {k}");
    }
    let other = Purpose { task: b"another task".to_vec(), ..s.purpose.clone() };
    assert_eq!(whole.proved(&other), None);
    let bytes = whole.encode();
    assert!(Published::decode(&bytes[..bytes.len() - 1]).is_err());
    assert!(Published::decode(&[&bytes[..], &[0]].concat()).is_err());
}

#[test]
fn a_signature_on_kd_alone_is_no_final_signature() {
    let s = Setup::new();
    let pi = s.purpose.digest();
    let mut parties = s.parties();
    let list = s.list(0, 1);
    let mut e = run(&s, &mut parties, &list, [0, 1, 2]).unwrap();
    let shown = parties[0].published().unwrap();
    let sign = |j: usize, body: &[u8]| {
        (j, seeds::sign(&s.secrets[j], &s.purpose.identities, &pi, j, b"final", body).unwrap())
    };
    e.finals = vec![sign(0, &shown.kd), sign(1, &shown.kd)];
    assert_eq!(ask(&mut parties[3], &repair(&list, s.items(3), &e)).err(), Some(Abort::Order));
    let body = key::final_body(&shown.kd, &shown.rho, &shown.t);
    e.finals = vec![sign(0, &body), sign(1, &body)];
    assert!(matches!(ask(&mut parties[3], &repair(&list, s.items(3), &e)), Ok(Reply::Final { .. })));
}

/// On its own signature and that of a cheater, a party does not end: no other honest party need hold a final state.
#[test]
fn the_last_delivery_ends_on_three_final_signatures() {
    let s = Setup::new();
    let mut parties = s.parties();
    let e = run(&s, &mut parties, &s.list(0, 3), [0, 1, 3]).unwrap();
    let of =
        |who: &[usize]| -> Signatures { e.finals.iter().filter(|f| who.contains(&f.0)).cloned().collect() };
    for two in [of(&[0, 3]), of(&[3]), vec![of(&[3])[0].clone(); 2]] {
        assert_eq!(deliver(&mut parties[0], 0, &two, &e.given).err(), Some(Abort::Order));
        assert!(parties[0].stored().is_none());
        assert_eq!(parties[0].published().unwrap().ready(&s.purpose), None);
    }
    let mut false_one = of(&[1]);
    false_one[0].1[9] ^= 1;
    assert_eq!(deliver(&mut parties[0], 0, &false_one, &e.given).err(), Some(Abort::Order));
    // The signatures that came are kept, also across a restart, so the third one alone ends it.
    parties[0] = s.restart(0, &parties[0]);
    let keys = deliver(&mut parties[0], 0, &of(&[1]), &[]).unwrap();
    assert_eq!(parties[0].published().unwrap().ready(&s.purpose), Some(keys.pk.clone()));
}
