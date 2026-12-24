//! Part A of key generation: the rules on items, lists, hellos and complaints (proofs/stateless-keygen.md, section 6).
use attacks_stateless::committee::{Committee, step};
use attacks_stateless::steps::*;
use attacks_stateless::{report, roomy};
use nunatak_stateless::keygen::seeds::{self, Bytes, Complaint, Listed};
use nunatak_stateless::keygen::wire::{Reply, Request};
use nunatak_stateless::oracle::Key;
use nunatak_stateless::{Abort, ext};

/// An honest coordinator runs to the end on a network that loses nothing. Gives its list and the key.
fn honest_run(c: &mut Committee) -> (Listed, Option<Vec<u8>>) {
    let (mut coordinator, mut wire) = (c.first(0), Wire::default());
    coordinator.settle(c, &mut |c, p, m| wire.carry(c, p, m), 0);
    (wire.list(), coordinator.coordinator.published().and_then(|key| key.ready(&c.purpose)))
}

/// Takes a value as the contribution of a dealer to a set, and says whether it meets the dealer's table.
fn take(c: &Committee, a: &PartA, bytes: &mut Bytes, dealer: usize, set: usize, b: Key) -> usize {
    bytes.put(dealer, set, &b);
    usize::from(seeds::entry(&c.pi, dealer, set, &b) == a.dealings[dealer].header.table[set])
}

/// The key from all contributions to a list.
fn key_of_bytes(c: &Committee, list: &Listed, bytes: &Bytes) -> Option<Vec<u32>> {
    key_of_seeds(&kd0(c, list), &all_seeds(&kd0(c, list), list, bytes))
}

/// Party 3 is corrupt, and the coordinator is honest. After the end party 3 signs a second hello, which holds the keys
/// of party 2 for the two dealers if copy is true, and asks each dealer to deal to it. It knows the body of this item,
/// so it has the pad, and tries it on the item for party 2.
fn second_hello(copy: bool) -> String {
    let mut c = Committee::new("a copied key", Some(3), false);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    let (list, ready) = honest_run(&mut c);
    let mut keys = [0, 1, 2, 3].map(|i| ext::kem_public(&seeds::kem_seed(&me.sigma, i, 1)));
    keys[3].clear();
    if copy {
        keys[..2].clone_from_slice(&a.hellos[2].keys[..2]);
    }
    let second = me.hello(1, keys);
    let (mut bytes, mut equal, mut opened) = (me.bytes(&list, &a.items(3), &[]), 0, 0);
    for i in [0, 1] {
        let again = deal(&mut c, i, std::slice::from_ref(&second)).items.remove(0);
        let (known, theirs) =
            (me.open(&a.item(i, 3).0, &a.item(i, 3).1).expect("its own item"), a.item(i, 2).1);
        let body: Vec<u8> = (0..96).map(|x| theirs.masked[x] ^ again.masked[x] ^ known[x]).collect();
        equal += usize::from(again.ct == theirs.ct);
        opened += take(&c, &a, &mut bytes, i, 3, contribution_in(&body, i, 2, 3));
    }
    let forged = forgery(ready, key_of_bytes(&c, &list, &bytes));
    format!("equal ciphertexts {equal} of 2, hidden contributions {opened} of 2, {forged}")
}

#[test]
fn a_copied_key() {
    roomy(|| {
        let nothing = "equal ciphertexts 0 of 2, hidden contributions 0 of 2, forgery false";
        report("a hello with the keys of party 2", &second_hello(true), nothing);
        report("a hello with keys of its own", &second_hello(false), nothing);
    })
}

/// No party is corrupt. After the end the network hands each party an item that a listed dealer made for another one,
/// or its own item if moved is false. A complaint shows the seed that opens the party's true item.
fn items_handed_on(moved: bool) -> String {
    let mut c = Committee::new("an item for another party", None, false);
    let a = PartA::of(&mut c);
    let (list, ready) = honest_run(&mut c);
    let (mut bytes, mut open) = (Bytes::default(), 0);
    for i in [0, 1] {
        for j in (0..4).filter(|&j| j != i) {
            let other = (0..4).find(|&o| o != i && o != j).expect("a third party");
            let item = a.item(i, if moved { other } else { j });
            if let Ok(Reply::Complaint(shown)) = c.ask(j, &listing(&list, vec![item], Vec::new())) {
                let body = open_with(&c.pi, &shown.seed, &a.item(i, j));
                let sets = (0..4).filter(|&l| l != i && l != j);
                let met: usize =
                    sets.map(|l| take(&c, &a, &mut bytes, i, l, contribution_in(&body, i, j, l))).sum();
                open += usize::from(met == 2);
            }
        }
    }
    format!("items open {open} of 6, {}", forgery(ready, key_of_bytes(&c, &list, &bytes)))
}

#[test]
fn an_item_for_another_party() {
    roomy(|| {
        report("items for another party", &items_handed_on(true), "items open 0 of 6, forgery false");
        report("each party's own items", &items_handed_on(false), "items open 0 of 6, forgery false");
    })
}

/// The coordinator lists these dealers and runs the three honest parties to the end. Party 3 forms the seeds from its
/// own contributions and items.
fn listed(dealers: &[usize]) -> Result<String, Refused> {
    let mut c = Committee::new("one dealer", Some(3), true);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    let list = a.list(dealers);
    let end = run(&mut c, &a, &list, [0, 1, 2])?;
    let s = key_of_bytes(&c, &list, &me.bytes(&list, &a.items(3), &[]));
    Ok(format!("honest commits {}, {}", end.commits.len(), forgery(end.ready(&c), s)))
}

#[test]
fn a_list_of_the_cheater_alone() {
    roomy(|| {
        report("the list of party 3 alone", &outcome(listed(&[3])), "party 0 answers List with Order");
        report("the list of parties 0 and 3", &outcome(listed(&[0, 3])), "honest commits 3, forgery false");
    })
}

/// Party 3 shows each dealer the hello of party 2, with the key that party 2 made for party 3 at the dealer's place if
/// moved is true. It then deals false bytes to party 2 on a list that names it, and the complaint shows the seed of
/// that key. An honest coordinator makes the key afterwards.
fn key_at_another_place(moved: bool) -> String {
    let mut c = Committee::new("a key at another place", Some(3), false);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    let mut dealt = Vec::new();
    for i in [0, 1] {
        let mut shown = a.hellos[2].clone();
        shown.keys.swap(i, if moved { 3 } else { i });
        let d = deal(&mut c, i, &[shown]);
        dealt.extend(d.items.into_iter().map(|item| (d.header.clone(), item)));
    }
    let mut lie = a.dealings[3].clone();
    lie.items.iter_mut().for_each(|item| item.masked[0] ^= 1);
    me.resign(&mut lie);
    let item = (lie.header.clone(), lie.items[2].clone());
    let Ok(Reply::Complaint(shown)) = c.ask(2, &listing(&a.list(&[0, 3]), vec![item], Vec::new())) else {
        panic!("no complaint")
    };
    let (list, ready) = honest_run(&mut c);
    let (mut bytes, mut opened) = (me.bytes(&list, &a.items(3), &[]), 0);
    for item in &dealt {
        let (i, body) = (item.0.from, open_with(&c.pi, &shown.seed, item));
        opened += take(&c, &a, &mut bytes, i, 3, contribution_in(&body, i, 2, 3));
    }
    let forged = forgery(ready, key_of_bytes(&c, &list, &bytes));
    format!("items dealt {}, hidden contributions {opened} of 2, {forged}", dealt.len())
}

#[test]
fn a_key_of_another_place() {
    roomy(|| {
        let (none, own) = ("items dealt 0", "items dealt 2");
        let nothing = |dealt| format!("{dealt}, hidden contributions 0 of 2, forgery false");
        report("the key for party 3 at the dealer's place", &key_at_another_place(true), &nothing(none));
        report("each key at its own place", &key_at_another_place(false), &nothing(own));
    })
}

/// Party 3 answers the list of an honest coordinator with a complaint of dealer 0, on the true item for this party and
/// with its own seed for that dealer, and then falls silent.
fn complaint_on_the_item_for(receiver: usize) -> String {
    let mut c = Committee::new("a complaint on another item", Some(3), false);
    let (me, a) = (c.insider(), PartA::of(&mut c));
    let (header, item) = a.item(0, receiver);
    let seed = seeds::kem_seed(&me.sigma, 0, 0);
    let complaint = Complaint { by: 3, accused: 0, header: Some(header), forward: None, item, seed };
    let mut coordinator = c.first(0);
    let mut complained = false;
    let mut net = |c: &mut Committee, p: usize, m: &[u8]| match step(m) {
        _ if p != 3 => c.carry(p, m),
        _ if complained => Err(Abort::Link),
        Request::List { .. } => {
            complained = true;
            me.says(m, Reply::Complaint(Box::new(complaint.clone())))
        }
        _ => c.carry(p, m),
    };
    let end = coordinator.outcome(&mut c, &mut net, 0);
    let named: Vec<usize> = (0..4).filter(|&i| coordinator.coordinator.named()[i]).collect();
    format!("named {named:?}, {end}")
}

#[test]
fn a_complaint_on_an_item_for_another_party() {
    roomy(|| {
        let end = "named [], ends in 15 rounds, one key at all honest parties true";
        report("a complaint on the item for party 1", &complaint_on_the_item_for(1), end);
        report("a complaint on its own true item", &complaint_on_the_item_for(3), end);
    })
}
