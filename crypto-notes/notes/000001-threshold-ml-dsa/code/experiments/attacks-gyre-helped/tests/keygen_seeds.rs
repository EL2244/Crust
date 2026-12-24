//! Seeds that are read after a key generation, beside its recording (specification, sections 8 and 12). The run is
//! real and honest. The reader holds the recorded messages and the named seeds or files, and nothing else.
#[path = "support/keygen.rs"]
mod support;
use attacks_gyre_helped::judge::{KEY, NO_KEY, key, report};
use attacks_gyre_helped::world::Keys;
use gyre_helped::ext::{CIPHERTEXT_BYTES as CT, KEY_BYTES, decapsulate, encapsulate};
use gyre_helped::hash::{short, stream};
use gyre_helped::key::N1;
use gyre_helped::keygen::{Committee, Party, Step};
use gyre_helped::links::pair_key;
use gyre_helped::pack::point;
use support::*;

fn recorded(c: &Committee) -> (Keys, Record) {
    let mut parties = start(c, &first(c.parties())).unwrap();
    let record = drive(c, &mut parties, &mut same, &mut same).unwrap();
    (keys_of(&mut parties), record)
}

/// Whether the secrets that the reader gets from the ciphertexts 0 to 1 and 1 to 0 give the pair key of these helpers.
fn pair(secret: impl Fn(usize, &[u8]) -> [u8; 32]) -> &'static str {
    let c = Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap();
    let (keys, record) = recorded(&c);
    let sent = |p: usize| &at(&record, p, Step::Start).1[1 + KEY_BYTES..][..CT];
    let found = pair_key(
        b"gyre-helped/pair",
        &name(&c, &list(&first(6))),
        0,
        1,
        (&secret(1, sent(0)), &secret(0, sent(1))),
    );
    if found == keys.helpers[0].peers()[1] { "the pair key" } else { "nothing" }
}

#[test]
fn the_lasting_seeds_of_both_ends_give_the_pair_key() {
    report("both lasting seeds", pair(|p, ct| decapsulate(&lasting(p), ct).unwrap()), "the pair key");
    report("one lasting seed", pair(|p, ct| decapsulate(&lasting(9 * p), ct).unwrap()), "nothing");
}

/// A party of another design, as a stand-in: it decapsulates what a peer sends it, and writes a file.
struct Other {
    seed: [u8; 64],
    hashes: bool,
}

impl Other {
    fn file(&self, from_peer: &[u8]) -> [u8; 32] {
        let secret = decapsulate(&self.seed, from_peer).unwrap();
        if self.hashes { short(b"other", &[&secret]) } else { secret }
    }
}

// Helpers 0 and 1 also take part in the other design. A corrupt peer there sends each the recorded ciphertext that
// was made for it, and the reader gets the two files.
#[test]
fn a_design_that_stores_its_secrets_as_they_are_gives_the_pair_key() {
    let play = |machines: [usize; 2], hashes: bool| {
        let hosts = machines.map(|x| Other { seed: lasting(x), hashes });
        pair(|p, replayed| hosts[p].file(replayed))
    };
    report("one key for both designs, secrets stored as they are", play([0, 1], false), "the pair key");
    report("one key for both designs, a hash stored", play([0, 1], true), "nothing");
    report("a key for each design", play([50, 51], false), "nothing");
}

/// The seeds of party p as the reader holds them: true, or zeros as a guess.
fn seeds(p: usize, own: bool, seed: bool) -> ([u8; 64], [u8; 32]) {
    (if own { lasting(p) } else { [0; 64] }, if seed { fresh(p) } else { [0; 32] })
}

/// Setting B with five helpers, two of which may be corrupt. The reader forms the run keys of the named helpers with
/// the holders again, by the hashes of section 3, and takes the masks off the last messages of these helpers.
fn helpers(read: &[usize], own: bool, seed: bool) -> &'static str {
    let c = Committee::setting_b(3, 2, 5, 2, 1, 1).unwrap();
    let ((keys, record), name) = (recorded(&c), name(&c, &list(&first(8))));
    let point_of = |&a: &usize| {
        let (held, (mut kem, mut coins)) = (seeds(a, own, seed), ([0; 64], [0; 32]));
        let mut drawn = stream(b"gyre-helped/link-seeds", &[&held.1, &held.0, &name]);
        drawn.squeeze(&mut kem);
        drawn.squeeze(&mut coins);
        // Holder j is party 5 + j, and stands at place 4 + j among the parties other than helper a.
        let run = |j: usize| {
            let peer = &at(&record, a, Step::Keys).0[(4 + j) * (KEY_BYTES + CT)..][..KEY_BYTES];
            let number = (5 + j as u32).to_le_bytes();
            let coin = short(b"gyre-helped/link-coins", &[&coins, &held.0, peer, &[1], &number]);
            let taken = &at(&record, a, Step::Ciphers).0[(4 + j) * (CT + 32)..][..CT];
            let secrets = (encapsulate(peer, &coin).unwrap().1, decapsulate(&kem, taken).unwrap());
            pair_key(b"gyre-helped/run", &name, a, 5 + j, (&secrets.0, &secrets.1))
        };
        unmask(&c, a, &[0, 1], run, &name, at(&record, a, Step::Products).1)
    };
    let (points, nodes): (Vec<_>, Vec<_>) = read.iter().map(|a| (point_of(a), point(*a))).unzip();
    key(keys.public.pk(), &columns_at(0, &nodes, &Vec::from_iter(points.iter().map(|l| &l[..N1]))))
}

#[test]
fn both_seeds_of_h_plus_1_helpers_give_the_key() {
    report("setting B, both seeds of three helpers", helpers(&[0, 2, 4], true, true), KEY);
    report("setting B, both seeds of two helpers", helpers(&[0, 2], true, true), NO_KEY);
    report("setting B, lasting seeds alone", helpers(&[0, 2, 4], true, false), NO_KEY);
    report("setting B, fresh seeds alone", helpers(&[0, 2, 4], false, true), NO_KEY);
}

/// Setting A at 3 of 5. The reader runs party 2 again on both seeds and its recorded messages.
#[test]
fn both_seeds_of_a_party_give_its_keys_again() {
    let c = Committee::setting_a(5, 3, 1, 1).unwrap();
    let (keys, record) = recorded(&c);
    let mut party = Party::new(&c, 2, &TASK, list(&first(5)), &lasting(2), &fresh(2)).unwrap();
    record[2].iter().for_each(|x| assert_eq!(party.round(&x.1).as_ref(), Ok(&x.2)));
    let (p, guard) = (&keys.public, [0; 32]);
    let holder = party.holder_key().unwrap().store(p, &guard) == keys.holders[2].store(p, &guard);
    let helper = party.helper_key().unwrap().store(p, &guard) == keys.helpers[2].store(p, &guard);
    report(
        "setting A, both seeds",
        if holder && helper { "both key files" } else { "less" },
        "both key files",
    );
}
