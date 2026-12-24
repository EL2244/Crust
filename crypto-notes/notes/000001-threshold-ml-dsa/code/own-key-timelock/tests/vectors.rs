//! Known answers. WRITE_VECTORS=1 writes the file anew.
mod common;
use common::{SALT, View};
use harness::Vectors;
use own_key_timelock::*;

#[test]
fn known_answers() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/known.txt");
    let head = "Seven parties, party 1 unkeyed, view 5, salt 09..09, chain 01..01, epoch 2, committee 03..03.\n\
        Label \"label\", message 22..22, fresh bytes 33..33. Keys and sealed messages are given by 32 bytes of SHAKE256.";
    let mut file = Vectors::open(path, head);
    for (name, rule) in [("in-view", Rule::InView), ("late", Rule::Late)] {
        let seeds = harness::seed::Seeds::Fixed("vectors");
        let v = View::new(seeds, rule, 7, 5, &[1]);
        file.bytes(&format!("{name} context"), &v.epoch.context(5));
        for j in [0, 2, 3, 4, 5, 6] {
            let entry = v.announced[j].unwrap();
            file.bytes(&format!("{name} root {j}"), &seeds.get::<32>("root", j, 0));
            file.bytes(&format!("{name} release {j}"), &v.releases[j]);
            file.bytes(&format!("{name} digest {j}"), &entry.digest);
            file.digest(&format!("{name} key {j}"), &entry.key);
        }
        let (zero, two) = (v.announced[0].unwrap(), v.announced[2].unwrap());
        let batch = |views: &[u64], salt, items: &[u8]| v.epoch.batch(0, views, salt, items).unwrap();
        file.bytes(&format!("{name} batch of key 0"), &batch(&[5], Some(SALT), &zero.key));
        file.bytes(&format!("{name} batch of digest 0"), &batch(&[5], None, &zero.digest));
        let pair = [zero.digest, two.digest].concat();
        file.bytes(
            &format!("{name} batch of digests 0 and 2 for views 5 and 6"),
            &batch(&[5, 6], None, &pair),
        );
        let table = v.table().unwrap();
        file.bytes(&format!("{name} D"), &table.digest());
        let mut bytes = seal(&table, b"label", &[0x22; 32], &[0x33; 64]);
        file.bytes(&format!("{name} e and h of slot 0"), &bytes[KEM_BYTES..SLOT_BYTES]);
        file.bytes(&format!("{name} w and v"), &bytes[bytes.len() - TAIL_BYTES..]);
        file.digest(&format!("{name} sealed"), &bytes);
        let verdicts = |set: &[usize], bytes: &[u8]| {
            let read = |r| open(&table, b"label", &v.votes(&table, set), bytes, r);
            format!("{:?}", [read(Reading::Plain), read(Reading::Deciding)])
                .replace(&format!("({:?})", [0x22; 32]), "")
        };
        file.text(&format!("{name} verdicts of 0 2 3 4 5"), &verdicts(&[0, 2, 3, 4, 5], &bytes));
        file.text(&format!("{name} verdicts of 0 2"), &verdicts(&[0, 2], &bytes));
        bytes[SLOT_BYTES - 1] ^= 1;
        file.text(&format!("{name} verdicts of 0 2, last bit of h flipped"), &verdicts(&[0, 2], &bytes));
        bytes[SLOT_BYTES - 1] ^= 1;

        // The refusals and their edges. The list holds the keyed parties, so its start holds the slots.
        let (keyed, t, slots) = ([0, 2, 3, 4, 5, 6], table.threshold(), table.slots());
        let changed = |places: &[(usize, u8)]| {
            let mut out = bytes.clone();
            places.iter().for_each(|&(at, byte)| out[at] = byte);
            out
        };
        let tags =
            |count| Vec::from_iter((1..=count).map(|i| (i * SLOT_BYTES - 1, !bytes[i * SLOT_BYTES - 1])));
        let word = |at, x: u16| changed(&[(at, x as u8), (at + 1, (x >> 8) as u8)]);
        let last = slots * SLOT_BYTES - 34;
        for (what, set, bytes) in [
            ("t releases", &keyed[slots - t..slots], bytes.clone()),
            ("t - 1 releases", &keyed[..t - 1], bytes.clone()),
            ("no release, one byte less", &[], bytes[..bytes.len() - 1].to_vec()),
            ("no release, one byte more", &[], [&bytes[..], &[0]].concat()),
            ("no release, an entry of 3328", &[], word(KEM_BYTES, 3328)),
            ("no release, an entry of 3329", &[], word(KEM_BYTES, 3329)),
            ("no release, a top bit", &[], changed(&[(KEM_BYTES + 31, 0x10)])),
            ("no release, a last entry of 3328", &[], word(last, 3328)),
            ("no release, a last entry of 3329", &[], word(last, 3329)),
            ("no release, the last bit", &[], word(last, 0x8000)),
            ("slots - t false tags and their releases", &keyed[..slots - t], changed(&tags(slots - t))),
            ("one more", &keyed[..slots - t + 1], changed(&tags(slots - t + 1))),
            ("t releases, another ciphertext changed", &keyed[1..t + 1], changed(&[(0, !bytes[0])])),
        ] {
            file.text(&format!("{name} verdicts of {what}"), &verdicts(set, &bytes));
        }
        // Party 0 posts the digest or the key of party 2, or a key that fails the check of FIPS 203.
        let mut unfit = zero;
        unfit.key[..2].fill(0xff);
        let posts = [Entry { digest: two.digest, ..zero }, Entry { key: two.key, ..zero }, unfit];
        for (what, post) in ["another digest", "another key", "an invalid key"].into_iter().zip(posts) {
            let mut announced = v.announced.clone();
            announced[0] = Some(post);
            let table = Table::for_rule(&v.epoch, 5, &SALT, &announced).unwrap();
            let bytes = seal(&table, b"label", &[0x22; 32], &[0x33; 64]);
            let given = Vec::from_iter((0..=t).map(|j| Some(v.releases[j])));
            let verdict = format!("{:?}", open(&table, b"label", &given, &bytes, Reading::Deciding));
            file.bytes(&format!("{name} D with {what} at party 0"), &table.digest());
            file.text(&format!("{name} verdict of 0 to t with {what}"), verdict.split('(').next().unwrap());
            announced[6] = None;
            let thin = Table::for_rule(&v.epoch, 5, &SALT, &announced).map(|t| t.threshold());
            file.text(&format!("{name} threshold with {what} and no post of party 6"), &format!("{thin:?}"));
        }
    }
    file.finish();
}
