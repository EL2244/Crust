//! Writes to a store (specs/glaze.md, section 11; specs/glaze-keygen.md, section 5). No crate holds a host, so Host
//! stands for one: a load tests its tag, under a secret key, and then calls the crate. The plays on changed strings
//! have no such tag.
//! Sessions are those of glaze, with its block sizes and proofs, on dealt coins.
use attacks_glaze::loads::*;
use attacks_glaze::plain::{self, World};
use glaze::dealer;
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::list::{self, Entry, List};
use glaze::session::{self, Key, Signer};
use glaze_keygen::run::{KeyGen, Next, Relay};
use glaze_keygen::{Alone, store};
use harness::seed::Seeds;
use mldsa::ring;

/// How a host keeps its store.
#[derive(Clone, Copy, PartialEq)]
enum Kept {
    /// With no tag, so that the crate alone judges a load.
    Bare,
    Tagged,
    /// The two guards of specs/definitions.md: a refused load stops the host for good, or the bytes are encrypted.
    Stopping,
    Sealed,
}

struct Host<'a> {
    /// The stored bytes, with the tag at their end.
    disk: Vec<u8>,
    kept: Kept,
    call: &'a dyn Fn(&[u8]) -> bool,
    stopped: bool,
    loads: usize,
}

fn tagged(key: &[u8; 32], body: &[u8]) -> Vec<u8> {
    [body, &plain::digest("attacks-glaze/tag", &[key, body])].concat()
}

impl<'a> Host<'a> {
    fn new(body: &[u8], kept: Kept, call: &'a dyn Fn(&[u8]) -> bool) -> Host<'a> {
        let mut host = Host { disk: Vec::new(), kept, call, stopped: false, loads: 0 };
        host.disk = tagged(&Host::key(0), &host.cipher(body));
        host
    }

    fn key(which: u64) -> [u8; 32] {
        harness::seed::fixed("attacks-glaze/host", which)
    }

    fn cipher(&self, bytes: &[u8]) -> Vec<u8> {
        let mut stream = vec![0; bytes.len()];
        if self.kept == Kept::Sealed {
            Draw::new("attacks-glaze/seal", &[&Host::key(1)]).fill(&mut stream);
        }
        bytes.iter().zip(stream).map(|(a, b)| a ^ b).collect()
    }

    fn load(&mut self) -> bool {
        let body = &self.disk[..self.disk.len() - 64];
        let fits = self.kept == Kept::Bare || tagged(&Host::key(0), body) == self.disk;
        let passes = !self.stopped && fits && (self.call)(&self.cipher(body));
        (self.stopped, self.loads) = (!passes && self.kept == Kept::Stopping, self.loads + 1);
        passes
    }
}

/// The writer reads no byte. At each place it writes one value after the other, small ones first, until a load passes.
fn read(host: &mut Host, places: impl Iterator<Item = usize>) -> Result<Vec<u8>, String> {
    let one = |at: usize| {
        let mut values = (0..256).map(|x: i32| (if x % 2 == 0 { x / 2 } else { -(x + 1) / 2 }) as u8);
        values.find(|&v| (host.disk[at] = v, host.load()).1)
    };
    places.map(one).collect::<Option<_>>().ok_or("no value passes at one place, and the read ends".into())
}

/// A key at 8 of 8 with a list, and the entries of its plain row.
fn listed() -> (List, Public, Vec<Entry>) {
    let list = List::new(&list::row(17).expect("a row"), &[17, 112], &[]).expect("a list");
    let proof = glaze_proof::Params::level192();
    let (public, mut rows) =
        (0..8).find_map(|s| dealer::deal_listed(&list, proof, &[s; 32]).ok()).expect("a deal");
    (list, public, rows.swap_remove(1))
}

/// Share, rest, kappa and keys, in the bytes that the digest reads.
fn secrets(e: &Entry) -> [Vec<u8>; 4] {
    let values = |x: &Ints| x.as_flattened().iter().flat_map(|v| v.to_le_bytes()).collect();
    [
        values(&e.share),
        values(&e.rest),
        e.kappa.iter().flat_map(|v| v.to_le_bytes()).collect(),
        e.pairs.concat(),
    ]
}

/// Whether these bytes and the digest after them load as the entry of party 0.
fn loads(list: &List, public: &Public, b: &[u8]) -> bool {
    let value = |b: &[u8]| i64::from_le_bytes(b.try_into().expect("8 bytes"));
    let values =
        |b: &[u8]| b.chunks(2048).map(|p| std::array::from_fn(|i| value(&p[8 * i..8 * i + 8]))).collect();
    let (share, rest) = (values(&b[..22528]), values(&b[22528..45056]));
    let kappa =
        std::array::from_fn(|t| i32::from_le_bytes(b[45056 + 4 * t..][..4].try_into().expect("4 bytes")));
    let pairs = b[45568..45824].chunks(32).map(|k| k.try_into().expect("32 bytes")).collect();
    let (kappa, digest, set) =
        (Box::new(kappa), Box::new(b[45824..].try_into().expect("64 bytes")), (0..8).collect());
    let e =
        Entry { version: list::VERSION, id: 0, row: 112, set, share, rest, scale: 1, kappa, pairs, digest };
    list::load(&session::key_name(public), list, e).is_ok()
}

/// The low bytes of s_1 in the entry of party 0 and seven corrupt shares give the key.
fn entry(kept: Kept) -> Result<String, String> {
    let (list, public, all) = listed();
    let call = |b: &[u8]| loads(&list, &public, b);
    let mut host = Host::new(&[&secrets(&all[0]).concat()[..], &all[0].digest[..]].concat(), kept, &call);
    let low = read(&mut host, (0..1280).map(|x| 8 * x))?;
    let first: Ints = low.chunks(256).map(|p| std::array::from_fn(|i| p[i] as i8 as i64)).collect();
    let key = all[1..].iter().fold(first.clone(), |sum, x| plus(&sum, 1, &x.share));
    let right = agree(&first, &all[0].share[..5], 1 << 30);
    Ok(format!("{right} of 1280 values of s_1 in {} loads, {}", host.loads, verdict(&public.pk, &key)))
}

fn words(r: Result<String, String>) -> String {
    r.unwrap_or_else(|why| why)
}

#[test]
fn writer_reads_an_entry_under_its_digest() {
    stored("blind writes to an entry under its digest", &words(entry(Kept::Bare)));
}

#[test]
fn writer_reads_an_entry_under_a_tag() {
    stored("blind writes to an entry under a tag", &words(entry(Kept::Tagged)));
    stored("blind writes to an entry at a host that stops", &words(entry(Kept::Stopping)));
}

/// Party 1 writes its own share, rest and kappa, with new keys, as the entry of party 0. It forms the digest, and a tag
/// under a key of its own.
#[test]
fn writer_replaces_an_entry() {
    let (list, public, mut all) = listed();
    let (call, before) =
        (|b: &[u8]| loads(&list, &public, b), [&secrets(&all[0]).concat()[..], &all[0].digest[..]].concat());
    all[1].pairs = (1..9).map(|x| [x; 32]).collect();
    let (name, parts) = (session::key_name(&public), secrets(&all[1]));
    let numbers: [&[u8]; 6] = [&name, &[list::VERSION], &[0], &[112], &[255, 0, 0, 0], &[1, 0, 0, 0]];
    let digest = plain::digest("glaze/entry", &[&numbers[..], &parts.each_ref().map(|x| &x[..])].concat());
    for (name, kept) in [("its digest", Kept::Bare), ("a tag", Kept::Tagged)] {
        let mut host = Host::new(&before, kept, &call);
        let first = host.load();
        host.disk = tagged(&[9; 32], &[&parts.concat()[..], &digest].concat());
        stored(
            &format!("an entry replaced whole, under {name}"),
            &format!("loads before: {first}, after: {}", host.load()),
        );
    }
}

/// What a run of key generation leaves.
struct Made {
    description: Vec<u8>,
    kid: [u8; 64],
    /// The bytes before the secrets in a string: the party's number and the record.
    head: usize,
    strings: Vec<Vec<u8>>,
    certificate: Vec<u8>,
}

impl Made {
    fn new(rows: [u8; 2], sets: &[u32], seeds: Seeds) -> Made {
        let row = list::row(rows[0]).expect("a row");
        let own: Vec<[u8; 64]> = (0..row.n).map(|i| seeds.get("party", i, 0)).collect();
        let keys: Vec<_> = own.iter().map(store::enrol).collect();
        let description =
            store::describe(&List::new(&row, &rows, sets).expect("a list"), 192, &keys).expect("keys");
        let run = |count: u32| {
            let start =
                |i: usize| KeyGen::start(&own[i], i, &description, count, &seeds.get("run", i, count.into()));
            let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..row.n).map(|i| start(i).expect("a run")).unzip();
            let (mut relay, mut disks) = (Relay::new(&description).ok()?, Vec::new());
            for _ in 0..4 {
                let replies = relay.round(&std::mem::take(&mut sent)).ok()?;
                let next: Vec<_> = std::thread::scope(|scope| {
                    let each = std::mem::take(&mut runs).into_iter().zip(&replies);
                    let steps: Vec<_> = each.map(|(k, m)| scope.spawn(move || k.reply(m, &Alone))).collect();
                    steps.into_iter().map(|step| step.join().expect("a step ends")).collect()
                });
                for step in next {
                    match step.ok()? {
                        Next::Send(k, out) => (runs.push(*k), sent.push(out)).0,
                        Next::Certify { record, stored, message } => {
                            (disks.push((record, stored)), sent.push(message)).0
                        }
                    }
                }
            }
            Some((disks, relay.round(&sent).ok()?.swap_remove(0)))
        };
        let (disks, certificate) = (1..5).find_map(run).expect("a key passes its check");
        let (kid, head) = (store::kid(&disks[0].0), 2 + disks[0].0.len());
        Made { description, kid, head, strings: disks.iter().map(|d| d.1.to_vec()).collect(), certificate }
    }

    fn load(&self, party: usize, string: &[u8]) -> Result<store::Store, String> {
        let loaded = store::load(&self.description, (&self.kid, party), string, &self.certificate);
        loaded.map_err(|why| format!("load refuses, {why:?}"))
    }

    fn key(&self, party: usize, string: &[u8], row: u8, set: u32) -> Result<Key, String> {
        let keys = self.load(party, string)?.keys(&[(row, &members(set))], &Alone);
        Ok(keys.map_err(|why| format!("keys refuses, {why:?}"))?.take(0).expect("a key"))
    }

    /// One release of a set in which one party loads this string.
    fn release(
        &self,
        row: u8,
        set: u32,
        party: usize,
        string: &[u8],
        pool: u64,
    ) -> Result<(World, Shown), String> {
        let group = self.load(0, &self.strings[0])?.record().group(row, None).expect("a plain row");
        let key = |i: usize| self.key(i, if i == party { string } else { &self.strings[i] }, row, set);
        let keys = members(set).into_iter().map(key).collect::<Result<Vec<_>, _>>()?;
        let mut s: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
        let w = World {
            group,
            stores: Vec::new(),
            set: members(set),
            seeds: Seeds::Fixed("attacks-glaze/store"),
        };
        let shown = release(&w, &mut s, &mut { pool }).map_err(|why| format!("{why:?}"))?;
        Ok((w, shown))
    }

    /// The pair key of a corrupt party with another one, from its string.
    fn pair(&self, corrupt: usize, other: usize) -> [u8; 32] {
        let at = self.head + 32 * (other - usize::from(other > corrupt));
        self.strings[corrupt][at..at + 32].try_into().expect("32 bytes")
    }
}

/// The string of party 6 at 5 of 7, where all sets serve. Its secrets and four corrupt stores give the key. From an
/// encrypted string the writer gets the ciphertext, which meets the secrets at about three places by chance.
fn string(kept: Kept) -> Result<String, String> {
    let made = Made::new([1, 101], &[], Seeds::Fixed("attacks-glaze/store-five"));
    let call = |b: &[u8]| made.load(6, b).is_ok();
    let mut host = Host::new(&made.strings[6], kept, &call);
    let body = read(&mut host, made.head..made.strings[0].len())?;
    // The number and the record are public.
    let copy = [&[6, 0], &made.strings[0][2..made.head], &body].concat();
    let right = body.iter().zip(&made.strings[6][made.head..]).filter(|(a, b)| a == b).count();
    let told = format!("{right} of {} secret bytes in {} loads", body.len(), host.loads);
    let taken =
        made.key(6, &copy, 101, 0b100_1111).map_err(|_| format!("{told}, and the copy does not load"))?;
    let own = (0..4).map(|i| made.key(i, &made.strings[i], 101, 0b100_1111).expect("a key"));
    let sum = own.fold(taken.share.clone(), |sum, k| plus(&sum, 1, &k.share));
    let s1: Ints = sum[..5].iter().map(|p| p.map(|x| x / 6)).collect();
    Ok(format!("{told}, {}", verdict(&made.load(0, &made.strings[0])?.record().public().pk, &s1)))
}

#[test]
fn writer_reads_a_string() {
    stored("blind writes to a string under a tag", &words(string(Kept::Tagged)));
    stored("blind writes to a string at a host that stops", &words(string(Kept::Stopping)));
    stored("blind writes to an encrypted string", &words(string(Kept::Sealed)));
}

/// 8 of 12 with four listed sets, each of seven cheaters and one honest party. A string holds each share modulo q in
/// 23 bits. With bits j to j + 2 of each value flipped, 15 z shows these bits, as in tests/loads_shares.rs. The honest
/// share is 60 s less the shares of the cheaters, so four releases give s modulo 4096.
fn flipped(flip: bool) -> Result<String, String> {
    let sets = [8, 9, 10, 11].map(|h| 0b111_1111 | 1 << h);
    let made = Made::new([4, 104], &sets, Seeds::Fixed("attacks-glaze/store-eight"));
    let mut left: Vec<Vec<i64>> = vec![(-4096..4096).collect(); 1280];
    for (party, j) in [(8, 2), (9, 5), (10, 8), (11, 11)] {
        let (set, mut string) = (sets[party - 8], made.strings[party].clone());
        for bit in (0..1280).flat_map(|x| (j..j + 3).map(move |b| 23 * x + b)).filter(|_| flip) {
            string[made.head + 32 * 11 + bit / 8] ^= 1 << (bit % 8);
        }
        let (w, shown) = made.release(104, set, party, &string, 100 * flip as u64 + 10 * j as u64)?;
        let own = (0..7).map(|i| made.key(i, &made.strings[i], 104, set).expect("a key"));
        let known = own.fold(vec![[0; 256]; 11], |sum, k| plus(&sum, -1, &k.share));
        let z = shown.less(&shown.bare(&w.set, &[7], &|me, other| Some(made.pair(other, me))), &known, 60);
        let by = inverse_mod(&shown.c.map(|x| x << (j - 2)), 15);
        let change: Ints =
            z.iter().map(|p| times_mod(&p.map(|x| ring::centre(ring::mul(x, 15)) as i64), &by, 15)).collect();
        for (x, left) in left.iter_mut().enumerate() {
            let share = |s: i64| 60 * s + known[x / 256][x % 256];
            let old = |s: i64| ring::reduce_signed(share(s)) as i64 >> j & 7;
            left.retain(|&s| {
                share(s).abs() < 1 << 15 && (7 - 2 * old(s) - change[x / 256][x % 256]) % 15 == 0
            });
        }
    }
    // Where two candidates are left, the true one makes t - A s_1 short.
    let public = made.load(0, &made.strings[0])?.record().public();
    let open: Vec<usize> = (0..1280).filter(|&x| left[x].len() == 2).take(8).collect();
    let choice = |bits: usize| -> Ints {
        let place = |x: usize| open.iter().position(|&o| o == x).map_or(0, |at| bits >> at & 1);
        let value = |x: usize| left[x].get(place(x)).copied().unwrap_or(0);
        (0..11).map(|j| std::array::from_fn(|i| if j < 5 { value(256 * j + i) } else { 0 })).collect()
    };
    let short = |s: &Ints| image_left(&public, s).iter().all(|p| ring::norm(p) < 1 << 12);
    let s1 = (0..1 << open.len()).map(choice).find(short).unwrap_or_else(|| choice(0));
    let single = left.iter().filter(|l| l.len() == 1).count();
    Ok(format!("one candidate at {single} of 1280 values after 4 releases, {}", verdict(&public.pk, &s1)))
}

/// 5 of 7, where all sets serve. One bit changes in the seed that parties 4, 5 and 6 hold, at party 6. The three then
/// answer with two thirds of the old piece and a third of the new one, so 3 z shows their difference modulo 3.
fn seed() -> Result<String, String> {
    let made = Made::new([1, 101], &[], Seeds::Fixed("attacks-glaze/store-five"));
    let mut string = made.strings[6].clone();
    string[made.head + 32 * (6 + 14)] ^= 1;
    let (set, alone) = (0b111_0011, 0b100_1111);
    let (w, shown) = made.release(101, set, 6, &string, 0)?;
    let share = |i: usize, s: u32| made.key(i, &made.strings[i], 101, s).expect("a key").share.clone();
    let pieces = Pieces::solve(*w.group.row(), 0b1111, &share);
    let known = (4..7).fold(vec![[0; 256]; 11], |sum, i| plus(&sum, 1, &pieces.part(i, set)));
    let z =
        shown.less(&shown.bare(&w.set, &[2, 3, 4], &|me, o| (o < 4).then(|| made.pair(o, me))), &known, 6);
    let by = inverse_mod(&shown.c, 3);
    let read: Ints =
        z.iter().map(|p| times_mod(&p.map(|x| ring::centre(ring::mul(x, 3)) as i64), &by, 3)).collect();
    let piece =
        |x: &Ints| -> Ints { plus(x, -1, &pieces.part(6, alone)).iter().map(|p| p.map(|v| v / 6)).collect() };
    let (old, new) = (piece(&share(6, alone)), piece(&made.key(6, &string, 101, alone)?.share));
    let (apart, before) =
        (agree(&read, &plus(&new, -1, &old)[..5], 3), agree(&plus(&read, 1, &old), &[[0; 256]; 5], 3));
    Ok(format!(
        "modulo 3, a release shows new less old piece at {apart} of 1280 values, and minus the old piece at {before}"
    ))
}

#[test]
fn tag_on_shares_and_seeds() {
    stored("flipped bits in stored shares", &words(flipped(true)));
    stored("no flip in stored shares, same reading", &words(flipped(false)));
    stored("one changed bit of a seed", &words(seed()));
    // Both stand in the record, and load compares its name with the filed kid before it tests the tag.
    let made = Made::new([1, 101], &[], Seeds::Fixed("attacks-glaze/store-five"));
    for (name, at) in [("sid", 2 + 64), ("the salt", 2 + 192)] {
        let mut string = made.strings[6].clone();
        string[at] ^= 1;
        stored(&format!("one changed bit of {name}"), &words(made.load(6, &string).map(|_| "loads".into())));
    }
}
