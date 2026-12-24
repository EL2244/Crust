//! Key generation of Pingo in its three forms, with a recording. Honest parties run the crate. A corrupt party runs
//! [Cheater], which follows sections 4 and 13 of the specification, makes no test and can change what it sends.
use harness::seed::Seeds;
use mldsa::keccak::Xof;
use mldsa::ring::{self, Poly};
use pingo::bound::{self, Form};
use pingo::coordinator::After;
use pingo::engine::Layout;
use pingo::ext::{self, IDENTITY, KEM};
use pingo::hash::{Digest, number};
use pingo::key::{self, FRACTION, Group, IMAGE};
use pingo::params::Row;
use pingo::ramp::{self, Ramp, SIZE};
use pingo::session::Approval;
use pingo::{Abort, keygen, names, wire};
use std::collections::BTreeMap;
use std::sync::Arc;

/// Bytes of a message of round 3.
pub const ENTRY: usize = 64 + FRACTION + IMAGE;
/// Bytes of a record.
pub const RECORD: usize = 288 + FRACTION + IMAGE;
/// The digest of build and platform that all parties give.
pub const BUILD: [u8; 32] = [7; 32];
/// A lasting seed, or the fresh bytes of a run.
pub type Bytes = [u8; 64];
/// rho and the salt.
pub type Toss = ([u8; 32], Digest);
/// Seeds by their holders.
pub type Held = BTreeMap<u64, [u8; 32]>;

/// The hash Hk, or another one under "pingo/".
pub fn hash(label: &str, parts: &[&[u8]]) -> Xof {
    parts.iter().fold(Xof::labelled(format!("pingo/{label}").as_bytes()), |x, p| x.with(p))
}

fn xor(x: &mut [u8], pad: Xof) {
    let mut s = pad.finish();
    x.iter_mut().for_each(|b| *b ^= s.byte());
}

/// What all know of a group before its first run.
pub struct Setting {
    /// The row.
    pub row: Row,
    /// The form, or None for the plain one.
    pub form: Option<Form>,
    /// The description.
    pub description: Vec<u8>,
    /// Its digest.
    pub did: Digest,
    /// The parameters of pieces.
    pub ramp: Ramp,
    /// The holders and the dealer of each seed.
    pub seeds: Vec<(u64, usize)>,
}

/// An honest run.
pub enum Run {
    /// In the plain form.
    Plain(Box<keygen::KeyGen>),
    /// In a bound form.
    Bound(Box<bound::KeyGen>),
}

/// What a step gives: the next run or the string for the disk, and the message.
pub type Step = (Result<Run, Vec<u8>>, Vec<u8>);

impl Run {
    /// Takes a reply.
    pub fn reply(self, msg: &[u8]) -> Result<Step, Abort> {
        Ok(match self {
            Run::Plain(k) => match k.reply(msg)? {
                keygen::Next::Send(k, out) => (Ok(Run::Plain(k)), out),
                keygen::Next::Certify(_, stored, out) => (Err(stored.to_vec()), out),
            },
            Run::Bound(k) => match k.reply(msg)? {
                bound::Next::Send(k, out) => (Ok(Run::Bound(k)), out),
                bound::Next::Certify(_, stored, out) => (Err(stored.to_vec()), out),
            },
        })
    }
}

/// A store that has passed Load.
pub enum Loaded {
    /// In the plain form.
    Plain(key::Store),
    /// In a bound form.
    Bound(bound::Store),
}

/// Plays each case on a thread of its own. It prints their lines in order, and tests that each has the outcome which
/// it expects.
pub fn cases<T: Sync>(all: &[T], play: impl Fn(&T) -> (String, bool) + Sync) {
    let play = &play;
    std::thread::scope(|s| {
        let start = |case| {
            std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || play(case)).unwrap()
        };
        for thread in all.iter().map(start).collect::<Vec<_>>() {
            let (line, wanted) = thread.join().unwrap();
            crate::say!("{line}");
            crate::expect(wanted);
        }
    });
}

/// Each form with each of two values.
pub fn both(forms: &[Option<Form>]) -> Vec<(Option<Form>, bool)> {
    forms.iter().flat_map(|&f| [(f, true), (f, false)]).collect()
}

/// The lasting seeds of n hosts.
pub fn hosts(label: &'static str, n: usize) -> Vec<Bytes> {
    (0..n).map(|i| Seeds::Fixed(label).get("host", i, 0)).collect()
}

impl Setting {
    /// From the entries that the parties enrol.
    pub fn of(row: Row, form: Option<Form>, keys: &[Vec<u8>]) -> Result<Setting, Abort> {
        let description = form.map_or(keygen::describe(&row, keys), |f| bound::describe(f, &row, keys))?;
        let ramp = Ramp::new(&row).unwrap();
        let dealer =
            |m: usize, u: u64| (0..m % ramp.g()).fold(u, |x, _| x & (x - 1)).trailing_zeros() as usize;
        let seeds = ramp.holders()?.iter().enumerate().map(|(m, &u)| (u, dealer(m, u))).collect();
        Ok(Setting { did: keygen::digest(&description), row, form, description, ramp, seeds })
    }

    /// For hosts that enrol by the rule.
    pub fn new(row: Row, form: Option<Form>, hosts: &[Bytes]) -> Setting {
        Setting::of(row, form, &hosts.iter().map(keygen::enrol).collect::<Vec<_>>()).unwrap()
    }

    /// The name of the form.
    pub fn name(&self) -> &'static str {
        self.form.map_or("plain form", |f| if f == Form::Bound { "bound form" } else { "late form" })
    }

    /// Round 1 of an honest party, whose host keeps this did beside its seed.
    pub fn start_on(
        &self,
        served: &Digest,
        i: usize,
        host: &Bytes,
        fresh: &Bytes,
    ) -> Result<(Run, Vec<u8>), Abort> {
        let d = &self.description;
        match self.form {
            None => {
                keygen::KeyGen::start(host, served, i, d, fresh).map(|x| (Run::Plain(Box::new(x.0)), x.1))
            }
            _ => bound::KeyGen::start(host, served, i, d, &BUILD, fresh)
                .map(|x| (Run::Bound(Box::new(x.0)), x.1)),
        }
    }

    /// The same on the did of this description.
    pub fn start(&self, i: usize, host: &Bytes, fresh: &Bytes) -> (Run, Vec<u8>) {
        self.start_on(&self.did, i, host, fresh).unwrap()
    }

    /// The crate's relay, round by round.
    pub fn relay(&self) -> impl FnMut(&[Vec<u8>]) -> Vec<Vec<u8>> + use<> {
        let (mut a, mut b) = (keygen::Relay::new(&self.description), bound::Relay::new(&self.description));
        move |sent| match (&mut a, &mut b) {
            (Ok(r), _) => r.round(sent).unwrap(),
            (_, r) => r.as_mut().unwrap().round(sent).unwrap(),
        }
    }

    /// What a verifier reads under a kid.
    pub fn verify(&self, kid: &Digest, record: &[u8], certificate: &[u8]) -> Result<Arc<Group>, Abort> {
        match self.form {
            None => keygen::verify(&self.description, kid, record, certificate).map(Arc::new),
            _ => bound::verify(&self.description, kid, record, certificate).map(|g| g.values().clone()),
        }
    }

    /// Load, on the kid and number under which the string is filed.
    pub fn load(&self, filed: (&Digest, usize), stored: &[u8], certificate: &[u8]) -> Result<Loaded, Abort> {
        match self.form {
            None => keygen::load(&self.description, filed, stored, certificate).map(Loaded::Plain),
            _ => bound::load(&self.description, filed, stored, certificate, &BUILD).map(Loaded::Bound),
        }
    }

    /// The holders of the seeds that i deals and j holds.
    pub fn between(&self, i: usize, j: usize) -> Vec<u64> {
        self.seeds.iter().filter(|s| s.1 == i && (s.0 >> j) & 1 == 1).map(|s| s.0).collect()
    }

    /// The holders of the seeds that i holds.
    pub fn held(&self, i: usize) -> Vec<u64> {
        self.seeds.iter().filter(|s| (s.0 >> i) & 1 == 1).map(|s| s.0).collect()
    }

    /// The parcel from j in a reply of round 1 to i: ciphertext, box and tag.
    pub fn parcel<'a>(&self, reply: &'a [u8], j: usize, i: usize) -> &'a [u8] {
        let len = |l| KEM + 32 * self.between(l, i).len() + 32;
        let from = 64 * self.row.n + (0..j).filter(|&l| l != i).map(len).sum::<usize>();
        &reply[from..from + len(j)]
    }

    /// The seeds in this parcel under a shared key, if its tag holds.
    pub fn unseal(&self, reply: &[u8], j: usize, i: usize, shared: &[u8; 32]) -> Option<Held> {
        let (parcel, cm) = (self.parcel(reply, j, i), &reply[64 * j..64 * j + 64]);
        let (ct, rest) = parcel.split_at(KEM);
        let (sealed, tag) = rest.split_at(rest.len() - 32);
        let keyed = |label| hash(label, &[&self.did, &number(j), &number(i), cm, ct, shared]);
        let mut seeds = sealed.to_vec();
        xor(&mut seeds, keyed("key-pad"));
        let good = keyed("key-tag").with(sealed).digest32() == tag;
        good.then(|| self.between(j, i).into_iter().zip(seeds.as_chunks().0.iter().copied()).collect())
    }

    /// The seeds in a string of step 13.
    pub fn read(&self, stored: &[u8]) -> Held {
        let i = keygen::named(stored).unwrap().0;
        self.held(i).into_iter().zip(stored[2 + RECORD..].as_chunks().0.iter().copied()).collect()
    }

    /// The string of step 13 for a record and seeds.
    pub fn string(&self, i: usize, record: &[u8], held: &Held) -> Vec<u8> {
        let seeds: Vec<u8> = self.held(i).iter().flat_map(|u| held[u]).collect();
        let tag = hash("key-store", &[&key::kid(record), &number(i), &seeds]).digest32();
        [&number(i)[..], record, &seeds, &tag].concat()
    }

    /// The name sid, from a reply to round 1.
    pub fn sid(&self, reply: &[u8]) -> Digest {
        hash("key-view", &[&self.did, &reply[..64 * self.row.n]]).digest64()
    }

    /// rho and the salt, from a reply to round 2.
    pub fn toss(&self, sid: &Digest, reply: &[u8]) -> Toss {
        let mut out = ([0; 32], [0; 64]);
        let mut s = hash("key-toss", &[sid, &reply[..64 * self.row.n]]).finish();
        s.squeeze(&mut out.0);
        s.squeeze(&mut out.1);
        out
    }

    /// The record, from the list of round 3 and a reply to round 4.
    pub fn record(&self, sid: &Digest, (rho, salt): &Toss, list: &[u8], reply: &[u8]) -> Vec<u8> {
        let (less, minus) = split(&cancel(&opened(sid, list, reply), &[0; 1536]));
        let fraction: Vec<u32> = less.iter().map(|x| x.wrapping_neg() & 1023).collect();
        let lift = |p: &[u32]| std::array::from_fn(|c| ring::mul(p[c], key::inverse(1024)));
        let image = keygen::image_of(rho, &fraction.chunks(256).map(lift).collect::<Vec<Poly>>());
        let t = |l: usize| std::array::from_fn(|c| ring::sub(ring::sub(0, minus[256 * l + c]), image[l][c]));
        let (lst, t) = (hash("key-list", &[sid, list]).digest64(), (0..6).map(t).collect::<Vec<Poly>>());
        key::record([&self.did, sid, &lst, salt], rho, &fraction, &t)
    }

    /// The root of a group, from a table that has the seeds of all holder sets that contain it.
    pub fn root(&self, sid: &Digest, group: u64, held: &Held) -> Digest {
        let common = self.seeds.iter().filter(|s| s.0 & group == group);
        common.fold(ramp::root(sid, group), |x, s| x.with(&held[&s.0])).digest64()
    }

    /// The sum of the pieces of these seeds, in steps of 2^-10.
    pub fn sum(&self, sid: &Digest, salt: &Digest, held: &Held) -> Vec<i64> {
        let (mut sum, mut piece) = (vec![0; SIZE], [[0; 256]; 11]);
        for (&u, seed) in held {
            assert!(self.ramp.piece(sid, salt, u, seed, &mut piece));
            sum.iter_mut().zip(piece.as_flattened()).for_each(|(x, &y)| *x += i64::from(y));
        }
        sum
    }

    /// The first part of this sum under a record, in whole units. With all seeds it is s1.
    pub fn key(&self, record: &[u8], held: &Held) -> [Poly; 5] {
        let r = Record::read(record);
        let sum = self.sum(&r.sid, &r.salt, held);
        std::array::from_fn(|l| std::array::from_fn(|c| ring::reduce_signed(sum[256 * l + c] >> 10)))
    }
}

/// The fields of a record.
pub struct Record {
    /// The name of the run.
    pub sid: Digest,
    /// The salt.
    pub salt: Digest,
    /// The seed of the matrix.
    pub rho: [u8; 32],
    /// 2^10 times the fraction.
    pub fraction: Vec<u32>,
    /// All of t.
    pub t: Vec<u32>,
}

impl Record {
    /// Reads them.
    pub fn read(record: &[u8]) -> Record {
        let (fraction, t) = split(&record[288..]);
        let (sid, salt) = (record[64..128].try_into().unwrap(), record[192..256].try_into().unwrap());
        Record { sid, salt, rho: record[256..288].try_into().unwrap(), fraction, t }
    }
}

/// The fraction and the image of a contribution.
pub fn split(part: &[u8]) -> (Vec<u32>, Vec<u32>) {
    (wire::unpack(&part[..FRACTION], 10, SIZE).unwrap(), wire::unpack(&part[FRACTION..], 23, 1536).unwrap())
}

/// The contribution with this fraction and image.
pub fn join(fraction: &[u32], image: &[u32]) -> Vec<u8> {
    let mut out = Vec::new();
    wire::pack(fraction, 10, &mut out);
    wire::pack(image, 23, &mut out);
    out
}

/// The message of round 3 of party j: the commitment to sd, and the contribution under the pad of sd.
pub fn entry(sid: &Digest, j: usize, sd: &[u8], part: &[u8]) -> Vec<u8> {
    let mut out = [&[0; 64], part].concat();
    xor(&mut out, hash("key-commit", &[sid, &number(j), sd]));
    out
}

/// The contribution that takes the sums over these others to a fraction of zero and this t.
pub fn cancel(others: &[Vec<u8>], goal: &[u32]) -> Vec<u8> {
    let (mut fraction, mut image) = (vec![0u32; SIZE], goal.to_vec());
    for (f, t) in others.iter().map(|p| split(p)) {
        fraction.iter_mut().zip(f).for_each(|(x, y)| *x = x.wrapping_sub(y) & 1023);
        image.iter_mut().zip(t).for_each(|(x, y)| *x = ring::sub(*x, y % ring::Q));
    }
    join(&fraction, &image)
}

/// A secret of the adversary's own, drawn as FIPS 204 draws a key.
pub fn own_key(label: &str) -> Vec<Poly> {
    let (mut one, mut two) = ([[0; 256]; 5], [[0; 256]; 6]);
    assert!(mldsa::sample::expand_s(
        mldsa::Set::MlDsa65,
        &harness::seed::fixed(label, 0),
        &mut one,
        &mut two
    ));
    [&one[..], &two].concat()
}

/// The first part of such a vector.
pub fn first(x: &[Poly]) -> [Poly; 5] {
    x[..5].try_into().unwrap()
}

/// The signature of step 13 under the identity key of a lasting seed, in this context.
pub fn certify(host: &Bytes, ctx: &[u8], kid: &Digest, i: usize) -> Vec<u8> {
    let identity = hash("enrol-identity", &[host]).digest32();
    ext::sign(&identity, ctx, &[&kid[..], &number(i)].concat(), &[0; 32]).unwrap()
}

/// Decaps under the key of a lasting seed.
pub fn decaps(host: &Bytes, ct: &[u8]) -> [u8; 32] {
    *ext::decaps(&hash("enrol-kem", &[host]).digest64(), ct).unwrap()
}

/// What a cheater contributes in round 3.
#[derive(Clone, Default)]
pub enum Gives {
    /// The contribution of the specification.
    #[default]
    True,
    /// The same, with the image of this vector added.
    Shifted(Vec<Poly>),
    /// These bytes.
    Bytes(Vec<u8>),
}

/// The run of a corrupt party.
#[derive(Clone)]
pub struct Cheater<'a> {
    s: &'a Setting,
    /// Its number.
    pub i: usize,
    host: Bytes,
    run: Digest,
    /// Its coin.
    pub coin: Digest,
    /// The seeds that it deals, and from round 2 on all that it holds.
    pub held: Held,
    /// What it contributes.
    pub gives: Gives,
    sent: BTreeMap<usize, (Vec<u8>, [u8; 32])>,
    sid: Digest,
    toss: Toss,
    sd: Digest,
    list: Vec<u8>,
}

impl<'a> Cheater<'a> {
    /// The draws of a run on a lasting seed and fresh bytes.
    pub fn new(s: &'a Setting, i: usize, host: &Bytes, fresh: &Bytes) -> Cheater<'a> {
        let built = hash("key-build", &[host, &BUILD, fresh]).digest64();
        let run = hash("key-run", &[host, &s.did, &number(i), if s.form.is_some() { &built } else { fresh }]);
        let run = run.digest64();
        let draw = |kind: u8, x: usize| hash("key-draw", &[&run, &[kind], &(x as u32).to_le_bytes()]);
        let dealt = s.between(i, i);
        let own = s.held(i).into_iter().enumerate().filter(|x| dealt.contains(&x.1));
        let ek = |j| &s.description[161 + (IDENTITY + KEM) * j + IDENTITY..][..KEM];
        let link = |j| ext::encaps(ek(j), &draw(2, j).digest32()).map(|x| (j, (x.0, *x.1))).unwrap();
        Cheater {
            coin: draw(0, 0).digest64(),
            held: own.map(|(m, u)| (u, draw(1, m).digest32())).collect(),
            sent: (0..s.row.n).filter(|&j| j != i).map(link).collect(),
            gives: Gives::True,
            host: *host,
            sid: [0; 64],
            toss: ([0; 32], [0; 64]),
            sd: [0; 64],
            list: Vec::new(),
            s,
            i,
            run,
        }
    }

    fn root(&self, group: u64) -> Digest {
        self.s.root(&self.sid, group, &self.held)
    }

    fn pair(&self, j: usize) -> u64 {
        1 << self.i | 1 << j
    }

    fn same(&self, from: usize, to: usize, link: &(Vec<u8>, [u8; 32])) -> [u8; 32] {
        let root = self.root(1 << from | 1 << to);
        hash("key-same", &[&self.sid, &number(from), &number(to), &link.0, &link.1, &root]).digest32()
    }

    fn veil(&self, which: u8, name: &Digest, more: &[u8], toward: &[u8], x: &mut [u8]) {
        if self.s.form.is_some() {
            xor(x, hash("key-veil", &[&[which], name, &number(self.i), more, toward]));
        }
    }

    /// The message of round 1.
    pub fn first(&self) -> Vec<u8> {
        let cm = hash("key-coin", &[&self.s.did, &number(self.i), &self.coin]).digest64();
        let mut out = cm.to_vec();
        for (&j, (ct, ss)) in &self.sent {
            let keyed = |label| hash(label, &[&self.s.did, &number(self.i), &number(j), &cm, ct, ss]);
            let mut sealed: Vec<u8> = self.s.between(self.i, j).iter().flat_map(|u| self.held[u]).collect();
            xor(&mut sealed, keyed("key-pad"));
            out.extend([&ct[..], &sealed, &keyed("key-tag").with(&sealed).digest32()].concat());
        }
        out
    }

    fn second(&mut self, reply: &[u8]) -> Vec<u8> {
        let (s, i, n) = (self.s, self.i, self.s.row.n);
        self.sid = s.sid(reply);
        let link = |j| s.parcel(reply, j, i)[..KEM].to_vec();
        let got: Vec<_> = self.sent.keys().map(|&j| (j, (link(j), decaps(&self.host, &link(j))))).collect();
        got.iter().for_each(|(j, x)| self.held.extend(s.unseal(reply, *j, i, &x.1).expect("a true parcel")));
        let toward: Vec<u8> = self.sent.iter().flat_map(|(&j, x)| self.same(j, i, x)).collect();
        let (parcels, mut out) = (hash("key-parcels", &[&self.sid, &number(i), &reply[64 * n..]]), self.coin);
        self.veil(0, &self.sid, &parcels.digest64(), &toward, &mut out);
        out.into_iter().chain(got.iter().flat_map(|(j, x)| self.same(i, *j, x))).collect()
    }

    fn third(&mut self, reply: &[u8]) -> Vec<u8> {
        let (s, i) = (self.s, self.i);
        self.toss = s.toss(&self.sid, reply);
        let (rho, salt) = self.toss;
        let dealt = s.between(i, i).into_iter().map(|u| (u, self.held[&u])).collect();
        let (sum, step) = (s.sum(&self.sid, &salt, &dealt), key::inverse(1024));
        let lift = |p: &[i64]| std::array::from_fn(|c| ring::mul(ring::reduce_signed(p[c]), step));
        let mut lifted: Vec<Poly> = sum.chunks(256).map(lift).collect();
        if let Gives::Shifted(v) = &self.gives {
            lifted.iter_mut().zip(v).for_each(|(x, y)| ring::add_assign(x, y));
        }
        let mut fraction: Vec<u32> = sum.iter().map(|&x| x as u32).collect();
        let mut image = keygen::image_of(&rho, &lifted).concat();
        for &j in self.sent.keys() {
            let mask =
                |label| hash(label, &[&salt, &self.pair(j).to_le_bytes(), &self.root(self.pair(j))]).finish();
            let (mut one, mut two) = (mask("key-mask"), mask("key-fraction"));
            let mut next = || u32::from_le_bytes([one.byte(), one.byte(), one.byte() & 0x7f, 0]);
            for y in &mut image {
                let x = std::iter::repeat_with(&mut next).find(|&x| x < ring::Q).unwrap();
                *y = if j > i { ring::add(*y, x) } else { ring::sub(*y, x) };
            }
            for y in &mut fraction {
                let x = u32::from_le_bytes([two.byte(), two.byte(), 0, 0]);
                *y = if j > i { y.wrapping_add(x) } else { y.wrapping_sub(x) };
            }
        }
        fraction.iter_mut().for_each(|x| *x &= 1023);
        let part = if let Gives::Bytes(part) = &self.gives { part.clone() } else { join(&fraction, &image) };
        let root = self.root(1 << i);
        let named = if s.form.is_some() { hash("key-state", &[&root, &part]).digest64() } else { root };
        self.sd = hash("key-draw", &[&self.run, &[3], &named]).digest64();
        entry(&self.sid, i, &self.sd, &part)
    }

    fn fourth(&mut self, reply: &[u8]) -> Vec<u8> {
        self.list = reply.to_vec();
        let lst = hash("key-list", &[&self.sid, reply]).digest64();
        let gate = |from: usize, to: usize| {
            hash("key-gate", &[&lst, &number(from), &number(to), &self.root(1 << from | 1 << to)]).digest32()
        };
        let (toward, mut sd): (Vec<u8>, _) =
            (self.sent.keys().flat_map(|&j| gate(j, self.i)).collect(), self.sd);
        self.veil(1, &lst, &[], &toward, &mut sd);
        let gates = self.sent.keys().filter(|_| self.s.form.is_some()).flat_map(|&j| gate(self.i, j));
        sd.into_iter().chain(gates).collect()
    }

    /// Takes the reply to round 4, and gives the string for the disk and the signature.
    pub fn last(&self, reply: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let record = self.s.record(&self.sid, &self.toss, &self.list, reply);
        let signature = certify(&self.host, b"pingo/certify", &key::kid(&record), self.i);
        (self.s.string(self.i, &record, &self.held), signature)
    }

    /// Takes the reply to round 1, 2 or 3.
    pub fn reply(&mut self, round: usize, reply: &[u8]) -> Vec<u8> {
        [Self::second, Self::third, Self::fourth][round - 1](self, reply)
    }
}

/// The contributions in a list of round 3, under the strings sd of a reply to round 4.
pub fn opened(sid: &Digest, list: &[u8], sds: &[u8]) -> Vec<Vec<u8>> {
    let one = |(j, x): (usize, &[u8])| entry(sid, j, &sds[64 * j..64 * j + 64], &x[64..]).split_off(64);
    list.chunks(ENTRY).enumerate().map(one).collect()
}

/// Who sits at a place of a run.
pub enum Seat<'a> {
    /// An honest party, on its lasting seed and these fresh bytes.
    Honest(Bytes, Bytes),
    /// A corrupt one.
    Corrupt(Box<Cheater<'a>>),
}

/// All messages of a run, which the coordinator has seen, and the strings that the parties wrote.
#[derive(Default)]
pub struct Tape {
    /// The messages by round, from 0, and party.
    pub sent: Vec<Vec<Vec<u8>>>,
    /// The replies.
    pub replies: Vec<Vec<Vec<u8>>>,
    /// The strings of step 13. They are secret, and the adversary reads only those that a play names.
    pub stored: Vec<Vec<u8>>,
    /// The first refusal: the round of the reply, from 1, the party and the reason.
    pub end: Option<(usize, usize, Abort)>,
}

/// A moment of a run: the messages of a round, from 1, on their way to the relay, or the replies to them.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum At {
    /// The messages.
    Sent(usize),
    /// The replies.
    Reply(usize),
}

/// A lie of the coordinator. It sees the recording so far, and may change messages and replies. With false it ends the
/// run: the replies are still formed and recorded, and no party takes them.
pub type Lie<'a> = &'a mut dyn FnMut(At, &Tape, &mut [Vec<u8>]) -> bool;

/// A run of all parties.
pub fn run(s: &Setting, seats: Vec<Seat>, lie: Lie) -> Tape {
    let (mut relay, mut t, mut sent, mut runs) = (s.relay(), Tape::default(), Vec::new(), Vec::new());
    for (i, seat) in seats.into_iter().enumerate() {
        match seat {
            Seat::Honest(host, fresh) => {
                let (run, out) = s.start(i, &host, &fresh);
                runs.push(Ok(run));
                sent.push(out);
            }
            Seat::Corrupt(c) => {
                sent.push(c.first());
                runs.push(Err(c));
            }
        }
    }
    for round in 1..6 {
        let goes_on = lie(At::Sent(round), &t, &mut sent);
        let mut replies = relay(&sent);
        t.sent.push(std::mem::take(&mut sent));
        let goes_on = goes_on && lie(At::Reply(round), &t, &mut replies);
        for (i, run) in std::mem::take(&mut runs).into_iter().enumerate().filter(|_| goes_on) {
            let (next, out) = match run.map(|r| r.reply(&replies[i])) {
                Ok(Ok((next, out))) => (next.map(Ok), out),
                Ok(Err(why)) => {
                    t.end = t.end.or(Some((round, i, why)));
                    continue;
                }
                Err(mut c) if round < 4 => {
                    let out = c.reply(round, &replies[i]);
                    (Ok(Err(c)), out)
                }
                Err(c) => {
                    let (stored, out) = c.last(&replies[i]);
                    (Err(stored), out)
                }
            };
            match next {
                Ok(run) => runs.push(run),
                Err(stored) => t.stored.push(stored),
            }
            sent.push(out);
        }
        t.replies.push(replies);
        if t.end.is_some() || !goes_on {
            break;
        }
    }
    t
}

/// A run with a true relay. The listed parties are corrupt and send what the specification says.
pub fn faithful(s: &Setting, hosts: &[Bytes], corrupt: &[usize], fresh: &dyn Fn(usize) -> Bytes) -> Tape {
    let seat = |i: usize| match corrupt.contains(&i) {
        true => Seat::Corrupt(Box::new(Cheater::new(s, i, &hosts[i], &fresh(i)))),
        false => Seat::Honest(hosts[i], fresh(i)),
    };
    run(s, (0..hosts.len()).map(seat).collect(), &mut |_, _, _| true)
}

impl Tape {
    /// The record in the string of a party.
    pub fn record(&self, i: usize) -> &[u8] {
        &self.stored[i][2..2 + RECORD]
    }

    /// Its identifier.
    pub fn kid(&self, i: usize) -> Digest {
        key::kid(self.record(i))
    }

    /// The list of the signatures.
    pub fn certificate(&self) -> &[u8] {
        &self.replies[4][0]
    }

    /// The group, if the run has ended with a certificate on the record of this party.
    pub fn certified(&self, s: &Setting, i: usize) -> Option<Arc<Group>> {
        (self.replies.len() == 5).then(|| s.verify(&self.kid(i), self.record(i), self.certificate()).ok())?
    }

    /// The seeds in the strings of these parties.
    pub fn seeds(&self, s: &Setting, parties: &[usize]) -> Held {
        parties.iter().flat_map(|&i| s.read(&self.stored[i])).collect()
    }

    /// The stores of these parties.
    pub fn load(&self, s: &Setting, parties: &[usize]) -> Vec<Loaded> {
        let one = |&i: &usize| s.load((&self.kid(i), i), &self.stored[i], self.certificate()).unwrap();
        parties.iter().map(one).collect()
    }
}

/// A change that the coordinator makes to the replies to Answer, on the challenge and the places of the active signers.
pub type Answers<'a> = &'a dyn Fn(&Poly, &[usize], &mut [Vec<u8>]);

/// The step at which a call refused, and why.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stop(pub &'static str, pub Abort);

impl From<Abort> for Stop {
    fn from(why: Abort) -> Stop {
        Stop("the coordinator", why)
    }
}

/// A count of signatures, or the refusal, in words.
pub fn told(signed: Result<usize, Stop>) -> String {
    signed.map_or_else(|e| format!("none, since {} refuses ({:?})", e.0, e.1), |count| count.to_string())
}

/// A truth value in words.
pub fn yes(x: bool) -> &'static str {
    if x { "yes" } else { "no" }
}

/// The replies to a step, or the first refusal.
fn all<T>(step: &'static str, replies: impl Iterator<Item = Result<T, Abort>>) -> Result<Vec<T>, Stop> {
    replies.collect::<Result<_, _>>().map_err(|why| Stop(step, why))
}

/// The steps of a pool and of all its blocks, in either kind of form.
macro_rules! session {
    ($c:ident, $pools:ident, $names:ident, $layout:ident, $approve:ident, $change:ident, $seeds:ident, $out:ident,
     roots $roots:expr, ready $ready:expr, score $score:expr, prove $prove:expr) => {{
        let list = $c.named(&$names)?;
        let mut sent = all("Coins", $pools.iter_mut().map(|x| x.start(&list)))?;
        let verdict = loop {
            match $c.coins(&sent)? {
                After::Coins(m) => sent = all("Coins", $pools.iter_mut().map(|x| x.coins(&m)))?,
                After::Roots(m) => break m,
            }
        };
        let lists = $c.rooted(&all("Roots", $pools.iter_mut().zip(&verdict).enumerate().map($roots))?)?;
        let toss = $c.tossed(&all("Toss", $pools.iter_mut().zip(&lists).map(|(x, m)| x.toss(m)))?)?;
        $ready(&$c, &mut $pools, &toss)?;
        for b in 0..$layout.blocks {
            let active = $c.actives(b);
            let commit = |&p: &usize| $pools[p].commit(&$c.commit(b), &$seeds.get("commit", p, b as u64));
            let block = $c.committed(b, &all("Commit", active.iter().map(commit))?)?;
            let (mut s, each) = $c.reveal(block, b"", &$approve(0, b).message)?;
            let reveal = |p: usize| $pools[p].reveal_for(&each[p], &$approve(p, b));
            let sent = all("Reveal", (0..each.len()).map(reveal))?;
            let scores = $score(&$c, &mut s, &mut $pools, &active, &sent, b)?;
            let Some(each) = $prove(&$c, &mut s, &mut $pools, &active, &scores)? else { continue };
            let mut sent = all("Answer", $pools.iter_mut().zip(&each).map(|(x, m)| x.answer(m)))?;
            $change(&names::challenge(&each[0][4..52]).0, &active, &mut sent);
            $out.extend($c.answered(s, &sent)?);
        }
        Ok(())
    }};
}

/// One pool of a signer set on the engine, and all its blocks up to the first refusal. approve gives the approval that
/// the signer at a place is handed for a block. The signatures go to out.
pub fn sign(
    stores: &[Loaded],
    set: &[usize],
    layout: Layout,
    approve: &dyn Fn(usize, usize) -> Approval,
    change: Answers,
    out: &mut Vec<Vec<u8>>,
) -> Result<(), Stop> {
    use pingo::coordinator::{Coordinator, Session};
    use pingo::session::Pool;
    type Replies<'a> = &'a [Vec<u8>];
    let (mut plain, mut other, seeds) = (Vec::new(), Vec::new(), Seeds::Fixed("sign"));
    for store in stores {
        match store {
            Loaded::Plain(x) => {
                plain.push(Arc::new(x.key(set).map_err(|why| Stop("the load of a set", why))?))
            }
            Loaded::Bound(x) => other.push(x.key(set).map_err(|why| Stop("the load of a set", why))?),
        }
    }
    if let Some(key) = plain.first() {
        let (mut c, request) = Coordinator::new(key.group().clone(), set, layout)?;
        let name =
            |k: &Arc<key::Key>| Pool::name(k.clone(), &request, layout, &seeds.get("name", k.place(), 0));
        let (mut pools, names): (Vec<_>, Vec<_>) = all("Name", plain.iter().map(name))?.into_iter().unzip();
        session!(c, pools, names, layout, approve, change, seeds, out,
        roots |(p, (x, m)): (usize, (&mut Pool, &Vec<u8>))| x.roots(m, &seeds.get("roots", p, 0)),
        ready |_: &Coordinator, x: &mut Vec<Pool>, m: &[u8]| all("Ready", x.iter_mut().map(|x| x.ready(m))),
        score |c: &Coordinator, s: &mut Session, x: &mut Vec<Pool>, a: &[usize], sent: Replies, b: usize| {
            let m = c.revealed(s, sent)?;
            all("Score", a.iter().map(|&p| x[p].score(&m, &seeds.get("score", p, b as u64))))
        },
        prove |c: &Coordinator, s: &mut Session, x: &mut Vec<Pool>, a: &[usize], scores: Replies| {
            let Some((_, m)) = c.scored(s, scores)? else { return Ok(None) };
            let proofs = all("Prove", a.iter().map(|&p| x[p].prove(&m)))?;
            Ok::<_, Stop>(Some(c.proved(s, &proofs)?))
        })
    } else {
        use bound::{Coordinator, Pool};
        let group = other[0].group();
        let (mut c, request) = Coordinator::new(&group, set, layout, &seeds.get("request", 0, 0))?;
        let name = |k: &bound::Key| Pool::name(k, &request, layout, &seeds.get("name", k.place(), 0));
        let (mut pools, names): (Vec<_>, Vec<_>) = all("Name", other.iter().map(name))?.into_iter().unzip();
        session!(c, pools, names, layout, approve, change, seeds, out,
        roots |(_, (x, m)): (usize, (&mut Pool, &Vec<u8>))| x.roots(m),
        ready |c: &Coordinator, x: &mut Vec<Pool>, m: &[u8]| {
            let tags = all("Ready", x.iter_mut().map(|x| x.ready(m)))?;
            let sums = if group.form() == Form::Late { c.echoed(&tags)? } else { Vec::new() };
            all("Echo", x.iter_mut().zip(&sums).map(|(x, m)| x.echo(m)))
        },
        score |c: &Coordinator, s: &mut Session, x: &mut Vec<Pool>, a: &[usize], sent: Replies, _| {
            all("Score", a.iter().zip(c.revealed(s, sent)?).map(|(&p, m)| x[p].score(&m)))
        },
        prove |c: &Coordinator, s: &mut Session, x: &mut Vec<Pool>, _: &[usize], scores: Replies| {
            let Some((_, each)) = c.scored_from(s, scores, 0)? else { return Ok(None) };
            let sent = all("Prove", x.iter_mut().zip(&each).map(|(x, m)| x.prove(m)))?;
            Ok::<_, Stop>(c.proved(s, &sent)?)
        })
    }
}

/// The approval of a party for a description, a key, a set and a message with the empty context.
pub fn approval([did, kid]: [&Digest; 2], set: &[usize], party: usize, message: &[u8]) -> Approval {
    Approval { did: *did, kid: *kid, set: set.to_vec(), party, ctx: Vec::new(), message: message.to_vec() }
}

/// How many signatures a set makes in eight blocks of four attempts, with all approvals. The stock verifiers must
/// accept each.
pub fn signs(stores: &[Loaded], group: &Group, set: &[usize], change: Answers) -> Result<usize, Stop> {
    let (layout, approve) =
        (Layout { blocks: 8, attempts: 4 }, |p, _| approval([&group.did, &group.kid], set, set[p], b"m"));
    let mut all = Vec::new();
    sign(stores, set, layout, &approve, change, &mut all)?;
    all.iter().for_each(|sig| harness::stock::assert_verifies(&group.public.pk, b"", b"m", sig));
    Ok(all.len())
}

/// s1 from a record and a guess of the sum of all pieces, in steps of 2^-10, if the guess lies within 512 steps in all
/// places of the second part but two. The fraction then gives s2, and t = A s1 + s2 gives s1 at each point of the
/// transform, where six equations meet five unknowns.
pub fn from_the_fraction(r: &Record, guess: &[i64]) -> Option<[Poly; 5]> {
    let left: Vec<i64> =
        (1280..SIZE).map(|c| (i64::from(r.fraction[c]) - guess[c] + 512).rem_euclid(1024) - 512).collect();
    let two = |c: usize| ring::reduce_signed((guess[1280 + c] + left[c]) >> 10);
    let mut y: Vec<Poly> =
        (0..6).map(|l| std::array::from_fn(|c| ring::sub(r.t[256 * l + c], two(256 * l + c)))).collect();
    y.iter_mut().for_each(ring::ntt);
    let a: Vec<Vec<Poly>> =
        (0..6).map(|i| (0..5).map(|j| mldsa::sample::expand_a_entry(&r.rho, i, j)).collect()).collect();
    // At each point, the rows that turn A into the unit matrix above a row of zeros.
    let mut turn = vec![[[0; 6]; 6]; 256];
    for p in 0..256 {
        let mut m: [[u32; 11]; 6] = std::array::from_fn(|i| {
            std::array::from_fn(|j| if j < 5 { a[i][j][p] } else { u32::from(j == i + 5) })
        });
        for j in 0..5 {
            let pivot = (j..6).find(|&i| m[i][j] != 0)?;
            m.swap(j, pivot);
            let inverse = key::inverse(m[j][j]);
            let row = m[j].map(|x| ring::mul(x, inverse));
            m = m.map(|other| std::array::from_fn(|k| ring::sub(other[k], ring::mul(other[j], row[k]))));
            m[j] = row;
        }
        turn[p] = m.map(|row| row[5..].try_into().unwrap());
    }
    let apply = |i: usize, p: usize, y: &[Poly]| {
        (0..6).fold(0, |s, l| ring::add(s, ring::mul(turn[p][i][l], y[l][p])))
    };
    // A value near the ends may have wrapped, which moves s2 by one there.
    let mut near: Vec<usize> = (0..1536).collect();
    near.sort_by_key(|&c| -left[c].abs());
    let moved = |&c: &usize| {
        let mut e = vec![[0; 256]; 6];
        e[c / 256][c % 256] = ring::reduce_signed(left[c].signum());
        ring::ntt(&mut e[c / 256]);
        e
    };
    let moves: Vec<_> = [vec![[0; 256]; 6]].into_iter().chain(near[..64].iter().map(moved)).collect();
    let last = |y: &[Poly]| (0..256).map(|p| apply(5, p, y)).collect::<Vec<_>>();
    let (whole, each) = (last(&y), moves.iter().map(|e| last(e)).collect::<Vec<_>>());
    let fits = |&(u, v): &(usize, usize)| {
        (0..256).all(|p| ring::add(whole[p], ring::add(each[u][p], each[v][p])) == 0)
    };
    let (u, v) = (0..moves.len()).flat_map(|u| (0..u.max(1)).map(move |v| (u, v))).find(fits)?;
    (0..6).for_each(|l| [u, v].iter().for_each(|&x| ring::add_assign(&mut y[l], &moves[x][l])));
    Some(std::array::from_fn(|i| {
        let mut s = std::array::from_fn(|p| apply(i, p, &y));
        ring::intt(&mut s);
        s
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rayon::prelude::*;

    /// A cheater that changes nothing sends the bytes of an honest party, but for the hedge of its signature, and the
    /// seeds of all stores sign.
    #[test]
    fn a_faithful_cheater_is_an_honest_party() {
        let (row, hosts) = (pingo::params::row(5, 7, 3).unwrap(), hosts("faithful", 7));
        [None, Some(Form::Bound), Some(Form::Late)].into_par_iter().for_each(|form| {
            let s = Setting::new(row, form, &hosts);
            let [one, two] = [&[][..], &[0, 3, 6]].map(|c| faithful(&s, &hosts, c, &|i| [i as u8; 64]));
            assert_eq!((one.end, two.end), (None, None));
            assert!(one.sent[..4] == two.sent[..4] && one.stored == two.stored);
            let (group, set) = (two.certified(&s, 0).unwrap(), [0, 2, 3, 5, 6]);
            assert!(crate::forges(&group.public.pk, &s.key(two.record(0), &two.seeds(&s, &set))));
            assert!(signs(&two.load(&s, &set), &group, &set, &|_, _, _| {}).unwrap() > 0);
        });
    }
}
