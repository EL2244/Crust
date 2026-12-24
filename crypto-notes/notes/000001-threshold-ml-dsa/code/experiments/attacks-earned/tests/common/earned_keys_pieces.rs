//! The eight rounds on replicated pieces at 3 of 5, where party 5 cheats from round 5 on. It deals no piece, so its true
//! image is the sum of its masks. Party i stands at place i - 1.
#![allow(dead_code)]
use crate::common::pieces::{self as host, Disk, Holder};
use crate::common::steps::long as h;
use crate::kit::{SIG, Stop, hw, le2, packed, sets, sum_q, unpacked, xor};
use attacks_earned::source;
use mldsa::{Poly, Set, encode, ring};
use rime_earned::pieces::{self, Relay, probe};
use rime_earned::{Group, Row, Signer};

pub const CHEATER: usize = 4;

pub struct Run {
    pub row: Row,
    pub parties: Vec<Holder>,
    pub sent: Vec<Vec<u8>>,
    pub replies: Vec<Vec<u8>>,
    /// The crate's coordinator, or none where the coordinator lies and joins the entries untested.
    pub relay: Option<Relay>,
}
/// What a run leaves.
pub struct Keys {
    run: Run,
    record: Vec<u8>,
    signatures: Vec<u8>,
}
impl Keys {
    pub fn group(&self) -> Box<Group> {
        let (d, first) = (&self.run.parties[0].description, self.run.first());
        pieces::group(d, &self.record, &first.try_into().unwrap(), &self.signatures).unwrap()
    }
    pub fn signer(&self, i: usize) -> Signer {
        let p = &self.run.parties[i];
        pieces::load(&p.seed, &p.description, &p.disk.store, &self.signatures).unwrap()
    }
}
impl Run {
    /// Rounds 1 to 5, where all follow the steps.
    pub fn start(row: u8, draw: u64) -> Run {
        let mut run = Run::begin(row, draw);
        (1..5).for_each(|_| run.step(0..5).unwrap());
        run
    }
    /// Round 1 on empty disks, where each party takes this draw of its source.
    pub fn begin(row: u8, draw: u64) -> Run {
        let row = Row::find(row).unwrap();
        let seeds: Vec<[u8; 64]> = (0..5).map(|i| source("lasting", i, 0)).collect();
        let keys: Vec<_> = seeds.iter().map(|s| pieces::enrol(s).unwrap()).collect();
        let description = pieces::describe(&row, &keys);
        let holder =
            |&seed| Holder { seed, description: description.clone(), disk: Disk::default(), run: None };
        let mut parties: Vec<_> = seeds.iter().map(holder).collect();
        let begin = |(i, p): (usize, &mut Holder)| host::start(p, &source("run", i, draw)).unwrap();
        let sent = parties.iter_mut().enumerate().map(begin).collect();
        Run { relay: Relay::new(&description).ok(), row, parties, sent, replies: Vec::new() }
    }
    /// These parties take the entries in hand, and send their next ones behind their marks.
    pub fn step(&mut self, who: std::ops::Range<usize>) -> Result<(), Stop> {
        self.replies.push(self.relay.as_mut().map_or(self.sent.concat(), |r| r.round(&self.sent).unwrap()));
        let (round, reply) = (self.replies.len(), self.replies.last().unwrap());
        for i in who {
            assert!(self.parties[i].run.is_some());
            self.sent[i] = host::step(&mut self.parties[i], reply, 1).map_err(|e| (round + 1, i + 1, e))?;
        }
        Ok(())
    }
    fn k(&self) -> usize {
        self.row.format().params().k
    }
    fn did(&self) -> Vec<u8> {
        hw("description", &[&self.parties[0].description], 64)
    }
    fn first(&self) -> Vec<u8> {
        hw("view", &[&self.did(), &[1], &self.replies[0]], 64)
    }
    /// The salt and rho. Rows 203 and 204 take the rho that fits the stored file.
    pub fn toss(&self) -> (Vec<u8>, Vec<u8>) {
        let coins: Vec<u8> = self.replies[3].chunks(32 + SIG).flat_map(|e| e[..32].to_vec()).collect();
        let both = hw("salt", &[&self.did(), &self.first(), &coins], 96);
        (both[..64].to_vec(), if self.row.number() < 211 { vec![1; 32] } else { both[64..].to_vec() })
    }
    /// The images in the entries of round 7.
    pub fn images(&self) -> Vec<Vec<Poly>> {
        self.sent.iter().map(|m| unpacked(m, 23, self.k())).collect()
    }
    fn own(&self, name: &str) -> Vec<Vec<u8>> {
        let all = probe::secrets(self.parties[CHEATER].run.as_ref().unwrap());
        all.into_iter().filter(|x| x.0 == name).map(|x| x.1).collect()
    }
    /// Step 16 at the cheater, which takes all its masks off.
    pub fn true_image(&self) -> Vec<Poly> {
        let value =
            |b: &[u8]| b.iter().rev().fold(0, |x, &y| ring::reduce(256 * u64::from(x) + u64::from(y)));
        let mask = |key: &Vec<u8>| -> Vec<Poly> {
            let b = hw("keygen-mask", &[key, &self.toss().0], 2560 * self.k());
            b.chunks(2560).map(|x| std::array::from_fn(|c| value(&x[10 * c..10 * c + 10]))).collect()
        };
        let keys = self.own("shared key or pair key");
        keys.iter().fold(vec![[0; 256]; self.k()], |sum, key| sum_q(&sum, &mask(key), false))
    }
    /// The cheater signs this body for the open round.
    pub fn sends(&mut self, body: &[u8]) {
        let p = &self.parties[CHEATER];
        self.sent[CHEATER] = probe::entry(&p.seed, &p.description, &self.replies, body);
    }
    /// In round 5 the cheater commits to this image. It gives the opening.
    pub fn commit_to(&mut self, image: &[Poly]) -> Vec<u8> {
        let (p, opening) = (&self.parties[CHEATER], [packed(image, 23), vec![7; 32]].concat());
        self.sends(&probe::commitment(&p.seed, &p.description, &self.replies, &opening));
        opening
    }
    /// Step 22, from the entries of round 7.
    fn record(&self) -> Vec<u8> {
        let (set, (salt, rho), all) = (self.row.format(), self.toss(), self.images());
        let mut t = all.iter().fold(vec![[0; 256]; self.k()], |sum, x| sum_q(&sum, x, true));
        let (mut pk, mut low) = (vec![0; set.pk_len()], vec![0; 416 * self.k()]);
        mldsa::sign::split_public(set, &rho.try_into().unwrap(), &mut t, &mut pk);
        (0..t.len()).for_each(|l| encode::pack_centred(&t[l], 4096, 13, &mut low, 416 * l));
        let digests = self.sent.iter().flat_map(|m| hw("opening", &[&m[..m.len() - SIG]], 64)).collect();
        [self.parties[0].description[..68].to_vec(), pk, low, salt, self.did(), digests].concat()
    }
    /// Step 23 at the cheater: box and drawn, on its six pieces and the noises of its four pairs.
    fn store(&self, record: &[u8]) -> Vec<u8> {
        let (seed, seeds, salt) = (self.parties[CHEATER].seed, self.own("seed"), self.toss().0);
        let (l, wide) = (self.row.format().params().l, self.row.format() == Set::MlDsa65);
        let x = if wide { (28_296_000, 3_107_300) } else { (513_807, 212_341) };
        let digest = |v: u64, label: &str, key: &[u8], place: usize| {
            let shape = gauss::Shape::new((v * x.0, 256), (v * x.1, 256), l, self.k());
            let b = hw(label, &[key, &salt, &(place as u64).to_le_bytes()], 136 * shape.blocks());
            let mut out = vec![[0; 256]; l + self.k()];
            let (one, two) = out.split_at_mut(l);
            assert!(shape.sample(b.as_chunks().0, one, two));
            h("vector", &[&out.iter().flatten().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>()], 32)
        };
        let with =
            |k| sets(5, k).into_iter().enumerate().filter(|x| x.1.contains(&CHEATER)).collect::<Vec<_>>();
        let held: Vec<_> = with(3).into_iter().zip(&seeds).collect();
        let mut all: Vec<u8> = held.iter().flat_map(|x| digest(932, "piece", x.1, x.0.0)).collect();
        for (place, pair) in with(2) {
            let common: Vec<u8> =
                held.iter().filter(|x| x.0.1.contains(&pair[0])).flat_map(|x| x.1.clone()).collect();
            let key = hw("group-key", &[&crate::kit::mask(&pair).to_le_bytes(), &common], 32);
            all.extend(digest(1059, "noise", &key, place));
        }
        let (i, gid, seeds) = (le2(CHEATER + 1), hw("group", &[record], 64), seeds.concat());
        let mac = h("mac", &[&seed, &i, &self.did(), &gid, &self.first(), &seeds], 64);
        let hidden = xor(&seeds, &h("box", &[&seed, &mac], seeds.len()));
        [record, &self.first(), &hidden, &mac, &h("drawn", &[&seed, &i, &gid, &all], 64)].concat()
    }
    /// Rounds 6 to 8 and the Load of each party, where the cheater has committed to this opening.
    pub fn end(mut self, opening: &[u8]) -> Result<Keys, Stop> {
        for body in [&[], opening] {
            self.step(0..CHEATER)?;
            self.sends(body);
        }
        let record = self.record();
        self.parties[CHEATER].disk.store = self.store(&record);
        self.step(0..CHEATER)?;
        let (did, gid) = (self.did(), hw("group", &[&record], 64));
        let kid = hw("key-identifier", &[&did, &self.first(), &self.toss().1, &gid], 64);
        let (text, identity) =
            (hw("entry", &[&did, &kid, &[8], &le2(CHEATER + 1)], 64), self.own("identity seed"));
        let identity = identity[0][..].try_into().unwrap();
        self.sent[CHEATER] = rime::parts::sign(&identity, b"rime-wider/keygen", &text, &[0; 32]).unwrap();
        let signatures = self.relay.as_ref().unwrap().finish(&self.sent).unwrap().signatures;
        for (i, p) in self.parties.iter().enumerate() {
            pieces::load(&p.seed, &p.description, &p.disk.store, &signatures).map_err(|e| (9, i + 1, e))?;
        }
        Ok(Keys { run: self, record, signatures })
    }
}
