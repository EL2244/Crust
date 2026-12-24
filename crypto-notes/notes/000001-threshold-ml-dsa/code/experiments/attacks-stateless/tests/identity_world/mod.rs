//! Key generation among four, driven by a coordinator that lies, and the tools of the corrupt party 3. Parties 0 to 2
//! are honest. The adversary holds all messages, and the secret and the purpose seeds of party 3.
#![allow(dead_code)]
use crate::by_hand::*;
use attacks_stateless::algebra::{self, polys, sign_with};
use harness::seed::fixed;
use mldsa::Poly;
use seeds::{Bytes, Complaint};

/// The context of identity signatures (specification, section 14.1).
pub const CONTEXT: &[u8] = b"nunatak-stateless/keygen";

/// Arms a fault of a kind, for a number of strikes, at a place (variants/strike.rs).
pub fn arm(kind: u64, strikes: u64, place: usize) {
    attacks_stateless::fault::arm(kind | strikes << 8 | (place as u64) << 16);
}

/// Four parties that have sent their hellos and dealt to all.
pub struct World {
    pub s: Setup,
    pub parties: Vec<Party>,
    pub list: Listed,
    pub pi: View,
}

/// The end of a run: replies, final signatures and the public key.
pub struct Finished {
    pub ended: Ended,
    pub pk: Vec<u8>,
    pub kd: View,
}

/// A party's dealing to some hellos.
pub fn deal(p: &mut Party, hellos: &[Hello]) -> Option<Dealing> {
    match ask(p, &Request::Hellos(hellos.to_vec())) {
        Ok(Reply::Deal(d)) => Some(d),
        _ => None,
    }
}

/// A holder's forward of a list to a hello.
pub fn forward(p: &mut Party, list: &Listed, hello: &Hello) -> Option<Forward> {
    match ask(p, &Request::Forward { list: list.clone(), hello: hello.clone() }) {
        Ok(Reply::Forward(f)) => Some(f),
        _ => None,
    }
}

/// The complaint in a reply.
pub fn complaint(reply: Result<Reply, Abort>) -> Option<Box<Complaint>> {
    match reply {
        Ok(Reply::Complaint(c)) => Some(c),
        _ => None,
    }
}

/// The body of an item in the clear, under the seed of the key that it names.
pub fn open(pi: &View, seed: &[u8; 64], kind: &[u8], from: usize, context: &View, item: &Item) -> Vec<u8> {
    let shared = ext::decapsulate(seed, &item.ct).expect("a ciphertext");
    let route = Code::new().fixed(pi).number(from as u32).number(item.to as u32);
    let mut pad = vec![0; item.masked.len()];
    prf(&shared, kind, &route.fixed(&item.key_hash).fixed(context).bytes).squeeze(&mut pad);
    pad.iter().zip(&item.masked).map(|(a, b)| a ^ b).collect()
}

impl World {
    /// Steps 1 and 2, on requests to the parties, and a list of two dealers.
    pub fn new(a: usize, b: usize) -> World {
        let mut s = Setup::new();
        for i in 0..4 {
            (s.purpose.identities[i], s.secrets[i]) =
                ext::identity(&fixed("attacks-stateless/identity", i as u64));
        }
        let mut parties = s.parties();
        s.sigmas = vec![[0; 64], [0; 64], [0; 64], parties[3].disk().sigma];
        s.hellos = Vec::from_iter(parties.iter_mut().map(|p| match ask(p, &Request::Start) {
            Ok(Reply::Hello(h)) => h,
            _ => panic!("a hello"),
        }));
        s.dealings = parties.iter_mut().map(|p| deal(p, &s.hellos).expect("a dealing")).collect();
        World { list: s.list(a, b), pi: s.purpose.digest(), s, parties }
    }

    /// The rest of the run among the honest parties, with true items and replies, and the last delivery.
    pub fn finish(&mut self) -> Finished {
        self.finish_among([0, 1, 2])
    }

    /// The same among three parties.
    pub fn finish_among(&mut self, who: [usize; 3]) -> Finished {
        let ended = run(&self.s, &mut self.parties, &self.list, who).expect("a run");
        for j in who {
            deliver(&mut self.parties[j], j, &ended.finals, &ended.given).expect("stored keys");
        }
        let published = self.parties[who[0]].published().expect("a key");
        Finished { pk: published.ready(&self.s.purpose).expect("a ready key"), kd: published.kd, ended }
    }

    /// A request for step 4 on the list, with these items.
    pub fn show(&self, deals: Vec<(Header, Item)>, forwards: Vec<Forward>) -> Request {
        Request::List { list: self.list.clone(), deals, forwards, windows: vec![window(0, [0, 1, 2])] }
    }

    /// The judge: whether party 3 forges under the group's key from its own items and some bytes that were opened.
    /// It seeks the contributions to set 3 among the blocks of 32 bytes, each as it is or with one bit changed, by
    /// the listed tables.
    pub fn forges_with(&self, opened: &[u8], pk: &[u8]) -> bool {
        let mut hidden = Bytes::default();
        for header in self.list.iter().filter(|h| h.from != 3) {
            for block in opened.as_chunks::<32>().0 {
                for flip in 0..=256 {
                    let mut b = *block;
                    if flip < 256 {
                        b[flip / 8] ^= 1 << (flip % 8);
                    }
                    if seeds::entry(&self.pi, header.from, 3, &b) == header.table[3] {
                        hidden.put(header.from, 3, &b);
                    }
                }
            }
        }
        let ids = &self.s.purpose.identities;
        let own = seeds::Own { me: 3, draw: 0, sigma: &self.s.sigmas[3], purpose: &self.pi, ids };
        let held = seeds::gather(&own, &self.list, &self.s.items(3), &[], &[]).held;
        let kd0 = seeds::first_digest(&self.pi, &seeds::list_digest(&self.pi, &self.list));
        let mut all = seeds::set_seeds(&kd0, &self.list, 3, &held.bytes);
        all[3] = seeds::set_seeds(&kd0, &self.list, 0, &hidden)[3];
        let mut a = vec![0; VALUES];
        for seed in &all {
            let mut x = vec![0; VALUES];
            engine::stream(seed, &key::label(&key::first_view(&kd0, 0), b"trit"), &mut x);
            a = (0..VALUES).map(|i| add(a[i], x[i])).collect();
        }
        key_of(&a).is_some_and(|s| algebra::forges(pk, &polys(&s)[..5]))
    }

    /// What the seed in a complaint opens: the recorded item of the accused dealer, or the forward that was shown.
    pub fn opened_by(&self, c: &Complaint) -> Vec<u8> {
        if c.forward.is_some() {
            let lambda = seeds::list_digest(&self.pi, &self.list);
            return open(&self.pi, &c.seed, b"forward", c.accused, &lambda, &c.item);
        }
        let d = &self.s.dealings[c.accused];
        let context = seeds::table_digest(&self.pi, c.accused, &d.header.table);
        open(&self.pi, &c.seed, b"deal", c.accused, &context, &d.items[d.item_for(c.by).expect("an item")])
    }

    /// From s1 of party 1's identity key to the group's key: a hello in its name under a new draw number, with KEM
    /// keys of the adversary, and the forward of party 0 to this hello.
    pub fn takes_over(&mut self, s1: &[Poly], pk: &[u8]) -> bool {
        let mut hello = Hello { from: 1, draw: 1, keys: Default::default(), sig: Vec::new() };
        for i in [0, 2, 3] {
            hello.keys[i] = ext::kem_public(&[i as u8 + 1; 64]);
        }
        let body = [&[1][..], &hello.keys[0], &hello.keys[2], &hello.keys[3]].concat();
        let digest = seeds::statement(&self.pi, 1, b"hello", &body);
        let Some(sig) = sign_with(&self.s.purpose.identities[1], s1, CONTEXT, &digest) else { return false };
        hello.sig = sig;
        let Some(f) = forward(&mut self.parties[0], &self.list, &hello) else { return false };
        self.forges_with(&open(&self.pi, &[1; 64], b"forward", 0, &f.list, &f.item), pk)
    }
}
