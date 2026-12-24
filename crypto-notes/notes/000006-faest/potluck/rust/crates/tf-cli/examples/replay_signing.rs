//! Prints one run of key generation, presigning and signing, for the replay in `lean/Test/Replay/Signing.lean`.
//!
//! The box counts as a party. A message to it is an input, a message from it an opened value. Its
//! coins are opened after the run. Without an argument, this lists the runs.

#[expect(dead_code)]
#[path = "../src/reuse.rs"]
mod reuse;

use faest::{Params, PublicKey, Scheme, SecretKey, Variant};
use reuse::Rule;
use std::sync::{Arc, Mutex};
use tf_cli::backend::Backend;
use tf_core::{BitMatrix, prg::os_random};
use tf_mpc::{Abb, Input, Product, Security, Shared};
use tf_net::adversary::hex;
use tf_net::{Error, Net, Result, cheat, memory};
use tf_threshold::NodeCode::{self, Sketch, Table};
use tf_threshold::potluck::{self, Order, Presignature, Share, Ticket};
use tf_threshold::reshare::{Terms, hand_over};
use tf_threshold::{Access, KeyShare, MemoryStore, PartySet, Request, RoundPrice, Store, keygen, v3};

/// How the key comes to be shared.
#[derive(Clone, Copy)]
enum Origin {
    Generated,
    Dealt,
    /// By this owner.
    Imported(u8),
    /// From a sharing with this threshold among that many, in which participant `i` had the `i`-th listed share.
    Reshared(usize, usize, &'static [Option<usize>]),
}
use Origin::*;

struct Case {
    name: &'static str,
    set: &'static str,
    backend: &'static str,
    /// The threshold, the number of parties and how many of them are helpers.
    group: [usize; 3],
    origin: Origin,
    signers: &'static [u8],
    /// With none, the key is one of FAEST v3 and signs directly.
    batch: usize,
    code: NodeCode,
    price: RoundPrice,
    /// The quorum of round 1 and the signers of round 2.
    rounds: [&'static [u8]; 2],
    /// Checked by the callers before round 1.
    rule: Rule,
    /// A corrupt party, and the value in which it flips a bit.
    cheat: Option<(usize, &'static str)>,
}

const fn trio(name: &'static str, origin: Origin, cheat: Option<(usize, &'static str)>) -> Case {
    let (signers, rounds): (&[u8], [&[u8]; 2]) = (&[0, 1, 2], [&[0, 2], &[1, 2]]);
    let (set, backend, group, price) = ("EM-128f", "rep3", [2, 3, 0], RoundPrice::ZERO);
    Case {
        name,
        set,
        backend,
        group,
        origin,
        signers,
        batch: 1,
        code: Table,
        price,
        rounds,
        rule: Rule::External,
        cheat,
    }
}

const fn five(name: &'static str, origin: Origin, cheat: Option<(usize, &'static str)>) -> Case {
    let (signers, rounds): (&[u8], [&[u8]; 2]) = (&[0, 1, 2, 3, 4], [&[0, 1, 3, 4], &[1, 2, 4]]);
    Case { backend: "shamir", group: [3, 5, 0], signers, rounds, ..trio(name, origin, cheat) }
}

const PAIR: [&[u8]; 2] = [&[0, 1], &[0, 1]];
const SAME: &[Option<usize>] = &[Some(0), Some(1), Some(2)];
const GROWING: &[Option<usize>] = &[Some(2), None, Some(0), None, None];
const SHRINKING: &[Option<usize>] = &[Some(4), None, Some(0), Some(3)];

const CASES: &[Case] = &[
    trio("generated-3", Generated, None),
    Case {
        set: "128f",
        signers: &[1, 2],
        rounds: [&[1, 2], &[1, 2]],
        ..trio("generated-3-pair", Generated, None)
    },
    five("generated-5", Generated, None),
    Case { batch: 3, code: Sketch, price: RoundPrice::LOW, ..trio("batch-3", Generated, None) },
    Case { batch: 2, price: RoundPrice::HIGH, ..trio("batch-3-table", Dealt, None) },
    Case { set: "EM-128s", batch: 2, code: Sketch, ..trio("imported-3", Imported(1), None) },
    Case { set: "128s", code: Sketch, ..trio("dealt-3", Dealt, None) },
    Case {
        group: [2, 3, 1],
        signers: &[0, 1],
        rounds: PAIR,
        code: Sketch,
        ..trio("helper", Generated, None)
    },
    Case {
        set: "128f",
        group: [2, 3, 1],
        signers: &[0, 1],
        rounds: PAIR,
        ..trio("helper-dealt", Dealt, None)
    },
    Case {
        signers: &[0, 2, 3, 4],
        rounds: [&[0, 3, 4], &[2, 3, 4]],
        batch: 2,
        code: Sketch,
        ..five("imported-5", Imported(4), None)
    },
    Case {
        set: "128f",
        group: [4, 7, 0],
        signers: &[0, 1, 2, 4, 5, 6],
        rounds: [&[0, 1, 2, 5, 6], &[1, 4, 5, 6]],
        code: Sketch,
        ..five("generated-7", Generated, None)
    },
    Case { batch: 2, code: Sketch, ..trio("refreshed-3", Reshared(2, 3, SAME), None) },
    Case { batch: 2, code: Sketch, ..five("reshared-3-to-5", Reshared(2, 3, GROWING), None) },
    trio("reshared-5-to-3", Reshared(3, 5, SHRINKING), None),
    Case {
        code: Sketch,
        rule: Rule::Overlap,
        rounds: [&[0, 1, 2], &[0, 2]],
        ..trio("overlap-3", Generated, None)
    },
    Case { code: Sketch, rule: Rule::Overlap, ..five("overlap-5", Dealt, None) },
    Case { batch: 2, rule: Rule::Allot, ..trio("allot-3", Dealt, None) },
    Case { batch: 2, code: Sketch, rule: Rule::Allot, ..five("allot-5", Generated, None) },
    Case { batch: 2, ..trio("wrong-key-share-3", Generated, Some((1, "key share"))) },
    Case { batch: 2, code: Sketch, ..five("wrong-key-share-5", Dealt, Some((2, "key share"))) },
    trio("wrong-masks-3", Generated, Some((0, "signer's masks"))),
    Case { code: Sketch, ..five("wrong-masks-5", Dealt, Some((3, "signer's masks"))) },
    Case { batch: 2, code: Sketch, ..trio("wrong-round-1-3", Dealt, Some((0, "round 1"))) },
    five("wrong-round-1-5", Dealt, Some((4, "round 1"))),
    trio("wrong-round-2-3", Dealt, Some((2, "round 2"))),
    five("wrong-round-2-5", Dealt, Some((1, "round 2"))),
    trio("wrong-import", Imported(0), Some((0, "imported key"))),
    trio("wrong-old-share", Reshared(3, 5, SHRINKING), Some((2, "old share"))),
    five("wrong-sum-of-pieces", Reshared(2, 3, GROWING), Some((0, "sum of the pieces"))),
    Case { set: "128f", batch: 0, ..trio("direct-3", Generated, None) },
    Case { batch: 0, price: RoundPrice::LOW, ..five("direct-5", Imported(2), None) },
    Case { batch: 0, ..trio("direct-wrong-key-share", Dealt, Some((0, "key share"))) },
    Case { batch: 0, ..trio("direct-two-messages", Dealt, None) },
];

/// Flips one bit at a site, notes the nonce of the session, and stops after a failed check like the others.
struct Script(Option<&'static str>, Arc<Mutex<Vec<u8>>>);

impl cheat::Script for Script {
    fn point(&mut self, site: &'static str, value: &mut [u8]) {
        if site == "session nonce" {
            *self.1.lock().unwrap() = value.to_vec();
        }
        if self.0.take_if(|target| *target == site).is_some() {
            // In a signer's input, this is a pad of the ticket.
            value[170 % value.len()] ^= 4;
        }
    }

    fn verdict(&mut self, _: &'static str, passed: bool) -> bool {
        passed
    }
}

/// A box that notes what this party puts in and gets out.
struct Noted {
    inner: Box<dyn Abb>,
    name: &'static str,
    lines: String,
    coins: Vec<Shared>,
}

impl Noted {
    fn note(&mut self, input: bool, value: &BitMatrix) {
        let (me, name) = (self.inner.net().me().to_string(), self.name);
        let (from, to) = if input { (&*me, name) } else { (name, &*me) };
        self.lines += &format!("msg {from} {to} {}\n", hex(&value.to_bytes()));
    }
}

impl Abb for Noted {
    fn net(&mut self) -> &mut Net {
        self.inner.net()
    }

    fn corruptions(&self) -> usize {
        self.inner.corruptions()
    }

    fn one(&self) -> &[bool] {
        self.inner.one()
    }

    /// The masks of the circuits have 5, 8 or 12 rows and affect no result.
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        let value = self.inner.random(rows, lanes)?;
        if ![5, 8, 12].contains(&rows) {
            self.coins.push(value.clone());
        }
        Ok(value)
    }

    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        inputs.iter().filter_map(|input| input.value).for_each(|value| self.note(true, value));
        self.inner.input(inputs)
    }

    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.inner.mul(products)
    }

    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        let opened = self.inner.open(values)?;
        opened.iter().for_each(|value| self.note(false, value));
        Ok(opened)
    }

    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        let opened = self.inner.open_to(receiver, value)?;
        opened.iter().for_each(|value| self.note(false, value));
        Ok(opened)
    }

    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.inner.mul_masked(product, mask)
    }

    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        self.inner.gf256_inverse(bytes)
    }

    fn chi(&mut self, rows: &Shared) -> Result<Shared> {
        self.inner.chi(rows)
    }

    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        self.inner.gf128_mul(x, y)
    }
}

fn list<T: ToString>(items: impl IntoIterator<Item = T>) -> String {
    Vec::from_iter(items.into_iter().map(|item| item.to_string())).join(",")
}

/// An answer starts with 0, and a refusal is one other byte.
fn reply(result: &Result<Vec<u8>>) -> String {
    hex(&match result {
        Ok(bytes) => [&[0], &bytes[..]].concat(),
        Err(Error::Refused(_)) => vec![1],
        Err(Error::Abort("the MAC of the ticket")) => vec![2],
        Err(Error::Abort("no counter is valid")) => vec![3],
        Err(Error::Abort("verification of the combined signature")) => vec![4],
        Err(error) => panic!("{error}"),
    })
}

impl Case {
    fn is_honest(&self, party: usize) -> bool {
        self.cheat.is_none_or(|(corrupt, _)| corrupt != party)
    }

    fn follow(&self, me: usize) -> Arc<Mutex<Vec<u8>>> {
        let nonce = Arc::default();
        cheat::follow(Script(
            self.cheat.filter(|cheat| cheat.0 == me).map(|cheat| cheat.1),
            Arc::clone(&nonce),
        ));
        nonce
    }

    /// Runs the box once. Prints its messages, its coins and the session's name and nonces.
    fn boxed<T: Send>(&self, name: &'static str, run: impl Fn(&mut dyn Abb) -> T + Sync) -> Vec<T> {
        let results = memory::run(self.group[1], |net| {
            let nonce = self.follow(net.me());
            let backend: Backend = self.backend.parse().unwrap();
            let inner = backend.start(net, Security::Malicious128).unwrap();
            let mut abb = Noted { inner, name, lines: String::new(), coins: Vec::new() };
            let channels = abb.net().name();
            let result = run(&mut abb);
            let coins = abb.inner.open(&Vec::from_iter(&abb.coins)).unwrap();
            let coins = hex(&Vec::from_iter(coins.iter().flat_map(BitMatrix::to_bytes)));
            (result, abb.lines, coins, channels, nonce.lock().unwrap().clone())
        });
        println!("coins {name} {}\nchannels {name} {}", results[0].2, hex(&results[0].3));
        println!(
            "nonces {name} {}",
            hex(&Vec::from_iter(results.iter().flat_map(|result| result.4.clone())))
        );
        results.iter().for_each(|result| print!("{}", result.1));
        results.into_iter().map(|result| result.0).collect()
    }

    fn keys(&self, scheme: Scheme) -> Vec<Result<KeyShare>> {
        let [threshold, parties, helpers] = self.group;
        let access = Access { threshold, helpers };
        let secret = SecretKey::generate(scheme);
        let public_key = *secret.public_key();
        if !matches!(self.origin, Generated) {
            println!("secret {}\npublic {}", hex(secret.secret()), hex(&public_key.to_bytes()));
        }
        match self.origin {
            Generated => {
                println!("origin generated");
                self.boxed("key", |abb| keygen::generate(abb, scheme, access))
            }
            Dealt => {
                println!("origin dealt");
                keygen::split(&secret, access, parties).unwrap().into_iter().map(Ok).collect()
            }
            Imported(owner) => {
                println!("origin imported\nowner {owner}");
                self.boxed("key", |abb| {
                    let secret = (abb.net().me() == owner.into()).then_some(&secret);
                    keygen::import(abb, access, &public_key, owner, secret)
                })
            }
            Reshared(old_threshold, old_parties, offered) => {
                let old = keygen::split(&secret, old_threshold, old_parties).unwrap();
                println!("origin reshared\nold {old_threshold} {old_parties}");
                for (participant, share) in offered.iter().enumerate() {
                    share
                        .iter()
                        .for_each(|&i| println!("offer {participant} {i} {}", hex(&old[i].to_bytes())));
                }
                let terms = Terms { public_key, access, holders: parties };
                let handovers = memory::run(offered.len(), |mut net| {
                    self.follow(net.me());
                    let share = offered[net.me()].map(|i| &old[i]);
                    Mutex::new(hand_over(&mut net, &terms, share).unwrap())
                });
                self.boxed("key", |abb| handovers[abb.net().me()].lock().unwrap().take().unwrap().finish(abb))
            }
        }
    }

    fn direct(&self, keys: &[KeyShare]) {
        let mut messages = vec![os_random::<50>(); keys.len()];
        messages[1][7] ^= u8::from(self.name.ends_with("two-messages"));
        let signatures = self.boxed("pre", |abb| {
            let me = abb.net().me();
            v3::sign(abb, &keys[me], keys[me].parties(), self.price, &messages[me])
        });
        for (party, signature) in signatures.iter().enumerate() {
            println!("message {party} {}", hex(&messages[party]));
            match signature {
                Ok(signature) => println!("end {party}.pre out {}", hex(signature)),
                Err(error) => println!("end {party}.pre stop {error}"),
            }
        }
    }

    fn run(&self) {
        let variant = if self.batch == 0 { Variant::V3 } else { Variant::Prime };
        let scheme = Scheme { params: *Params::from_name(self.set).unwrap(), variant };
        let [threshold, parties, helpers] = self.group;
        println!("run {}\nset {}\nbackend {}", self.name, self.set, self.backend);
        println!("group {threshold} {parties} {helpers}\nsigners {}", list(self.signers));
        println!("batch {}\ncompact {}", self.batch, u8::from(self.code == Sketch));
        println!("price {}\nsources {}", self.price.0, hex(tf_threshold::SOURCE_CHECKSUM.as_bytes()));
        self.cheat.iter().for_each(|(corrupt, _)| println!("corrupt {corrupt}"));
        let keys = self.keys(scheme);
        for (party, key) in keys.iter().enumerate() {
            match key {
                Ok(key) => println!("file {party} {0}\nend {party}.key out {0}", hex(&key.to_bytes())),
                Err(error) => println!("end {party}.key stop {error}"),
            }
        }
        let Ok(keys) = keys.into_iter().collect::<Result<Vec<_>>>() else { return };
        if self.batch == 0 {
            return self.direct(&keys);
        }

        let signers = PartySet::new(self.signers.iter().copied());
        let request = Request::new(PartySet::all(parties), signers, self.batch);
        let request = Request { node_code: self.code, round_price: self.price, ..request };
        let results = self.boxed("pre", |abb| {
            let key = &keys[abb.net().me()];
            let store = MemoryStore::new(key);
            (potluck::presign(abb, key, &store, &request), store)
        });
        for (party, (batch, store)) in results.iter().enumerate() {
            match batch {
                Ok(batch) => {
                    let public = Vec::from_iter(batch.iter().map(|pre| hex(&pre.to_bytes())));
                    println!("end {party}.pre out {}", public.join(" "));
                    for (j, pre) in batch.iter().enumerate() {
                        store
                            .read(pre.sid())
                            .iter()
                            .for_each(|record| println!("record {party} {j} {}", hex(record)));
                    }
                }
                Err(error) => println!("end {party}.pre stop {error}"),
            }
        }
        let (batches, stores): (Vec<_>, Vec<_>) = results.into_iter().unzip();
        let online = Online { case: self, keys, stores, batch: batches[0].as_deref().unwrap_or(&[]) };
        (0..self.batch).for_each(|j| online.session(j));
        // There is no such presignature.
        online.round1(self.batch, self.signers[1], self.signers, b"none");
        online.round2(self.batch, self.signers[1], b"none", &[0; Ticket::BYTES]);
    }
}

struct Online<'a> {
    case: &'a Case,
    keys: Vec<KeyShare>,
    stores: Vec<MemoryStore>,
    batch: &'a [Presignature],
}

impl Online<'_> {
    /// Prints an honest party's answer; spoils the corrupt one's if `site` is its target.
    fn answer(&self, party: u8, site: &str, request: String, share: Result<Share>) -> Option<Vec<u8>> {
        let share = share.map(|share| share.to_bytes());
        if self.case.is_honest(party.into()) {
            println!("ask {party} {request}\nmsg {party} coordinator {}", reply(&share));
        }
        let mut share = share.ok()?;
        share[17] ^= u8::from(self.case.cheat.is_some_and(|cheat| cheat == (party.into(), site)));
        Some(share)
    }

    fn sid(&self, j: usize) -> [u8; 32] {
        self.batch.get(j).map_or([0; 32], Presignature::sid)
    }

    fn round1(&self, j: usize, party: u8, quorum: &[u8], message: &[u8]) -> Option<Vec<u8>> {
        let order = Order { sid: self.sid(j), quorum: PartySet::new(quorum.iter().copied()), message };
        let (key, store) = (&self.keys[usize::from(party)], &self.stores[usize::from(party)]);
        let share =
            self.case.rule.check(key, store, &order).and_then(|()| potluck::round1(key, store, &order));
        self.answer(party, "round 1", format!("round1 {j} {} {}", list(quorum), hex(message)), share)
    }

    fn round2(&self, j: usize, party: u8, message: &[u8], ticket: &[u8]) -> Option<Vec<u8>> {
        let (key, store) = (&self.keys[usize::from(party)], &self.stores[usize::from(party)]);
        let share = potluck::round2(key, store, self.sid(j), message, &Ticket::from_bytes(ticket).unwrap());
        self.answer(party, "round 2", format!("round2 {j} {} {}", hex(message), hex(ticket)), share)
    }

    /// The coordinator's result from some answers.
    fn combine(
        &self,
        step: &str,
        j: usize,
        message: &[u8],
        from: &[u8],
        shares: &[Vec<u8>],
        result: &Result<Vec<u8>>,
    ) {
        let shares = list(shares.iter().map(|share| hex(share)));
        println!("combine {step} {j} {} {} {shares}", hex(message), list(from));
        println!("msg coordinator {step} {}", reply(result));
    }

    fn session(&self, j: usize) {
        let (Case { signers, rounds: [quorum, last], .. }, key) = (self.case, self.public_key());
        let threshold = self.keys[0].threshold();
        let allotted = reuse::allotted(&self.sid(j), PartySet::new(signers.iter().copied()), threshold);
        let allotted = Vec::from_iter(allotted.iter());
        let quorum = if self.case.rule == Rule::Allot { &allotted[..] } else { quorum };
        println!("rule {j} {:?} {}", self.case.rule, list(quorum));
        let (message, other) = (os_random::<77>(), os_random::<20>());
        let everyone = Vec::from_iter(0..self.keys.len() as u8);
        // Quorums that are too small, lack the signer, or include a non-signer bind no party.
        self.round1(j, quorum[0], &quorum[..threshold - 1], &other);
        for &outsider in everyone.iter().filter(|party| !quorum.contains(party)) {
            self.round1(j, outsider, quorum, &other);
            self.round1(j, outsider, signers, &message);
        }
        if signers.len() < everyone.len() {
            self.round1(j, quorum[0], &everyone, &other);
        }
        let first =
            Vec::from_iter(quorum.iter().filter_map(|&party| self.round1(j, party, quorum, &message)));
        // A repeat, the same message with other quorums, and a second message.
        self.round1(j, quorum[1], &quorum[..threshold], &message);
        self.round1(j, quorum[1], quorum, &message);
        self.round1(j, quorum[1], signers, &message);
        quorum.iter().for_each(|&party| _ = self.round1(j, party, quorum, &other));
        let Some(pre) = self.batch.get(j).filter(|_| first.len() == quorum.len()) else { return };

        let parse = |from: &[u8], shares: &[Vec<u8>]| {
            Vec::from_iter(
                from.iter().zip(shares).map(|(&party, share)| Share::from_bytes(party, share).unwrap()),
            )
        };
        let tickets = pre.tickets(key, &message, &parse(quorum, &first)).unwrap();
        let tickets = Vec::from_iter(tickets.iter().map(Ticket::to_bytes));
        self.combine("tickets", j, &message, quorum, &first, &Ok(tickets.concat()));
        let ticket = |party| &tickets[signers.iter().position(|&signer| signer == party).unwrap_or(0)];
        let second = Vec::from_iter(last.iter().filter_map(|&i| self.round2(j, i, &message, ticket(i))));
        for &party in everyone.iter().filter(|party| !last.contains(party)) {
            self.round2(j, party, &message, ticket(party));
        }
        // Another message, another signer's ticket, another entry of a, another MAC, another presignature.
        self.round2(j, last[0], &other, ticket(last[0]));
        self.round2(j, last[0], &message, ticket(last[1]));
        for byte in [0, 100, Ticket::BYTES - 1] {
            let mut altered = ticket(last[1]).clone();
            altered[byte] ^= 1;
            self.round2(j, last[1], &message, &altered);
        }
        if j > 0 {
            self.round2(j - 1, last[0], &message, ticket(last[0]));
        }
        if second.len() == last.len() {
            let ticket = Ticket::from_bytes(&tickets[0]).unwrap();
            let signature = pre.combine(key, &message, &ticket, &parse(last, &second));
            self.combine("signature", j, &message, last, &second, &signature);
        }
    }

    fn public_key(&self) -> &PublicKey {
        self.keys[0].public_key()
    }
}

fn main() {
    match std::env::args().nth(1) {
        Some(name) => CASES.iter().find(|case| case.name == name).expect("a listed run").run(),
        None => CASES.iter().for_each(|case| println!("{}", case.name)),
    }
}
