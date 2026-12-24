//! Prints transcripts of key generation, presigning and the two rounds for `lean/Test/Replay`: what each party puts into
//! the box, gets from it, sends beside it, is asked and answers, and the coins Lean needs to do the same.
//!
//! usage: replay_signing SET (rep3|shamir) T N SCENE...

use mqom::{Params, SecretKey};
use mqom_threshold::{
    KeyShare, MemoryStore, Order, PartySet, Presignature, Request, RoundPrice, Rule, Share,
};
use mqom_threshold::{SOURCES, Sid, Store, Ticket, confirm, default_quorum, generate, presign};
use mqom_threshold::{round1, round2, sign, split};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{Arc, Mutex};
use tf_cli::Backend;
use tf_core::{BitMatrix, Prg, prg::os_random};
use tf_mpc::{Abb, Input, Product, Security, Shared};
use tf_net::adversary::{draw, hex};
use tf_net::{Link, Net, Result, cheat, memory};

/// What a party has sent outside the calls of the box, by receiver.
#[derive(Default)]
struct Sent {
    in_box: AtomicBool,
    messages: Mutex<Vec<(usize, Vec<u8>)>>,
}

struct Tap(Box<dyn Link>, usize, Arc<Sent>);

impl Link for Tap {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        if !self.2.in_box.load(Relaxed) {
            self.2.messages.lock().unwrap().push((self.1, message.to_vec()));
        }
        self.0.send(depth, message)
    }
    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        self.0.recv(message)
    }
}

/// Runs `party` for each member and prints what it sends outside the box.
fn tapped<T: Send>(name: &str, members: PartySet, party: impl Fn(Net, &Arc<Sent>) -> T + Sync) -> Vec<T> {
    let (ids, party): (Vec<_>, _) = (members.iter().collect(), &party);
    let sent: Vec<Arc<Sent>> = ids.iter().map(|_| Arc::default()).collect();
    let results = std::thread::scope(|scope| {
        let start = |(links, sent): (Vec<Option<_>>, _)| {
            let tap = |(to, link): (_, Option<_>)| {
                Some(Box::new(Tap(link?, to, Arc::clone(sent))) as Box<dyn Link>)
            };
            let net = memory::named(links.into_iter().enumerate().map(tap).collect());
            scope.spawn(move || party(net, sent))
        };
        let threads: Vec<_> = memory::mesh(ids.len()).into_iter().zip(&sent).map(start).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    });
    for (from, sent) in ids.iter().zip(&sent) {
        let messages = sent.messages.lock().unwrap();
        messages.iter().for_each(|(to, bytes)| println!("msg {from} {}@{name} {}", ids[*to], hex(bytes)));
    }
    results
}

/// A box that keeps this party's inputs, the coins, the openings, and the order of inputs (0) and openings (1).
struct Recorder {
    backend: Box<dyn Abb>,
    sent: Arc<Sent>,
    inputs: Vec<Vec<u8>>,
    coins: Vec<Shared>,
    opened: Vec<Vec<u8>>,
    order: Vec<u8>,
}

impl Recorder {
    fn inner(&mut self) -> &mut dyn Abb {
        self.sent.in_box.store(true, Relaxed);
        &mut *self.backend
    }
}

impl Abb for Recorder {
    fn net(&mut self) -> &mut Net {
        self.sent.in_box.store(false, Relaxed);
        self.backend.net()
    }
    fn corruptions(&self) -> usize {
        self.backend.corruptions()
    }
    fn one(&self) -> &[bool] {
        self.backend.one()
    }
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.inner().random(rows, lanes).inspect(|coins| self.coins.push(coins.clone()))
    }
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.inputs.extend(inputs.iter().filter_map(|input| input.value).map(BitMatrix::to_bytes));
        self.order.push(0);
        self.inner().input(inputs)
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.inner().mul(products)
    }
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.inner().mul_masked(product, mask)
    }
    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        self.inner().gf256_inverse(bytes)
    }
    fn chi(&mut self, rows: &Shared) -> Result<Shared> {
        self.inner().chi(rows)
    }
    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        self.inner().gf128_mul(x, y)
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.order.push(1);
        let values = self.inner().open(values)?;
        self.opened.push(values.iter().flat_map(BitMatrix::to_bytes).collect());
        Ok(values)
    }
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.order.push(1);
        let value = self.inner().open_to(receiver, value)?;
        self.opened.extend(value.iter().map(BitMatrix::to_bytes));
        Ok(value)
    }
}

/// Flips one bit each time a site is visited, or randomizes every byte from that point onward, and stops at a failed
/// check like an honest party.
#[derive(Clone, Copy)]
struct Flip(&'static str, usize, bool);

impl cheat::Script for Flip {
    fn point(&mut self, site: &'static str, value: &mut [u8]) {
        if site == self.0 {
            value[self.1 / 8] ^= 1 << (self.1 % 8);
            if self.2 {
                Prg::from_os().fill(&mut value[self.1 / 8..]);
            }
        }
    }
    fn verdict(&mut self, _: &'static str, passed: bool) -> bool {
        passed
    }
}

struct Scene {
    params: &'static Params,
    backend: Backend,
    threshold: usize,
    parties: usize,
    corrupt: PartySet,
    coins: Prg,
    keys: Vec<KeyShare>,
    stores: Vec<MemoryStore>,
    runs: usize,
    rules: BTreeMap<Sid, Rule>,
    /// The log of the rule `External`, which the callers keep.
    log: BTreeMap<Sid, Vec<u8>>,
}

fn list(set: PartySet) -> String {
    if set.is_empty() { "-".into() } else { set.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(",") }
}

impl Scene {
    /// Runs `program` in the box, then opens and prints the first four coins.
    fn run<T: Send>(
        &self,
        name: &str,
        flip: Option<Flip>,
        program: impl Fn(&mut Recorder) -> T + Sync,
    ) -> Vec<(T, [Vec<Vec<u8>>; 2])> {
        let parties = tapped(name, PartySet::all(self.parties), |net, sent| {
            if let Some(flip) = flip.filter(|_| self.corrupt.iter().next() == Some(net.me() as u8)) {
                cheat::follow(flip);
            }
            sent.in_box.store(true, Relaxed);
            let (backend, sent) =
                (self.backend.start(net, Security::Malicious128).unwrap(), Arc::clone(sent));
            let (inputs, coins, opened, order) = Default::default();
            let mut abb = Recorder { backend, sent, inputs, coins, opened, order };
            let channel = abb.net().name();
            let output = program(&mut abb);
            let coins = abb.coins.clone();
            let coins = abb.inner().open(&coins.iter().take(4).collect::<Vec<_>>()).unwrap();
            (output, [abb.inputs, abb.opened], coins, channel, abb.order)
        });
        println!("channel {name} {}", hex(&parties[0].3));
        parties[0].2.iter().for_each(|coins| println!("coins {name} {}", hex(&coins.to_bytes())));
        parties.iter().enumerate().for_each(|(i, party)| println!("msg {i} {name}-order {}", hex(&party.4)));
        parties.into_iter().map(|(output, messages, ..)| (output, messages)).collect()
    }

    fn name(&mut self, kind: &str) -> String {
        self.runs += 1;
        format!("{kind}{}", self.runs)
    }

    fn honest(&self) -> impl Iterator<Item = u8> + use<> {
        let corrupt = self.corrupt;
        PartySet::all(self.parties).iter().filter(move |&i| !corrupt.contains(i))
    }

    fn start(&mut self, name: &str, corrupt: PartySet, dealt: bool) {
        let (params, threshold) = (self.params, self.threshold);
        println!("run {} {threshold} of {}, {name}", params.name(), self.parties);
        println!("set {}\ngroup {} {threshold}\ncorrupt {}", params.name(), self.parties, list(corrupt));
        println!("sources {} {}", hex(SOURCES[0].as_bytes()), hex(SOURCES[1].as_bytes()));
        self.corrupt = corrupt;
        if dealt {
            let secret = SecretKey::generate(params);
            println!("dealt {}", hex(secret.solution()));
            self.keys = split(&secret, threshold, self.parties).unwrap();
        } else {
            let parties = self.run("gen", None, |abb| {
                let share = generate(abb, params, threshold).unwrap();
                confirm(abb.net(), &share).unwrap();
                share
            });
            for (i, (_, [_, opened])) in parties.iter().enumerate() {
                opened.iter().for_each(|value| println!("msg gen {i} {}", hex(value)));
            }
            self.keys = parties.into_iter().map(|party| party.0).collect();
        }
        self.keys.iter().for_each(|key| println!("key {} {}", key.me(), hex(&key.to_bytes())));
        self.stores = self.keys.iter().map(MemoryStore::new).collect();
    }

    /// The first corrupt party may change its inputs. Lean tests that the batch ends as `expected` says.
    fn presign(&mut self, request: Request, flip: Option<Flip>, expected: &str) -> Vec<Presignature> {
        let name = self.name("box");
        let rule = Rule::ALL.iter().find(|entry| entry.1 == request.rule).unwrap().0;
        let (signers, price) = (list(request.signers), hex(&request.round_price.0.to_le_bytes()));
        println!("step presign {name} {signers} {rule} {} {price} {expected}", request.count);
        let party = |abb: &mut Recorder| {
            let me = abb.net().me();
            presign(abb, &self.keys[me], &self.stores[me], &request)
        };
        let mut batch = Vec::new();
        for (i, (output, [inputs, opened])) in self.run(&name, flip, party).into_iter().enumerate() {
            let pads = if request.signers.contains(i as u8) { request.count } else { 0 };
            inputs.iter().skip(pads).for_each(|share| println!("msg {i} {name}-key {}", hex(share)));
            opened.iter().for_each(|value| println!("msg {name} {i} {}", hex(value)));
            match output {
                Err(error) => println!("end {i}-{name} stop {error}"),
                Ok(output) => {
                    inputs[..pads].iter().for_each(|input| println!("msg {i} {name} {}", hex(input)));
                    // A record ends with a checksum, which is left out.
                    let records = output.iter().filter_map(|pre| self.stores[i].read(pre.sid()).ok());
                    let records = records.map(|record| hex(&record[..record.len() - 16]));
                    let all: Vec<_> = output.iter().map(|pre| hex(&pre.to_bytes())).chain(records).collect();
                    println!("end {i}-{name} out {}", all.join(" "));
                    batch = output;
                }
            }
        }
        self.rules.extend(batch.iter().map(|pre| (pre.sid(), request.rule)));
        batch
    }

    /// Under the rule `External`, an honest caller first enters the message in the log.
    fn approves(&mut self, i: u8, sid: Sid, message: &[u8]) -> bool {
        self.rules.get(&sid) != Some(&Rule::External)
            || self.corrupt.contains(i)
            || self.log.entry(sid).or_insert(message.to_vec()) == message
    }

    /// Round 1 behind the caller of party `i`. Honest parties are the only ones printed.
    fn first(&mut self, from: &str, i: u8, sid: Sid, quorum: PartySet, message: &[u8]) -> Option<Share> {
        let approved = self.approves(i, sid, message);
        let order = Order { sid, quorum, message };
        let (key, store) = (&self.keys[usize::from(i)], &self.stores[usize::from(i)]);
        let answer = approved.then(|| round1(key, store, &order).ok()).flatten();
        self.print(from, i, &[&[1], &sid, &quorum.to_bytes(), message], answer)
    }

    fn second(&self, from: &str, i: u8, sid: Sid, message: &[u8], ticket: &Ticket) -> Option<Share> {
        let answer = round2(&self.keys[usize::from(i)], &self.stores[usize::from(i)], sid, message, ticket);
        self.print(from, i, &[&[2], &sid, &ticket.to_bytes(), message], answer.ok())
    }

    /// A refusal is an empty message. Lean tests that all requests from `refused` are refused.
    fn print(&self, from: &str, i: u8, request: &[&[u8]], answer: Option<Share>) -> Option<Share> {
        if !self.corrupt.contains(i) {
            if from != "coordinator" {
                println!("step ask {from} {i}");
            }
            println!("msg {from} {i} {}", hex(&request.concat()));
            println!("msg {i} {from} {}", hex(&answer.as_ref().map_or(vec![], Share::to_bytes)));
        }
        answer
    }

    /// An honest coordinator, whose failure is an empty message.
    fn sign(
        &mut self,
        pre: &Presignature,
        [quorum, last]: [PartySet; 2],
        message: &[u8],
        expected: &str,
    ) -> Vec<Ticket> {
        let (sid, key) = (pre.sid(), *self.keys[0].public_key());
        println!("step sign {} {} {} {} {expected}", hex(&sid), list(quorum), list(last), hex(message));
        let answers: Vec<_> =
            quorum.iter().map(|i| self.first("coordinator", i, sid, quorum, message).unwrap()).collect();
        let tickets = pre.tickets(&key, message, &answers).unwrap();
        let ticket = |i| &tickets[pre.signers().position(i).unwrap()];
        let shares: Vec<_> =
            last.iter().map(|i| self.second("coordinator", i, sid, message, ticket(i))).collect();
        let shares: Option<Vec<_>> = shares.into_iter().collect();
        let signature = shares.and_then(|shares| pre.combine(&key, message, &tickets[0], &shares).ok());
        println!("msg coordinator world {}", hex(&signature.unwrap_or_default()));
        tickets
    }

    /// As in `tmqom`, the members of the quorum exchange their answers.
    fn sign_directly(&mut self, pre: &Presignature, quorum: PartySet, message: &[u8]) {
        let (name, order) = (self.name("direct"), Order { sid: pre.sid(), quorum, message });
        println!("step direct {name} {} {} {}", hex(&order.sid), list(quorum), hex(message));
        assert!(quorum.iter().all(|i| self.approves(i, order.sid, message)));
        let signatures = tapped(&name, quorum, |mut net, _| {
            let i = usize::from(quorum.iter().nth(net.me()).unwrap());
            sign(&mut net, &self.keys[i], &self.stores[i], pre, &order)
        });
        for (i, signature) in quorum.iter().zip(signatures) {
            match signature {
                Ok(signature) => println!("end {i}-{name} out {}", hex(&signature)),
                Err(error) => println!("end {i}-{name} stop {error}"),
            }
        }
    }

    fn subset(&mut self, of: PartySet, size: usize) -> PartySet {
        let mut members: Vec<_> = of.iter().collect();
        members.sort_by_cached_key(|_| draw(&mut self.coins));
        PartySet::new(members.into_iter().take(size))
    }

    /// A quorum that the rule allows.
    fn quorum(&mut self, pre: &Presignature) -> PartySet {
        let (signers, first) = (pre.signers(), usize::from(pre.signers().iter().next().unwrap()));
        match self.rules[&pre.sid()] {
            Rule::Allot => {
                default_quorum(&self.keys[first], &self.stores[first], pre.sid()).unwrap().unwrap()
            }
            Rule::Overlap => self.subset(signers, (signers.len() + self.threshold).div_ceil(2)),
            Rule::External => self.subset(signers, self.threshold),
        }
    }

    /// Every set of holders with two messages, in random order.
    fn requests(&mut self, pre: &Presignature, message: &[u8]) {
        // A refused request binds only the log.
        for i in self.honest() {
            let others = PartySet::new(PartySet::all(self.parties).iter().filter(|&j| j != i));
            self.first("refused", i, pre.sid(), others, b"never signed");
            self.first("refused", i, [0; 32], pre.signers(), message);
        }
        let sets = (0..1u32 << self.parties).map(|bits| PartySet::from_bytes(bits.to_le_bytes()));
        let mut requests: Vec<_> = sets.flat_map(|set| self.honest().map(move |i| (set, i))).collect();
        requests.extend(requests.clone());
        let mut order: Vec<_> = (0..requests.len()).collect();
        order.sort_by_cached_key(|_| draw(&mut self.coins));
        for n in order {
            let message = if 2 * n < requests.len() { message } else { b"another message" };
            self.first("forger", requests[n].1, pre.sid(), requests[n].0, message);
        }
    }

    /// Every ticket for every holder, with another message and with each element altered.
    fn false_tickets(&mut self, pre: &Presignature, message: &[u8], tickets: &[Ticket]) {
        for i in self.honest() {
            let own = pre.signers().position(i);
            for (_, ticket) in tickets.iter().enumerate().filter(|entry| Some(entry.0) != own) {
                self.second("refused", i, pre.sid(), message, ticket);
            }
            let ticket = &tickets[own.unwrap_or(0) % tickets.len()];
            self.second("refused", i, pre.sid(), b"another message", ticket);
            self.second("refused", i, [0; 32], message, ticket);
            for element in 0..5 {
                let mut bytes = ticket.to_bytes();
                bytes[16 * element + draw(&mut self.coins) % 16] ^= 1 << (draw(&mut self.coins) % 8);
                self.second("refused", i, pre.sid(), message, &Ticket::from_bytes(&bytes).unwrap());
            }
        }
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let params = Params::ALL.into_iter().find(|params| params.name() == args[0]).unwrap();
    let backend = args[1].parse().unwrap();
    let (threshold, parties): (usize, usize) = (args[2].parse().unwrap(), args[3].parse().unwrap());
    let (keys, stores, runs, rules, log) = Default::default();
    let (all, nobody, coins) = (PartySet::all(parties), PartySet::new([]), Prg::from_os());
    let mut s =
        Scene { params, backend, threshold, parties, corrupt: nobody, coins, keys, stores, runs, rules, log };
    let request = |signers, rule, count| Request { signers, rule, count, round_price: RoundPrice::ZERO };
    for scene in &args[4..] {
        let message = os_random::<45>();
        match scene.as_str() {
            "one" => {
                s.start("one signature", nobody, false);
                let pre = s.presign(request(all, Rule::External, 1), None, "passes").remove(0);
                let (quorum, last) = (s.quorum(&pre), s.subset(all, threshold));
                s.sign(&pre, [quorum, last], &message, "signs");
                s.sign_directly(&pre, last, &message);
            }
            // Two batches under each rule, with all holders and with some, and with corrupt parties that follow the protocol.
            "overlap" | "allot" | "external" => {
                let rule = Rule::ALL.iter().find(|entry| entry.0 == scene).unwrap().1;
                let corrupt = s.subset(all, threshold - 1);
                s.start(scene, corrupt, rule == Rule::Allot);
                let some = s.subset(all, parties - 1);
                let first = s.presign(request(all, rule, 2), None, "passes");
                let few = s.subset(all, threshold - 1);
                s.presign(request(few, rule, 1), None, "refused");
                let second = s.presign(
                    Request { round_price: RoundPrice::LOW, ..request(some, rule, 1) },
                    None,
                    "passes",
                );
                let mut tickets = Vec::new();
                for pre in [&first[1], &second[0]] {
                    let (quorum, last) = (s.quorum(pre), s.subset(pre.signers(), threshold));
                    s.sign(pre, [quorum, last], &message, "signs");
                    s.sign_directly(pre, quorum, &message);
                    let again = if rule == Rule::Allot { quorum } else { pre.signers() };
                    tickets = s.sign(pre, [again, pre.signers()], &message, "signs");
                    s.false_tickets(pre, &message, &tickets);
                    s.requests(pre, &message);
                }
                s.false_tickets(&first[0], &message, &tickets);
                s.requests(&first[0], &message);
            }
            // A shifted share of each secret stops the run; the key is usable again afterwards.
            "shares" => {
                let corrupt = s.subset(PartySet::all(threshold), 1);
                s.start("shifted key shares", corrupt, true);
                for element in 0..4 {
                    let flip = Flip("key share", 128 * element + draw(&mut s.coins) % 128, false);
                    s.presign(request(all, Rule::Overlap, 1 + element % 2), Some(flip), "stops");
                }
                let pre = s.presign(request(all, Rule::Overlap, 1), None, "passes").remove(0);
                s.sign(&pre, [all, all], &message, "signs");
            }
            // In its MAC key and in its pads of the ticket and the table, a corrupt signer inputs other values than its seed gives.
            "pads" => {
                let corrupt = s.subset(all, 1);
                s.start("other inputs", corrupt, true);
                let (honest, table) = (PartySet::new(s.honest()), 11 + 3 * parties);
                for (row, expected) in [(2, "signs"), (9, "fails"), (table, "signs")] {
                    let flip = Flip("signer's masks", 128 * row + draw(&mut s.coins) % 128, row == table);
                    let pre = s.presign(request(all, Rule::Overlap, 1), Some(flip), "passes").remove(0);
                    s.sign(&pre, [all, honest], &message, expected);
                    if row == table {
                        s.sign(&pre, [all, all], &message, "fails");
                    }
                }
            }
            _ => panic!("unknown scene"),
        }
    }
}
