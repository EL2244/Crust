//! Closes a block of two payments in the recursive design, and writes what another prover of the block circuit needs.
//!
//!     close-input inputs DIR N     writes key, tag, k, list and input.0 to input.N-1 into DIR, and times the N closes
//!     close-input forge DIR OUT    strikes the constraints that stop a false list, and writes the forged block to OUT
//!     close-input large OUT G N    after forge: times N closes of a block that claims G payments, under the struck files
//!     close-input seals DIR N FILE times N closes under each shape of the seal in FILE
//!     close-input key DIR          prints the registry key of the circuit files
//!
//! DIR holds the sixteen circuits, as circuits.sh writes them. An input holds words 166 to 207 of every block of
//! the table, the accumulator and the eight public words. A list is the anchor, and then for each bundle the number of
//! its words and these words.
use circuits::host::{setting, System};
use ledger::bundle::{Body, Note};
use ledger::chain::Chain;
use ledger::net::Net;
use ledger::scenario::{Run, ToyLane, Wallet};
use ledger::stamp::{self, Host, Stamp};
use ledger::witness::Witness;
use ledger::{bytes, Rng, W};
use prover::hash::bytes_of;
use prover::matrix::{Circuit, Csr, Table};
use prover::node::{Object, Oracle, Provers, Strings};
use prover::prove::{Coins, Stop};
use prover::shape::Shape;
use std::cell::{Cell, RefCell};
use std::fs;
use std::time::Instant;

const SEAL: u64 = 65;
const MOVE: u64 = 7;

/// The system, keeping the last table that it was asked to prove.
struct Keeping<'a> {
    system: &'a System,
    table: RefCell<Option<Table>>,
    /// When that table was ready.
    ready: Cell<Instant>,
    /// An output to claim in place of the true one, in the next step of `mv`.
    claim: Option<W>,
}
impl Provers for Keeping<'_> {
    fn key(&self) -> W {
        self.system.proofs.key
    }
    fn oracle(&self) -> Box<dyn Oracle + '_> {
        self.system.proofs.oracle()
    }
    fn checker(&self) -> Box<dyn Oracle + '_> {
        self.system.proofs.checker()
    }
    fn salt(&self, id: u64, table: &mut Table, salt: &W) -> bool {
        self.system.proofs.salt(id, table, salt)
    }
    fn prove(&self, id: u64, table: Table, coins: Option<Coins>, attempt: u64) -> Result<Vec<u64>, Stop> {
        self.ready.set(Instant::now());
        *self.table.borrow_mut() = Some(table.clone());
        self.system.proofs.prove(id, table, coins, attempt)
    }
}
impl stamp::Prover for Keeping<'_> {
    type Object = Object;
    /// A step that fails gives an object without a proof.
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let (r, mut wit) = (&self.system.relations, wit.clone());
        if wit.id as u64 == MOVE {
            wit.out = self.claim.take().unwrap_or(wit.out);
        }
        let strings = Strings::new(&[0; 4], None, [0; 4]);
        self.system.proofs.frames.step(self, wit.id as u64, children, &r.filling(&wit), &strings, None).unwrap_or_default()
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
type H<'a> = Host<'a, Keeping<'a>>;

fn host<'a>(net: &'a Net, system: &'a System) -> H<'a> {
    Host::new(net, Keeping { system, table: RefCell::new(None), ready: Cell::new(Instant::now()), claim: None })
}

/// A chain with some mints, and the merged proof of two payments.
fn payments(h: &mut H) -> (Chain, Stamp<Object>) {
    let (net, mut rng) = (h.net, Rng::seeded(1));
    let mut lane = ToyLane(Rng::seeded(2));
    let mut r = Run { chain: Chain::genesis(net), blocks: vec![], objects: vec![], lane: &mut lane };
    let (mut alice, bob) = (Wallet::single(net, 1), Wallet::single(net, 2));
    r.fund(net, &mut rng, &mut alice, 4);
    r.idle(net, 3);
    let mut pay = |h: &mut H| {
        let plan = alice.plan(net, &mut rng, 2, &[bob.addr.pk], 700, 60);
        alice.pay(h, &r.chain, &plan, 6, None)
    };
    let (s, t) = (pay(h), pay(h));
    let both = h.merge(&r.chain, &r.chain.tip(), &s, &t).expect("the stamps merge");
    (r.chain, both)
}

fn words(net: &Net, bodies: &[Body]) -> Vec<Vec<W>> {
    bodies.iter().map(|b| b.words(net)).collect()
}
fn list(net: &Net, bodies: &[Body], anchor: &W) -> Vec<u8> {
    let mut o = bytes(&[*anchor]);
    for w in words(net, bodies) {
        o.extend((w.len() as u32).to_le_bytes());
        o.extend(bytes(&w));
    }
    o
}

fn input(h: &H, seal: &Object) -> Vec<u8> {
    let (shape, t) = (&h.prover.system.proofs.frames.spec(SEAL).shape, h.prover.table.borrow());
    let t = t.as_ref().unwrap();
    let mut w: Vec<u64> = (0..shape.cap()).flat_map(|u| t.block(u)[166..shape.words()].to_vec()).collect();
    w.extend(&seal.acc);
    w.extend(t.statement(shape));
    bytes_of(&w).to_vec()
}

fn median(mut t: Vec<f64>) -> f64 {
    t.sort_by(f64::total_cmp);
    t[t.len() / 2]
}

/// Closes the block n times. Returns the seal's length and the median times, in ms, to rerandomize, to fill the block
/// circuit's table, to seal (which includes the filling) and to check.
fn closes(
    h: &mut H,
    (chain, both): (Chain, Stamp<Object>),
    n: usize,
    mut each: impl FnMut(usize, &H, &Stamp<Object>),
) -> (usize, [f64; 4]) {
    let (mut t, mut len, bundles) = ([vec![], vec![], vec![], vec![]], 0, words(h.net, &both.bodies));
    for i in 0..n {
        let a = Instant::now();
        let fresh = h.cut(&chain, &chain.tip(), &both, |_| true).expect("the stamp lifts");
        let b = Instant::now();
        let sealed = h.seal(&fresh);
        let c = Instant::now();
        let evidence = sealed.node.object.bytes();
        assert!(h.prover.system.check_words(h.net, &bundles, &sealed.node.anchor, true, &evidence));
        for (v, d) in t.iter_mut().zip([b - a, h.prover.ready.get() - b, c - b, c.elapsed()]) {
            v.push(1e3 * d.as_secs_f64());
        }
        len = evidence.len();
        each(i, h, &sealed);
    }
    (len, t.map(median))
}

fn write_statement(dir: &str, net: &Net, key: &W, list: &[u8]) {
    let prefix = u64::from_le_bytes(*b"pq-hash\0");
    fs::write(format!("{dir}/key"), bytes(&[*key])).unwrap();
    fs::write(format!("{dir}/tag"), bytes(&[[prefix, 0, 0, net.net], net.chid])).unwrap();
    fs::write(format!("{dir}/list"), list).unwrap();
}

/// Rerandomizes the two payments, but claims the bodies that `change` makes of theirs.
fn false_move(h: &mut H, change: impl FnOnce(&Chain, &mut Vec<Body>)) -> (Chain, Stamp<Object>) {
    let (chain, both) = payments(h);
    let (tip, mut bodies) = (chain.tip(), both.bodies.clone());
    change(&chain, &mut bodies);
    h.prover.claim = stamp::root(h.net, &words(h.net, &bodies), &tip.word);
    let mut fresh = h.cut(&chain, &tip, &both, |_| true).unwrap();
    fresh.node.y = stamp::statement(h.net, &mut h.book, &bodies).0;
    fresh.bodies = bodies;
    (chain, fresh)
}
fn other_fee(_: &Chain, bodies: &mut Vec<Body>) {
    bodies[0].fee += 1;
}
/// Bodies of n payments that were never proved.
fn unproved(net: &Net, chain: &Chain, n: usize) -> Vec<Body> {
    let (mut w, mut rng) = (Wallet::single(net, 9), Rng::seeded(2));
    let pk = w.addr.pk;
    let one = |_| {
        w.notes.push(Note { pk, v: 1000, psi: rng.word(), rcm: rng.word() });
        w.plan(net, &mut rng, 1, &[pk], 10, 60).body(net, chain.tip().e, 3)
    };
    (0..n).map(one).collect()
}

fn forge(dir: &str, out: &str) {
    let (net, frames) = &setting(dir);
    let honest = System::load(net, dir, frames.clone());
    let mut h = host(net, &honest);
    assert!(false_move(&mut h, other_fee).1.node.object.proof.is_empty(), "the true circuit refuses the false list");
    let mut c = Circuit::load(&honest.proofs.frames.spec(MOVE).shape, &format!("{dir}/c.{MOVE}")).unwrap();
    let failed = c.failures(h.prover.table.borrow().as_ref().unwrap());
    println!("constraints of mv that refuse the false list: {}", failed.len());
    for (s, row) in failed {
        assert_eq!(s, 3, "a linear constraint");
        let (old, mut new, y) = (&c.top[3], Csr::default(), row - c.base(3));
        (0..old.rows()).for_each(|r| new.push(if r == y { &[] } else { old.row(r) }));
        c.top[3] = new;
    }
    fs::create_dir_all(out).unwrap();
    fs::copy(format!("{dir}/variant"), format!("{out}/variant")).unwrap();
    for s in &frames.specs {
        for x in ["c", "p", "w"] {
            fs::copy(format!("{dir}/{x}.{}", s.id), format!("{out}/{x}.{}", s.id)).unwrap();
        }
    }
    c.save(&format!("{out}/c.{MOVE}")).unwrap();
    let mut struck = System::load(net, out, frames.clone());
    struck.proofs.key = honest.proofs.key;
    let mut h = host(net, &struck);
    let fresh = false_move(&mut h, other_fee).1;
    let forged = list(net, &fresh.bodies, &fresh.node.anchor);
    let sealed = h.seal(&fresh);
    println!("with them struck, and the key kept: proved {}", !sealed.node.object.proof.is_empty());
    write_statement(out, net, &honest.proofs.key, &forged);
    fs::write(format!("{out}/input.0"), input(&h, &sealed.node.object)).unwrap();
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let dir = &a[2];
    let (net, frames) = setting(dir);
    let report = |(len, t): (usize, [f64; 4])| {
        format!("{len} B; rerandomize {:.0} ms, table {:.0} ms, seal {:.0} ms, check {:.1} ms", t[0], t[1], t[2], t[3])
    };
    match a[1].as_str() {
        "inputs" | "large" => {
            let mut system = System::load(&net, dir, frames);
            if a[1] == "large" {
                system.proofs.key = ledger::word(&fs::read(format!("{dir}/key")).unwrap());
            }
            let mut h = host(&net, &system);
            let block = match a[1].as_str() {
                "large" => false_move(&mut h, |c, b| *b = unproved(&net, c, a[3].parse().unwrap())),
                _ => payments(&mut h),
            };
            let r = closes(&mut h, block, a[a.len() - 1].parse().unwrap(), |i, h, s| {
                write_statement(dir, &net, &system.proofs.key, &list(&net, &s.bodies, &s.node.anchor));
                fs::write(format!("{dir}/input.{i}"), input(h, &s.node.object)).unwrap();
            });
            fs::write(format!("{dir}/k"), bytes_of(&prover::registry::block_file())).unwrap();
            println!("seal: {}", report(r));
        }
        "forge" => forge(dir, &a[3]),
        "seals" => {
            for line in fs::read_to_string(&a[4]).unwrap().lines().filter(|l| !l.starts_with('#')) {
                // name b,R,0,k,levels../rho,a,log mu, as in levels.py
                let (name, shape) = line.split_once(' ').unwrap();
                let v: Vec<u64> = shape.split([',', '/']).map(|x| x.parse().unwrap()).collect();
                let head = [v[0], v[1], 1, 2, 0, 1, 3 << 32 | v[3], (v.len() as u64 - 7) / 4];
                let mut frames = frames.clone();
                frames.specs.iter_mut().find(|s| s.id == SEAL).unwrap().shape = Shape::from_words(&[&head, &v[4..]].concat());
                let system = System::load(&net, dir, frames);
                let mut h = host(&net, &system);
                let block = payments(&mut h);
                println!("{name}: {}", report(closes(&mut h, block, a[3].parse().unwrap(), |_, _, _| ())));
            }
        }
        "key" => {
            let key = System::load(&net, dir, frames).proofs.key;
            println!("{}", bytes(&[key]).iter().map(|b| format!("{b:02x}")).collect::<String>());
        }
        _ => panic!("usage: see the head of main.rs"),
    }
}
