//! chain-files DIR WIDE GAP OUT: runs the ledger's scenario with real proofs on the circuits in DIR, and writes what the
//! Lean validator reads. OUT/blocks holds, for each block, the number of its parts and each part with its length: header,
//! transparent part (empty), body, proofs. OUT/t.N holds the witness of step N: the id, the words of a block and the
//! blocks. OUT/i.N holds the table of the inner proof that step N verifies: the words of a line and the lines in use.
//! OUT/named lists the three wallets' accounts and their minted notes. OUT/mint holds one further block, with 1,000 mints
//! of the largest value. OUT/other holds the first block proof, made again from its table under another cipher.
use circuits::host::{setting, System};
use circuits::variant;
use ledger::{bundle::{Mint, Note}, bytes, chain::{Block, Pack}, net::MAX, scenario::*, stamp, wire, witness::Witness, Rng, W};
use prover::{block::*, hash::*, matrix::Table, node::*, prove::*, wide::triple};
use std::cell::RefCell;

/// Switches the prover's hash to another cipher. run.sh fills this in, in a copy of the code.
fn other_cipher(_on: bool) {}

struct Recording<'a> {
    system: &'a System,
    formats: [inner::Format; 2],
    out: String,
    steps: usize,
    table: RefCell<Vec<u64>>,
    other: RefCell<Vec<Vec<u64>>>,
}
impl Provers for Recording<'_> {
    fn key(&self) -> W {
        self.system.proofs.key
    }
    fn oracle(&self) -> Box<dyn Oracle + '_> {
        self.system.proofs.oracle()
    }
    fn salt(&self, id: u64, table: &mut Table, salt: &W) -> bool {
        self.system.proofs.salt(id, table, salt)
    }
    fn prove(&self, id: u64, table: Table, coins: Option<Coins>, attempt: u64) -> Result<Vec<u64>, Stop> {
        let (sh, mut t) = (&self.system.proofs.frames.spec(id).shape, table.clone());
        let mut o = vec![id, sh.words() as u64];
        if sh.wide() {
            for u in sh.zb()..sh.cap() {
                let mut z = [&vec![0; t.off][..], &t.block(u)[..sh.words() - t.off]].concat();
                z.resize(256, 0);
                triple::fill(&mut z);
                o.extend(&z[..sh.words()]);
            }
        } else {
            let (st, mut scratch) = (t.stride, vec![0; 1 << 14]);
            t.w[sh.zb() * st..].chunks_mut(16 * st).for_each(|w| trace16(w, st, &mut scratch[..2 * 16 * RW]));
            (sh.zb()..sh.cap()).for_each(|u| o.extend(&t.block(u)[..sh.words()]));
        }
        *self.table.borrow_mut() = o;
        if id == 65 && self.other.borrow().is_empty() {
            other_cipher(true);
            let p = (0..8).find_map(|i| self.system.proofs.prove(id, table.clone(), None, i).ok());
            other_cipher(false);
            self.other.borrow_mut().extend(p);
        }
        self.system.proofs.prove(id, table, coins, attempt)
    }
}
impl stamp::Prover for Recording<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let (r, strings) = (&self.system.relations, Strings::new(&[0; 4], None, [0; 4]));
        let o = self.system.proofs.frames.step(self, wit.id as u64, children, &r.filling(wit), &strings, None).expect("an honest step");
        let write = |x: &str, w: &[u64]| std::fs::write(format!("{}/{x}.{}", self.out, self.steps), bytes_of(w)).unwrap();
        write("t", &self.table.borrow());
        if let [p] = &mut self.other.borrow_mut()[..] {
            if !p.is_empty() {
                let a = Object { proof: std::mem::take(p), ..o.clone() };
                std::fs::write(format!("{}/other", self.out), a.bytes()).unwrap();
            }
        }
        if let Some(x) = &wit.inner {
            let f = &self.formats[x.service as usize];
            let mut t = inner::Table::new(f, x.hist);
            for (j, reads) in x.reads.iter().enumerate() {
                if x.service {
                    t.service_run(f, j, &x.words[j], reads);
                } else {
                    t.key_run(f, j, x.ports[j].1, reads);
                }
            }
            write("i", &[&[f.words() as u64][..], &t.words].concat());
        }
        self.steps += 1;
        o
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
/// A block holds the digest of the byte 1 and the object.
struct Digests(ToyLane);
impl Lane for Digests {
    fn evidence(&mut self, object: Vec<u8>) -> Vec<u8> {
        bytes(&[plain(&[vec![1], object].concat())])
    }
    fn mine(&mut self, packs: &[Pack], pay: Option<W>) -> Option<Vec<Mint>> {
        self.0.mine(packs, pay)
    }
    fn deposit(&mut self) -> (W, W, u64) {
        self.0.deposit()
    }
    fn exit(&mut self, v: u64) -> W {
        self.0.exit(v)
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (net, frames) = setting(&a[1]);
    let system = System::load(&net, &a[1], frames);
    let formats = variant::formats(variant::of_dir(&a[1]), net.chid);
    let rec = Recording { system: &system, formats, out: a[4].clone(), steps: 0, table: RefCell::default(), other: RefCell::default() };
    let (mut h, mut lane) = (stamp::Host::new(&net, rec), Digests(ToyLane(Rng::seeded(2))));
    let mut run = run(&mut h, &mut lane, a[2].parse().unwrap(), a[3].parse().unwrap());
    let mint = Block { packs: vec![], mints: (1..=1000).map(|i| Mint { id: [i; 4], kappa: [8; 4], v: MAX }).collect() };
    run.chain.push(&net, &mint);
    let (mut o, mut last, mut objects) = (vec![], 0, run.objects.iter());
    for (b, anchor) in run.blocks.iter().chain([&mint]).zip(&run.chain.anchors[1..]) {
        last = o.len();
        let mut parts = vec![bytes(&[anchor.word, wire::block_root(&net, b)]), vec![], wire::block(b)];
        parts.extend(b.packs.iter().map(|_| [&[1], &objects.next().unwrap()[..]].concat()));
        o.extend((parts.len() as u64).to_le_bytes());
        for p in parts {
            o.extend((p.len() as u64).to_le_bytes());
            o.extend(p);
        }
    }
    std::fs::write(format!("{}/blocks", a[4]), &o[..last]).unwrap();
    std::fs::write(format!("{}/mint", a[4]), &o[last..]).unwrap();
    // the scenario's wallets, and the notes that its first blocks mint to them
    let wallets = [Wallet::single(&net, 1), Wallet::single(&net, 2), Wallet::shared(&net, 3, 4, 5)];
    let mut named = vec![wallets.len() as u64];
    for w in &wallets {
        let p = &w.account.policy;
        named.extend([p.t, p.seats.len() as u64].into_iter().chain(p.seats.iter().flat_map(|s| [s.0, s.1].concat())));
        named.extend([p.hv, w.addr.beta].concat());
    }
    let mut rng = Rng::seeded(1);
    for m in run.blocks.iter().flat_map(|b| &b.mints) {
        let rcm = rng.word();
        let Some(w) = wallets.iter().find(|w| Note { pk: w.addr.pk, v: 0, psi: rcm, rcm }.kappa(&net) == m.kappa) else { break };
        named.extend([w.addr.ak, w.addr.nk, rcm, Mint::psi(&net, &m.id)].concat().into_iter().chain([m.v]));
    }
    std::fs::write(format!("{}/named", a[4]), bytes_of(&named)).unwrap();
    let count = |id| h.steps.iter().filter(|x| **x as u64 == id).count();
    let by_id: Vec<String> = system.proofs.frames.specs.iter().map(|s| format!("{} {}", s.name, count(s.id))).collect();
    let bodies = || run.blocks.iter().flat_map(|b| &b.packs).flat_map(|p| &p.bodies);
    println!("{} blocks, {} block proofs, {} payments", run.blocks.len(), run.objects.len(), bodies().count());
    println!("{} steps: {}", h.steps.len(), by_id.join(", "));
}
