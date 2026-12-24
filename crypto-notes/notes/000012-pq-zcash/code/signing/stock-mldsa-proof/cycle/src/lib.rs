//! The registry ST: the recursive design with an ML-DSA-87 signature checked in a proof of its own.
#[path = "../../../stock-signer-row-lemmas/src/column.rs"]
mod column;
#[path = "../../../stock-signer-row-lemmas/src/expand.rs"]
mod expand;
pub mod ml;

use circuits::{compile::*, fill::Plan, host, program::*, variant};
use ledger::keys::Stock;
use ledger::net::{tag, Net};
use ledger::{bytes, stamp, witness::Witness, W};
use ml::*;
use mldsa::{native::S87, stock};
use prover::cx::{dval, Cx, Mode};
use prover::hash::{bytes_of, words_from};
use prover::matrix::Circuit;
use prover::node::*;
use prover::prove::Stop;
use std::cell::RefCell;
use std::sync::Arc;
use std::time::Instant;

/// The device's side.
pub struct Signer(pub Arc<Ml>);
impl Stock for Signer {
    fn leaf_word(&self, net: &Net, xi: &W, salt: &W) -> W {
        net.h2(KZ, salt, &self.0.kd(net, &stock::keygen(&S87, bytes_of(xi).try_into().unwrap()).0))
    }
    fn reply(&self, xi: &W, salt: &W, msg: &W, rnd: &W) -> Vec<u64> {
        let (pk, sk) = stock::keygen(&S87, bytes_of(xi).try_into().unwrap());
        let mut b = [bytes(&[*salt]), pk, stock::sign(&S87, &sk, bytes_of(rnd).try_into().unwrap(), CTX, bytes_of(msg))].concat();
        b.resize(b.len().next_multiple_of(8), 0);
        words_from(&b)
    }
}
/// The test network under this signer, in the variant that the folder names.
pub fn network(ml: &Arc<Ml>, dir: &str) -> Net {
    let mut net = circuits::host::setting(dir).0;
    net.stock = Some(Box::new(Signer(ml.clone())));
    net
}

/// The base's circuits, with a slot for ml in place of each signature check, and ml.
pub fn specs(ml: &Ml, v: variant::Variant) -> Vec<Spec> {
    let mut specs = sixteen_at(v);
    for s in &mut specs {
        s.slots.extend(vec![vec![ID]; checks(s.id)]);
    }
    let shape = ml.shape(v);
    specs.push(Spec { id: ID, name: "ml", shape, rank: 0, iota: 5, slots: vec![], trap: false, passes: false, copies: None });
    specs
}
fn checks(id: u64) -> usize {
    match id {
        8 => 2,
        9 | 11 => 1,
        _ => 0,
    }
}

/// The circuit ml, with its frame.
pub fn leaf(frames: &Frames, ml: &Ml, net: &Net, mode: Mode, key: &W, w: Vec<u64>, salt: &W) -> (Cx, Object) {
    let mut c = Cx::new(mode, &frames.spec(ID).shape);
    let out = ml.build(&mut c, net, w, salt);
    let (ports, a) = frames.leaf(&mut c, ID, key, &dval(&out));
    c.eqd(&out, &ports.root);
    // the frame of a leaf leaves its rank, public word 6, free
    c.eqk(&c.at(c.one() + 6), &c.ck(frames.spec(ID).rank));
    (c, a)
}

/// Lays out ST in the folder `to`, from the base's relations in `from`. In null, sgx and rl the signature rows go,
/// the word that they opened is tied to the output of a child, and a seat's two words change places.
/// Returns, for each id, the room for calls and the calls used.
pub fn lay(ml: &Ml, net: &Net, from: &str, to: &str) -> Vec<(u64, usize, usize)> {
    let v = variant::of_dir(from);
    let frames = Frames { specs: specs(ml, v), consts: Constants::new(&net.cv(tag::TRAP)) };
    let put = |x: &str, id: u64, w: &[u64]| std::fs::write(format!("{to}/{x}.{id}"), bytes_of(w)).unwrap();
    let one = |s: &Spec| {
        let (id, n) = (s.id, checks(s.id));
        let mut image = if id == ID { vec![0] } else { words(&std::fs::read(format!("{from}/p.{id}")).unwrap()) };
        if n > 0 {
            let mut app = parse(&image).remove(0);
            assert!(app.name == "app" && app.swap_halves(&net.cv(tag::KEYLEAF)) == n);
            for (_, name) in app.ports.iter_mut().filter(|p| p.1 >= 1100) {
                let (check, limb) = ((*name - 1100) / 4, *name % 4);
                *name = 4 + 10 * ((s.slots.len() - n) as u32 + check) + limb;
            }
            image = write(&[app]);
        }
        let (mut cx, frame) = if id == ID {
            (leaf(&frames, ml, net, Mode::Setup, &[0; 4], vec![0; ml.region.io.len()], &[0; 4]).0, vec![])
        } else {
            let (cx, ports) = frames.setup(id);
            let zone = cx.one() & !255;
            (cx, ports.columns().iter().map(|c| c - zone).collect())
        };
        let mut t = Target::new(&mut cx);
        let c = compile(&mut t, &parse(&image), &frame);
        put("w", id, &Plan::new(&c, t.copies()).to_words());
        put("p", id, &image);
        let k = cx.copies().0;
        let left = cx.left(prover::cx::Part::Main)[0] + if k > 1 { k * cx.left(prover::cx::Part::Copies)[0] } else { 0 };
        cx.finish(id).1.unwrap().save(&format!("{to}/c.{id}")).unwrap();
        let room = s.shape.cap() - s.shape.zb() - 1;
        (id, room, room - left)
    };
    let _ = std::fs::copy(format!("{from}/variant"), format!("{to}/variant"));
    std::thread::scope(|t| {
        let jobs: Vec<_> = frames.specs.iter().map(|s| t.spawn(|| one(s))).collect();
        jobs.into_iter().map(|j| j.join().unwrap()).collect()
    })
}

/// All that provers and validators load.
pub struct St<'a> {
    pub ml: Arc<Ml>,
    pub net: &'a Net,
    pub host: host::System,
    /// the proof of ml on the filler, with its input: idle checks all take the same one
    filler: RefCell<Option<(Vec<u64>, Object)>>,
}
impl<'a> St<'a> {
    pub fn load(ml: &Arc<Ml>, net: &'a Net, dir: &str) -> St<'a> {
        let frames = Frames { specs: specs(ml, variant::of_dir(dir)), consts: Constants::new(&net.cv(tag::TRAP)) };
        let relations = host::Relations::load(net, dir, &frames.specs.iter().map(|s| s.id).collect::<Vec<_>>());
        let load = |s: &Spec| Circuit::load(&s.shape, &format!("{dir}/c.{}", s.id)).expect("a circuit file");
        let circuits = frames.specs.iter().map(load).collect();
        let host = host::System::new(relations, System::with_regions(frames, circuits, vec![ml.region.clone()]));
        St { ml: ml.clone(), net, host, filler: RefCell::default() }
    }
    /// Proves ml on given words of the region. The proof hides nothing, and must stay inside a proof that does.
    pub fn prove_words(&self, w: Vec<u64>, salt: &W) -> Result<Object, Failure> {
        let (c, a) = leaf(&self.host.proofs.frames, &self.ml, self.net, Mode::Witness, &self.host.proofs.key, w, salt);
        let table = c.finish(ID).0;
        for i in 0..8 {
            match self.host.proofs.prove(ID, table.clone(), None, i) {
                Ok(proof) => return Ok(Object { proof, ..a }),
                Err(Stop::Invalid) => return Err(Failure::Circuit),
                Err(Stop::Unlucky) => (),
            }
        }
        Err(Failure::Attempts)
    }
    /// The same for a message and a device's reply.
    pub fn prove_ml(&self, msg: &W, reply: &[u64]) -> Result<Object, Failure> {
        if 8 * reply.len() < 32 + PK_BYTES + SIG_BYTES {
            return Err(Failure::Relation);
        }
        let b = &bytes_of(reply)[32..];
        let w = self.ml.words(&b[..PK_BYTES], msg, &b[PK_BYTES..][..SIG_BYTES]).ok_or(Failure::Relation)?;
        self.prove_words(w, reply[..4].try_into().unwrap())
    }
    /// One step, after the proofs of ml that its signature checks take.
    pub fn step(&self, children: &[&Object], wit: &Witness) -> Result<Object, Failure> {
        let mut signed = vec![];
        for s in &wit.sigs {
            if s.len() < 8 {
                return Err(Failure::Relation);
            }
            let known = self.filler.borrow().as_ref().filter(|f| f.0 == *s).map(|f| f.1.clone());
            signed.push(known.map_or_else(|| self.prove_ml(s[..4].try_into().unwrap(), &s[4..]), Ok)?);
            if s[..8] == [0; 8] {
                *self.filler.borrow_mut() = Some((s.clone(), signed.last().unwrap().clone()));
            }
        }
        self.host.step(&children.iter().copied().chain(&signed).collect::<Vec<_>>(), wit)
    }
}

/// The system as the ledger's prover, with the time of each step in seconds.
pub struct Timed<'a> {
    pub st: &'a St<'a>,
    pub times: Vec<(usize, f64)>,
}
impl stamp::Prover for Timed<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let t = Instant::now();
        let o = self.st.step(children, wit).unwrap_or_else(|e| panic!("a step of circuit {}: {e:?}", wit.id));
        self.times.push((wit.id, t.elapsed().as_secs_f64()));
        o
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
