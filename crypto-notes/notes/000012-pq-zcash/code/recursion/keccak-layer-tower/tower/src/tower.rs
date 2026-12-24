//! The tower (Section E): a base layer for any front end, then layers that prove the Keccak calls of the layer below.
use crate::{
    bits::*,
    field::Gf,
    keccak,
    layer::*,
    link::Link,
    params::*,
    relation::Front,
    rounds::*,
    sha::*,
    trace::Trace,
    transcript::{key, NONCE_BITS},
};
use std::sync::atomic::Ordering::Relaxed;

pub struct Tower {
    pub params: Params,
    pub layers: Vec<Layer>,
    /** the field E of each layer of Section B */
    pub fields: Vec<Option<Gf>>,
    pub id: Digest,
}
/// bits that each layer sends, and the Keccak calls that open each hidden layer
#[derive(Default, Debug, Clone)]
pub struct Report {
    pub bits: Vec<usize>,
    pub calls: Vec<usize>,
    pub seconds: Vec<f64>,
    pub nonce_bits: usize,
    /** message bits, bits ground, seed bits, and 1 if the raw seed is the challenge, for every round */
    pub rounds: Vec<Vec<(usize, f64, usize, u8)>>,
}

pub fn plan(p: &Fields) -> Plan {
    Plan { frob: p.list("frob"), folds: p.lists("folds"), tail: p.num("tail") }
}

impl Tower {
    /// for a base circuit that the parameters name
    pub fn new(text: &str) -> Tower {
        Tower::over(text, &[])
    }
    /// The id names the parameters and 'base', a digest of the base circuit.
    pub fn over(text: &str, base: &[u8]) -> Tower {
        let params = Params::parse(text);
        let n = params.layers.len();
        let layers = params.layers.iter().enumerate().map(|(i, p)| Layer::new(&params.tower, p, i as u8, i + 1 == n)).collect();
        let fields = params.layers.iter().map(|p| (p.num("s") <= 128).then(|| Gf::new(p.num("s") as u32))).collect();
        Tower { id: sha256(&[params.text.as_bytes(), base].concat()), params, layers, fields }
    }
    fn context(&self, x: &[u8]) -> Context {
        Context { id: self.id, start: keccak::key_state(&key(&self.id, x), self.layers[0].keccak), statement: x.to_vec() }
    }
    fn trace(&self, i: usize, calls: usize) -> Trace {
        let p = &self.layers[i].p;
        Trace::new(calls, &p.schedule(), self.layers[i].keccak, p.num("inv"))
    }
    /// the front end of layer i, over the decision of the layer below
    fn upper<'a>(&'a self, i: usize, trace: &'a Trace, link: &'a Link, d: &'a Decision) -> LayeredFront<'a, Trace> {
        let (e, below) = (self.fields[i].as_ref().unwrap(), &self.layers[i - 1]);
        LayeredFront {
            rel: trace,
            e,
            plan: plan(&self.layers[i].p),
            equations: link.equations(below, d, trace, e.s),
            describe: vec![],
            batch: Box::new(move |c| link.batch(below, d, trace, e, c)),
        }
    }
    fn step<F: Front>(
        &self,
        i: usize,
        cx: &mut Context,
        front: &F,
        w: &F::Wires,
        wire: &mut BitWriter,
        fault: Fault,
        rep: &mut Report,
    ) -> Option<()> {
        let (t0, mut part) = (std::time::Instant::now(), BitWriter::default());
        let open = self.layers[i].prove(cx, front, w, &mut part, fault);
        wire.put_bits(&part.bytes, part.len);
        rep.bits.push(part.len);
        rep.rounds.push(self.layers[i].ground(front));
        let Some(open) = open else {
            rep.seconds.push(t0.elapsed().as_secs_f64());
            return Some(());
        };
        let d = self.layers[i].verify(cx, front, &mut BitReader::new(&part.bytes))?;
        let link = Link::new(&self.layers[i], &d, &cx.start);
        rep.calls.push(link.calls);
        let trace = self.trace(i + 1, link.calls);
        let w = trace.wires(&link.inputs(self.layers[i].keccak, &open));
        rep.seconds.push(t0.elapsed().as_secs_f64());
        let front = self.upper(i + 1, &trace, &link, &d);
        self.step(i + 1, cx, &front, &w, wire, fault, rep)
    }
    pub fn prove<F: Front>(&self, x: &[u8], front: &F, w: &F::Wires, fault: Fault) -> (Vec<u8>, Report) {
        let (mut wire, mut rep) = (BitWriter::default(), Report::default());
        NONCE_BITS.store(0, Relaxed);
        self.step(0, &mut self.context(x), front, w, &mut wire, fault, &mut rep).unwrap();
        rep.nonce_bits = NONCE_BITS.load(Relaxed) as usize;
        (wire.bytes, rep)
    }
    fn check<F: Front>(&self, i: usize, cx: &mut Context, front: &F, wire: &mut BitReader) -> Option<()> {
        let d = self.layers[i].verify(cx, front, wire)?;
        if self.layers[i].last {
            return wire.done().then_some(());
        }
        let link = Link::new(&self.layers[i], &d, &cx.start);
        let trace = self.trace(i + 1, link.calls);
        let front = self.upper(i + 1, &trace, &link, &d);
        self.check(i + 1, cx, &front, wire)
    }
    pub fn verify<F: Front>(&self, x: &[u8], front: &F, proof: &[u8]) -> bool {
        self.check(0, &mut self.context(x), front, &mut BitReader::new(proof)).is_some()
    }
}
