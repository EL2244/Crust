//! The prover's shapes, matrices and keys in the second verifier's terms.
use prover::circuit::{Circuit, Csr, Kdf, NS};
use reference::{check::*, field::F, matrices::*, region::Text, shape::Shape, verify::*};

pub fn shape(c: &Circuit) -> Shape {
    let s = &c.sh;
    let mut t = format!("{},{},{},{},{},{},{}", s.nb, s.rows, s.lanes, s.zk as u8, s.ns, s.bin, s.nfin);
    for l in &s.lv { t += &format!(",{},{},{},{}", l.k, l.d, l.t, l.g); }
    if let Some(p) = s.pin { t += &format!("/{},{},{}", p.rho, p.a, p.mm); }
    let sh = Shape::parse(&format!("{t}@{}", s.dom));
    match region(c) { Some(r) => sh.with_region(r.numbers()), None => sh }
}
/// The region, read back from the words that its digest covers.
pub fn region(c: &Circuit) -> Option<Text> { c.reg.as_ref().map(|r| Text::parse(&r.text()).expect("the region's text")) }
pub fn matrices(c: &Circuit) -> Matrices {
    let list = |part: &[Csr], first: &dyn Fn(usize) -> usize| -> Vec<Entry> {
        let row = |s: usize, n: usize| part[s].row(n).iter().map(move |e| Entry { matrix: s as u8, row: (first(s) + n) as u32, column: e.0, coefficient: F(e.1 .0) });
        (0..NS).flat_map(|s| (0..part[s].ptr.len()).flat_map(move |n| row(s, n))).collect()
    };
    Matrices { glue: list(&c.top, &|s| c.base(s)), copied: list(&c.rep, &|_| 0), kb: c.kb, tb: c.tb, region: region(c) }
}
/// The portable Check for a registry whose accumulators have one value.
pub fn table(r: &step::Registry) -> Table {
    let rows = r.e.iter().flatten().map(|e| {
        let c = r.c[e.id].as_ref().unwrap();
        Row { id: e.id, shape: shape(c), band: e.band, format: r.format[e.id].map(|f| (f.ng, f.nb, f.ib)), matrices: matrices(c) }
    });
    let (kdf, reg) = (r.p.kdf, r.reg);
    Table { reg, rows: rows.collect(), keys: Box::new(move |dom, rank| derive(kdf, dom, rank, reg)) }
}
fn derive(kdf: Kdf, dom: u64, rank: u64, key: base::Dg) -> Keys {
    match kdf {
        Kdf::Level => Keys::cell(dom, rank, key),
        Kdf::Tagged(gen) => Keys::registry(gen, dom, rank, key),
        Kdf::Words(gen) => Keys::words(gen, dom, rank, key),
    }
}
pub fn keys(c: &Circuit, rank: u64) -> Keys { derive(c.kdf, c.sh.dom, rank, c.vk) }
/// The second verifier for one circuit.
pub struct Second { pub shape: Shape, pub matrices: Matrices, key: Box<dyn Fn(u64) -> Keys + Send + Sync> }
impl Second {
    pub fn of(c: &Circuit) -> Second {
        let (kdf, dom, key) = (c.kdf, c.sh.dom, c.vk);
        Second { shape: shape(c), matrices: matrices(c), key: Box::new(move |rank| derive(kdf, dom, rank, key)) }
    }
    pub fn run(&self, x: &[u64; 8], proof: &[u64], hints: Hints, o: &Options) -> Run {
        run(&self.shape, (self.key)(x[6]), x[1..].try_into().unwrap(), proof, hints, o)
    }
    pub fn summed(&self, x: &[u64; 8], proof: &[u64], o: &Options) -> Run { self.run(x, proof, Hints::Summed(&self.matrices), o) }
    pub fn tables(&self, x: &[u64; 8], proof: &[u64], o: &Options) -> Run { self.run(x, proof, Hints::Tables(&self.matrices), o) }
    pub fn accepts(&self, x: &[u64; 8], proof: &[u64]) -> bool {
        x[0] == 1 && verify(&self.shape, (self.key)(x[6]), x[1..].try_into().unwrap(), proof, &self.matrices)
    }
}
