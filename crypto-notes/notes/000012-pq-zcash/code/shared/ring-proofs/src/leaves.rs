//! The circuits around the regions: plain leaves that hash the keys, and output one digest.
pub use crate::regions::Signed;
use crate::regions::*;
use prover::cx::*;
use prover::hash::*;
use prover::matrix::Circuit;
use prover::node::{Failure, Frames, Object, Provers, System};
use prover::prove::Stop;
use shifted_keys::signer::{Link, Params};
use shifted_keys::words::{tag, Chain};

/// The ledger's hash H_t of a string of words, BLAKE3 of the tag block and the string. The tag block is a constant.
pub fn tagged(c: &mut Cx, chain: &Chain, t: u64, m: &[In]) -> Dv {
    let first = compress(&IVW, &words_from(&chain.block(t)).try_into().unwrap(), 0, lf(64, START));
    let (blocks, iv) = (1 + m.len().div_ceil(8), c.cd(&IVW));
    assert!(blocks > 1 && m.len() % 4 == 0);
    let (mut s, mut cv) = (c.cd(&first), vec![]);
    for b in 1..blocks {
        let (part, last) = (&m[8 * b - 8..m.len().min(8 * b)], b % 16 == 15 || b + 1 == blocks);
        let flags = START * (b % 16 == 0) as u64 + END * last as u64 + ROOT * (last && blocks <= 16) as u64;
        let (t, l) = (c.ck(b as u64 / 16), c.ck(lf(8 * part.len() as u64, flags)));
        s = c
            .compress(
                &t,
                &l,
                &std::array::from_fn(|i| if i < 4 { In::Wire(&s[i]) } else { *part.get(i - 4).unwrap_or(&In::Zero) }),
                None,
            )
            .1;
        if last {
            cv.push(std::mem::replace(&mut s, iv.clone()));
        }
    }
    fn join(c: &mut Cx, iv: &Dv, cv: &[Dv], root: u64) -> Dv {
        if cv.len() == 1 {
            return cv[0].clone();
        }
        let h = cv.len().next_power_of_two() / 2;
        let (a, b, l) = (join(c, iv, &cv[..h], 0), join(c, iv, &cv[h..], 0), c.ck(lf(64, PARENT + root)));
        c.compress(&Kv::default(), &l, &std::array::from_fn(|i| In::Wire(&[iv, &a, &b][i / 4][i % 4])), None).1
    }
    join(c, &iv, &cv, ROOT)
}
/// H_t of digests.
pub fn hash(c: &mut Cx, chain: &Chain, t: u64, m: &[&Dv]) -> Dv {
    tagged(c, chain, t, &m.iter().flat_map(|d| d.iter()).map(In::Wire).collect::<Vec<_>>())
}
fn pick<'a>(w: &'a [Kv], at: &[u32]) -> Vec<In<'a>> {
    at.iter().map(|i| In::Wire(&w[*i as usize])).collect()
}
fn key_digest(c: &mut Cx, p: &Params, w: &[Kv], t1: &[u32]) -> Dv {
    tagged(c, &Chain { net: p.chain.net, id: p.pid }, tag::KD, &pick(w, t1))
}
/// The links of 2^k keys. Returns (lk, kd) for each.
pub fn links(c: &mut Cx, p: &Params, r: &LinkRegion, words: &[Vec<u64>], salts: &[[u8; 64]]) -> Vec<[Dv; 2]> {
    let w = c.bit_region(&r.g.r, words);
    let one = |(w, salt): (&Vec<Kv>, &[u8; 64])| {
        let m: Vec<In> = words_from(salt).into_iter().map(In::New).chain(pick(w, &r.h)).collect();
        [tagged(c, &p.chain, tag::LK, &m), key_digest(c, p, w, &r.t1)]
    };
    w.iter().zip(salts).map(one).collect()
}
/// What a circuit sees of a row: the digest of its key, the word signed, the builds' hash (scheme 3) and the row's number.
pub struct Seen {
    pub kd: Dv,
    pub phi: Dv,
    pub bw: Option<Dv>,
    pub number: Kv,
}
/// 2^k rows. The caller must constrain the numbers.
pub fn rows(c: &mut Cx, p: &Params, r: &RowRegion, words: &[Vec<u64>]) -> Vec<Seen> {
    let w = c.bit_region(&r.g.r, words);
    let one = |w: &Vec<Kv>| {
        let (kd, four) = (key_digest(c, p, w, &r.t1), |i: u32| dv(&w[i as usize..]));
        c.eqd(&kd, &four(r.kd));
        Seen { kd, phi: four(r.phi), bw: r.bw.map(four), number: w[r.number as usize].clone() }
    };
    w.iter().map(one).collect()
}
/// The private data of a leaf: the words of each copy of the region and, for links, the salts.
#[derive(Clone)]
pub struct Data {
    pub words: Vec<Vec<u64>>,
    pub salts: Vec<[u8; 64]>,
}
impl Data {
    pub fn links(r: &LinkRegion, k: &[&Link]) -> Data {
        Data { words: r.witnesses(k), salts: k.iter().map(|k| k.salt).collect() }
    }
    pub fn rows(r: &RowRegion, s: &[&Signed]) -> Data {
        Data { words: r.witnesses(s), salts: vec![] }
    }
    /// For set-up.
    pub fn blank(words: usize, copies: usize) -> Data {
        Data { words: vec![vec![0; words]; copies], salts: vec![[0; 64]; copies] }
    }
}
/// The code of a leaf: it calls links or rows first, and returns the output.
pub type Code<'a> = &'a dyn Fn(&mut Cx, &Data) -> Dv;
pub fn run(f: &Frames, mode: Mode, id: u64, key: &Dg, code: Code, d: &Data) -> (Cx, Object) {
    let mut c = Cx::new(mode, &f.spec(id).shape);
    let out = code(&mut c, d);
    let (ports, a) = f.leaf(&mut c, id, key, &dval(&out));
    c.eqd(&out, &ports.root);
    (c, a)
}
pub fn lay(f: &Frames, id: u64, code: Code, blank: &Data) -> Circuit {
    run(f, Mode::Setup, id, &[0; 4], code, blank).0.finish(id).1.unwrap()
}
/// Proves a leaf. The proof hides nothing, and must stay inside a proof that does.
pub fn prove(sys: &System, id: u64, code: Code, d: &Data) -> Result<Object, Failure> {
    let (c, mut a) = run(&sys.frames, Mode::Witness, id, &sys.key, code, d);
    if !c.ok {
        return Err(Failure::Circuit);
    }
    let table = c.finish(id).0;
    for i in 0..8 {
        match sys.prove(id, table.clone(), None, i) {
            Ok(p) => return Ok(Object { proof: p, ..std::mem::take(&mut a) }),
            Err(Stop::Invalid) => return Err(Failure::Circuit),
            Err(Stop::Unlucky) => (),
        }
    }
    Err(Failure::Attempts)
}
/// Whether a leaf's proof is accepted, with all four matrix claims true.
pub fn verify(sys: &System, a: &Object) -> bool {
    sys.frames.verify(&sys.key, a, &mut *sys.oracle())
}
