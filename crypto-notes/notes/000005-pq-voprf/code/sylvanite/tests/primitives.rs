//! The reference's vectors for edge cases of the building blocks.
mod common;
use sylvanite_core::params::HW;
use serde_json::Value;
use sha2::{Digest, Sha256};
use sylvanite::Suite;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::xof::{Stream, Xof, hash};
use sylvanite_core::{pack, sample, transcript as tr};

fn load(name: &str) -> Value {
    let path = format!("{}/../../vectors/{name}.json", env!("CARGO_MANIFEST_DIR"));
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
}
fn hx(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}
fn words(v: &Value) -> Vec<u64> {
    pack::bytes_to_words(&hx(v)).unwrap()
}
fn num(v: &Value) -> i128 {
    v.as_i64().map_or_else(|| v.as_str().unwrap().parse().unwrap(), Into::into)
}
fn nums(v: &Value) -> Vec<i128> {
    list(v).iter().map(num).collect()
}
fn list(v: &Value) -> &Vec<Value> {
    v.as_array().unwrap()
}
fn wide<T: Copy + Into<i128>>(v: &[T]) -> Vec<i128> {
    v.iter().map(|&x| x.into()).collect()
}
fn coins(c: &Value, n: usize) -> Vec<u64> {
    let mut out = vec![0; n];
    Stream::new(words(&c["tag"])[0], &words(&c["seed"]).try_into().unwrap(), num(&c["sid"]) as u64).fill(&mut out);
    out
}
fn same_digest<T: Copy + Into<i128>>(v: &[T], c: &Value) {
    let b: Vec<u8> = v.iter().flat_map(|&x| (x.into() as i64).to_le_bytes()).collect();
    assert_eq!(Sha256::digest(b)[..], hx(&c["sha256"]), "{c}");
}

struct Given(std::vec::IntoIter<u64>);
impl Xof for Given {
    fn word(&mut self) -> u64 {
        self.0.next().unwrap()
    }
    fn fill(&mut self, out: &mut [u64]) {
        out.iter_mut().for_each(|x| *x = self.word())
    }
}

#[test]
fn common() {
    let (v, cx) = (load("primitives"), Ctx::new(sylvanite::V192::PARAMS));
    for c in list(&v["H"]) {
        assert_eq!(hash(words(&c["tag"])[0], &words(&c["m"]))[..], words(&c["out"]));
    }
    for c in list(&v["HF_HP"]) {
        let mut t = tr::Transcript::new(words(&c["tag"])[0]);
        list(&c["fields"]).iter().for_each(|f| t.field(&hx(f)));
        let b = t.block();
        assert_eq!(b[..HW], words(&c["HF"]));
        assert_eq!(cx.fc.to_bytes(&cx.fc.from_wide(&b[..12])), hx(&c["HP"]));
    }
    for c in list(&v["Stream"]) {
        assert_eq!(coins(c, 40), words(&c["first_40_words"]));
    }
    for c in list(&v["Pack"]) {
        let (x, mut w) = (nums(&c["values"]).iter().map(|&x| x as u64).collect::<Vec<_>>(), vec![]);
        pack::pack(num(&c["b"]) as u32, &x, &mut w);
        assert_eq!(w, words(&c["out"]));
    }
    for c in list(&v["Unpack_fail"]) {
        assert_eq!(pack::unpack(num(&c["b"]) as u32, num(&c["n"]) as usize, u64::MAX, &words(&c["in"]), 0), None);
    }
    for c in list(&v["enc"]) {
        assert_eq!(cx.fc.from_bytes(&hx(&c["in"])).is_some(), c["valid"] == true);
    }
    // A ladder with no steps returns the base samples.
    for c in list(&v["Base"]) {
        let mut out = vec![0; num(&c["M"]) as usize];
        sample::gauss(&[], &coins(c, sample::gauss_words(&[], out.len())), &mut out);
        same_digest(&out, c);
    }
    let c = &v["Base_words"];
    let mut out = vec![0; num(&c["M"]) as usize];
    sample::gauss(&[], &words(&c["words"]), &mut out);
    assert_eq!(wide(&out), nums(&c["out"]));
    for c in list(&v["CBD2"]) {
        let mut out = vec![0; num(&c["n"]) as usize];
        sample::cbd2(&coins(c, out.len().div_ceil(16)), &mut out);
        same_digest(&out, c);
    }
    for c in list(&v["Bits"]) {
        let mut out = vec![0; num(&c["n"]) as usize];
        sample::bits(&coins(c, out.len().div_ceil(64)), &mut out);
        assert_eq!(wide(&out), nums(&c["out"]));
    }
    for c in list(&v["Shuffle"]) {
        let mut x: Vec<u32> = nums(&c["in"]).iter().map(|&x| x as u32).collect();
        sample::shuffle(&coins(c, x.len()), &mut x);
        assert_eq!(wide(&x), nums(&c["out"]));
    }
    for c in list(&v["Query_small"]) {
        let (tag, h, gr) = (words(&c["tag"])[0], words(&c["h"]).try_into().unwrap(), num(&c["gr"]) as u32);
        let nonce = tr::grind(tag, &h, gr).unwrap();
        assert_eq!(nonce as i128, num(&c["nonce"]));
        let got = tr::queries(tag, &h, nonce, gr, num(&c["D"]).ilog2(), num(&c["l"]) as usize);
        let got = got.map(|p| p.iter().map(|&x| x as i128).collect::<Vec<_>>());
        assert_eq!(got, c["out"].is_array().then(|| nums(&c["out"])));
    }
}

fn suite<S: Suite>() {
    let (all, cx) = (load(S::NAME), Ctx::new(S::PARAMS));
    let pd: Vec<u8> = cx.s.pd.iter().flat_map(|w| w.to_le_bytes()).collect();
    assert_eq!(hx(&all["pd"]), pd, "the vectors are for other parameters");
    let (v, zq, q) = (&all["primitives"], &cx.rg.zq, cx.s.q);
    let given = [
        vec![q, q - 1 + (0xff << 56), u64::MAX, 0],
        [vec![q; 255], vec![1], vec![q; 255], vec![2]].concat(),
        [vec![1], vec![q; 256], vec![2]].concat(),
    ];
    for (w, c) in given.into_iter().zip(list(&v["Unif_words"])) {
        let mut out = [0; 2];
        let ok = tr::uniform_fill(&mut Given(w.into_iter()), q, zq.bits, &mut out);
        assert_eq!(ok.then(|| wide(&out)), c["out"].is_array().then(|| nums(&c["out"])));
    }
    same_digest(&cx.tinv, &v["t_inverse_hat"]);
    for c in list(&v["Compress"]) {
        let b = num(&c["b"]) as u32;
        let map = |f: &dyn Fn(u64) -> u64, x: &Value| nums(x).iter().map(|&x| f(x as u64) as i128).collect::<Vec<_>>();
        assert_eq!(map(&|x| pack::compress_vec(zq, &[x], b)[0], &c["x"]), nums(&c["compress"]));
        assert_eq!(map(&|y| pack::decompress(zq, y, b), &c["y"]), nums(&c["decompress"]));
    }
    for c in list(&v["Frac_Lift"]) {
        let mu = cx.fc.from_bytes(&hx(&c["mu"])).unwrap();
        let frac: Vec<u8> = cx.sl.centre(&cx.fc, &mu).iter().flat_map(|x| x.to_le_bytes()).collect();
        assert_eq!(Sha256::digest(frac)[..], hx(&c["frac_sha256_le128"]));
        same_digest(&cx.sl.round_lift(&cx.fc, &mu), &c["lift"]);
        assert_eq!(cx.fc.to_bytes(&cx.chi(&mu)), hx(&c["chi"]));
    }
    let s = &cx.s;
    for (l, c) in [s.lad_r, s.lad_w, s.lad_y1, s.lad_y2, s.lad_beta, s.pk.lad_g].iter().zip(list(&v["Gauss"])) {
        let (steps, mut out) = (&l.steps[..l.len], [0; 300]);
        sample::gauss(steps, &coins(c, sample::gauss_words(steps, 300)), &mut out);
        same_digest(&out, c);
    }
    let c = &v["Coset"];
    let centres: Vec<u128> = list(&c["c"]).iter().map(|x| u128::from_str_radix(x.as_str().unwrap(), 16).unwrap()).collect();
    let (steps, mut out) = (&s.lad_beta.steps[..s.lad_beta.len], vec![0; centres.len()]);
    sample::coset(steps, s.kappa_beta, &centres, &coins(c, sample::coset_words(steps, out.len())), &mut out);
    assert_eq!(wide(&out), nums(&c["out"]));
}

each_suite!(suite);
