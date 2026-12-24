//! Key generation driven by hand, as a coordinator that may lie drives it, and the tools of a corrupt party.
#![allow(dead_code, unused_imports)]
use crate::common::Ends;
use crate::common::{certificate, named};
use mldsa::encode::{SecretParts, pk_decode, sk_encode};
pub use mldsa::ring::{add, centre, from_signed, mul, sub};
use mldsa::{MAX_K, MAX_L, Set};
pub use nunatak_stateless::bytes::Code;
pub use nunatak_stateless::engine::{self, Proof, Window, interpolate, open_window};
pub use nunatak_stateless::extension::Fq16;
pub use nunatak_stateless::keygen::key::{self, VALUES};
pub use nunatak_stateless::keygen::seeds::{
    self, Certificate, Dealing, Forward, Header, Hello, Item, Listed, Purpose,
};
pub use nunatak_stateless::keygen::wire::{Delivery, Given, Reply, Request, Signatures, Tags};
pub use nunatak_stateless::keygen::{Disk, Party, Published};
pub use nunatak_stateless::keys::{Keys, PIECE_LEN};
pub use nunatak_stateless::oracle::{Key, RULES, View, prf, view};
pub use nunatak_stateless::{Abort, ext};

/// A purpose among four identity keys, with the secrets, the purpose seeds, the hellos and the dealings of draw 0.
pub struct Setup {
    pub purpose: Purpose,
    pub secrets: Vec<zeroize::Zeroizing<Vec<u8>>>,
    pub sigmas: Vec<[u8; 64]>,
    pub hellos: Vec<Hello>,
    pub dealings: Vec<Dealing>,
}

impl Setup {
    pub fn new() -> Setup {
        let mut identities = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        let mut secrets = Vec::new();
        for i in 0..4 {
            let (pk, sk) = ext::identity(&[i as u8 + 51; 32]);
            identities[i] = pk;
            secrets.push(sk);
        }
        let purpose = Purpose { task: b"a key by hand".to_vec(), identities, rules: RULES };
        let pi = purpose.digest();
        let sigmas: Vec<[u8; 64]> =
            (0..4).map(|i| seeds::purpose_seed(&secrets[i], &pi, 0, &[i as u8 + 61; 32])).collect();
        let hellos: Vec<Hello> = (0..4)
            .map(|i| Hello::make(i, 0, &sigmas[i], &secrets[i], &purpose.identities, &pi).unwrap())
            .collect();
        let dealings = (0..4)
            .map(|i| Dealing::make(i, 0, &sigmas[i], &secrets[i], &purpose.identities, &pi, &hellos).unwrap())
            .collect();
        Setup { purpose, secrets, sigmas, hellos, dealings }
    }

    /// Party i with its purpose seed alone on disk: a party at the start, or a copy of its disk from before its mark.
    pub fn fresh(&self, i: usize) -> Party {
        named(Party::new(i, &self.purpose, &self.secrets[i], &[i as u8 + 61; 32]).unwrap())
    }

    /// The four parties at the start.
    pub fn parties(&self) -> Vec<Party> {
        (0..4).map(|i| self.fresh(i)).collect()
    }

    /// Party i after a restart from its own disk.
    pub fn restart(&self, i: usize, p: &Party) -> Party {
        self.restore(i, &p.disk().encode()).unwrap()
    }

    /// Party i from stored bytes.
    pub fn restore(&self, i: usize, disk: &[u8]) -> Result<Party, Abort> {
        Party::restore(i, &self.purpose, &self.secrets[i], disk)
    }

    /// The certificate of coordinator k on a list with these accepts.
    pub fn certify(&self, list: &Listed, accepts: Signatures, k: usize) -> Option<Box<Certificate>> {
        let pi = self.purpose.digest();
        Some(certificate(&pi, &seeds::list_digest(&pi, list), accepts, k))
    }

    /// The list of two dealers.
    pub fn list(&self, a: usize, b: usize) -> Listed {
        vec![self.dealings[a].header.clone(), self.dealings[b].header.clone()]
    }

    /// Party j's items from all dealings of draw 0.
    pub fn items(&self, j: usize) -> Vec<(Header, Item)> {
        items_for(&self.dealings, j)
    }

    /// A new purpose seed of party i for a draw number.
    pub fn drawn(&self, i: usize, draw: u8) -> [u8; 64] {
        seeds::purpose_seed(&self.secrets[i], &self.purpose.digest(), draw, &[100 + draw; 32])
    }
}

/// Party j's items in some dealings.
pub fn items_for(dealings: &[Dealing], j: usize) -> Vec<(Header, Item)> {
    let mut out = Vec::new();
    for d in dealings {
        if let Some(k) = d.item_for(j) {
            out.push((d.header.clone(), d.items[k].clone()));
        }
    }
    out
}

/// A party's reply to a request.
pub fn ask(p: &mut Party, r: &Request) -> Result<Reply, Abort> {
    p.answer(&r.encode()).map(|b| Reply::decode_named(&b).expect("a reply").1)
}

/// One window of all products of a round, taken by three parties.
pub fn window(segment: usize, who: [usize; 3]) -> Window {
    Window { segment, lo: 0, hi: VALUES, parties: who }
}

/// The step at which a party refused, and the party.
pub type Refused = (&'static str, usize);
/// An accept with the points of the squares.
pub type Accepted = (Vec<u8>, Vec<u32>);

/// A party's accept of a list, with its points for the window of three parties.
pub fn accept(
    p: &mut Party,
    j: usize,
    list: &Listed,
    deals: Vec<(Header, Item)>,
    who: [usize; 3],
) -> Result<Accepted, Refused> {
    let r = Request::List { list: list.clone(), deals, forwards: Vec::new(), windows: vec![window(0, who)] };
    match ask(p, &r) {
        Ok(Reply::Accept { sig, mut points }) => Ok((sig, points.remove(0))),
        _ => Err(("list", j)),
    }
}

/// The accepts of three parties.
pub fn accepts(
    s: &Setup,
    parties: &mut [Party],
    list: &Listed,
    who: [usize; 3],
) -> Result<Vec<Accepted>, Refused> {
    let mut out = Vec::new();
    for j in who {
        out.push(accept(&mut parties[j], j, list, s.items(j), who)?);
    }
    Ok(out)
}

/// The MACs for party j, at each sender's place.
pub fn tags_for(sent: &[(Vec<u32>, Tags)], who: [usize; 3], j: usize) -> Tags {
    let mut t = [[0u8; 32]; 4];
    for k in 0..3 {
        t[who[k]] = sent[k].1[j];
    }
    t
}

/// The replies o1 and o2, and each party's vector of the cubes with its MACs.
pub struct Cubes {
    pub replies: Vec<Vec<u32>>,
    pub vectors: Vec<(Vec<u32>, Tags)>,
    pub commits: Signatures,
}

/// Steps 8 and 9 among three parties that accepted, with true replies: the commits, the check and the cubes.
pub fn to_cubes(
    s: &Setup,
    parties: &mut [Party],
    list: &Listed,
    who: [usize; 3],
    accepted: &[Accepted],
) -> Result<Cubes, Refused> {
    let certificate = s.certify(list, (0..3).map(|k| (who[k], accepted[k].0.clone())).collect(), 0);
    let o1 = open_window(&window(0, who), &[&accepted[0].1, &accepted[1].1, &accepted[2].1]);
    let (mut commits, mut points): (Signatures, Vec<Vec<u32>>) = (Vec::new(), Vec::new());
    for j in who {
        let r = Request::Commit {
            certificate: certificate.clone(),
            opened: o1.clone(),
            windows: vec![window(1, who)],
        };
        match ask(&mut parties[j], &r) {
            Ok(Reply::Commit { sig, points: mut p }) => {
                commits.extend(sig.map(|s| (j, s)));
                points.push(p.remove(0));
            }
            _ => return Err(("commit", j)),
        }
    }
    let o2 = open_window(&window(1, who), &[&points[0], &points[1], &points[2]]);
    let mut proofs = Vec::new();
    for j in who {
        let r = Request::Prove { opened: o2.clone(), windows: vec![window(0, who), window(1, who)] };
        match ask(&mut parties[j], &r) {
            Ok(Reply::Proof { proof, tags }) => proofs.push((proof, tags)),
            _ => return Err(("prove", j)),
        }
    }
    let mut ends = Vec::new();
    for j in who {
        let shown = (0..3).map(|k| (who[k], proofs[k].0.clone(), proofs[k].1[j], None)).collect();
        match ask(&mut parties[j], &Request::Ends { proofs: shown }) {
            Ok(Reply::Ends { ends: e, tags }) => ends.push((e, tags)),
            _ => return Err(("ends", j)),
        }
    }
    let mut vectors = Vec::new();
    for j in who {
        let shown = (0..3).map(|k| (who[k], ends[k].0.clone(), ends[k].1[j])).collect();
        match ask(&mut parties[j], &Request::Cubes { commits: commits.clone(), ends: shown }) {
            Ok(Reply::Vector { values, tags }) => vectors.push((values, tags)),
            _ => return Err(("cubes", j)),
        }
    }
    Ok(Cubes { replies: vec![o1, o2], vectors, commits })
}

/// The four public replies, the final signatures that came and the key tags given.
pub struct Ended {
    pub replies: Vec<Vec<u32>>,
    pub finals: Signatures,
    pub given: Vec<Given>,
    pub commits: Signatures,
}

/// The first half of step 10 among the three parties: each party's vector of t with its MACs.
pub fn to_key(parties: &mut [Party], who: [usize; 3], c: &Cubes) -> Result<Vec<(Vec<u32>, Tags)>, Refused> {
    let mut t = Vec::new();
    for k in 0..3 {
        let (j, b) = (who[k], (k + 1) % 3);
        let r = Request::Key { vector: (who[b], c.vectors[b].0.clone()), tags: tags_for(&c.vectors, who, j) };
        match ask(&mut parties[j], &r) {
            Ok(Reply::Vector { values, tags }) => t.push((values, tags)),
            _ => return Err(("key", j)),
        }
    }
    Ok(t)
}

/// Step 10 among the three parties: t opens, and each party is asked for its final signature.
pub fn to_finals(parties: &mut [Party], who: [usize; 3], c: Cubes) -> Result<Ended, Refused> {
    let t = to_key(parties, who, &c)?;
    let commits = c.commits.clone();
    let mut replies = c.replies;
    replies.push(interpolate(&who[..2], &[&c.vectors[0].0, &c.vectors[1].0], 0));
    replies.push(interpolate(&who[..2], &[&t[0].0, &t[1].0], 0));
    let (mut finals, mut given) = (Vec::new(), Vec::new());
    for k in 0..3 {
        let (j, b) = (who[k], (k + 1) % 3);
        let r = Request::Final { vector: (who[b], t[b].0.clone()), tags: tags_for(&t, who, j) };
        if let Ok(Reply::Final { sig, given: g }) = ask(&mut parties[j], &r) {
            finals.push((j, sig));
            given.extend(g);
        }
    }
    Ok(Ended { replies, finals, given, commits })
}

/// A whole run on a list among three parties.
pub fn run(s: &Setup, parties: &mut [Party], list: &Listed, who: [usize; 3]) -> Result<Ended, Refused> {
    let accepted = accepts(s, parties, list, who)?;
    let cubes = to_cubes(s, parties, list, who, &accepted)?;
    to_finals(parties, who, cubes)
}

/// The request that repairs a party onto a finished run.
pub fn repair(list: &Listed, deals: Vec<(Header, Item)>, e: &Ended) -> Request {
    Request::Repair {
        list: list.clone(),
        deals,
        forwards: Vec::new(),
        replies: e.replies.clone(),
        finals: e.finals.clone(),
        commits: e.commits.clone(),
    }
}

/// The stored keys that a last delivery of these final signatures and key tags gives party j.
pub fn deliver(p: &mut Party, j: usize, finals: &Signatures, given: &[Given]) -> Result<Keys, Abort> {
    let given = given.iter().filter(|g| g.to == j).cloned().collect();
    let d = Delivery { finals: finals.clone(), given, last: true };
    Keys::decode(&p.end(&d.encode())?)
}

/// The request that hands a finished party the part in one item.
pub fn pairing(shown: (Header, Item)) -> Request {
    Request::PairWith { header: Box::new(shown.0), item: Box::new(shown.1) }
}

/// The secret s that the values a give, if their cubes give a key.
pub fn key_of(a: &[u32]) -> Option<Vec<u32>> {
    let square: Vec<u32> = (0..VALUES).map(|i| mul(a[i], a[i])).collect();
    let cubes: Vec<u32> = (0..VALUES).map(|i| mul(square[i], a[i])).collect();
    let f = key::factors(&cubes).ok()?;
    Some(key::key_from(&f, a, &square))
}

/// Whether s signs under the public key of these stored keys, with a stock signer and verifier.
pub fn forges(s: &[u32], k: &Keys) -> bool {
    if s.iter().any(|&x| centre(x).abs() > 4) {
        return false;
    }
    let set = Set::MlDsa65;
    let mut parts = SecretParts {
        rho: [0; 32],
        key: [7; 32],
        tr: mldsa::hash::tr(&k.pk),
        s1: [[0; 256]; MAX_L],
        s2: [[0; 256]; MAX_K],
        t0: [[0; 256]; MAX_K],
    };
    parts.rho = pk_decode(set, &k.pk, &mut [[0; 256]; MAX_K]);
    for c in 0..PIECE_LEN {
        if c < 1280 {
            parts.s1[c / 256][c % 256] = s[c];
        } else {
            parts.s2[(c - 1280) / 256][c % 256] = s[c];
        }
    }
    for i in 0..1536 {
        parts.t0[i / 256][i % 256] = from_signed(k.t0[i]);
    }
    let mut sk = vec![0; set.sk_len()];
    sk_encode(set, &parts, &mut sk);
    let mut sig = vec![0; set.sig_len()];
    mldsa::sign(set, &sk, b"", b"forged", &[1; 32], &mut sig)
        && mldsa::verify(set, &k.pk, b"", b"forged", &sig)
}

/// The body of a forward in the clear, for whoever holds the seed of the key that it names.
pub fn open_forward(pi: &View, seed: &[u8; 64], f: &Forward) -> Vec<u8> {
    let shared = ext::decapsulate(seed, &f.item.ct).unwrap();
    let route = Code::new().fixed(pi).number(f.from as u32).number(f.item.to as u32);
    let mut body = vec![0u8; f.item.masked.len()];
    prf(&shared, b"forward", &route.fixed(&f.item.key_hash).fixed(&f.list).bytes).squeeze(&mut body);
    (0..body.len()).map(|i| body[i] ^ f.item.masked[i]).collect()
}

/// The secret that party 3 finds from its own items and the body of a forward from party 0 to party 2.
pub fn key_with_forward(s: &Setup, list: &Listed, body: &[u8]) -> Option<Vec<u32>> {
    let pi = s.purpose.digest();
    let mut bytes = seeds::Bytes::default();
    for (k, (i, l)) in seeds::shared(list, 0, 2).into_iter().enumerate() {
        bytes.b[i][l].copy_from_slice(&body[32 * k..32 * k + 32]);
    }
    let own = seeds::Own { me: 3, draw: 0, sigma: &s.sigmas[3], purpose: &pi, ids: &s.purpose.identities };
    let held = seeds::gather(&own, list, &s.items(3), &[], &[]).held;
    let kd0 = seeds::first_digest(&pi, &seeds::list_digest(&pi, list));
    let mut all = seeds::set_seeds(&kd0, list, 3, &held.bytes);
    all[3] = seeds::set_seeds(&kd0, list, 0, &bytes)[3];
    let mut a = vec![0u32; VALUES];
    for seed in &all {
        let mut x = vec![0u32; VALUES];
        engine::stream(seed, &key::label(&key::first_view(&kd0, 0), b"trit"), &mut x);
        a = (0..VALUES).map(|i| add(a[i], x[i])).collect();
    }
    key_of(&a)
}
