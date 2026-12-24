//! Party 0 of the MPC: single commands of each backend, and whole protocols.

use crate::ops::{Bytes, Ops, Out, Work, mark};
use crate::replay::{Opening, play, record, replay};
use crate::signing::{PRIME_EM_128F, secret_key, split, with_share};
use faest::{FAEST_128F, Scheme, SecretKey, Variant};
use tf_cli::Backend;
use tf_core::BitMatrix;
use tf_mpc::{Abb, Field, Input, Product, Security, Shared};
use tf_net::{Net, Result};
use tf_threshold::reshare::{self, Terms};
use tf_threshold::{KeyShare, MemoryStore, NodeCode, Request, RoundPrice, keygen, potluck, v3};

/// The name of the set, the backend and the number of parties.
const BACKENDS: [(&str, &str, usize); 3] =
    [("rep3", "rep3", 3), ("seeded", "shamir:seeded", 5), ("dealt", "shamir:dealt", 5)];
const LANES: usize = 1024;

fn start(backend: &str, net: Net) -> Result<Opening> {
    backend.parse::<Backend>().unwrap().start(net, Security::Malicious128).map(Opening)
}

/// A share of 16 rows, plane by plane.
fn share(abb: &dyn Abb, bytes: &mut Bytes) -> Shared {
    let plane = |_| BitMatrix::from_bytes(16, LANES, bytes.slice(2 * LANES));
    Shared::from_planes(abb.one().iter().map(plane).collect())
}

/// One command on the share `x`.
fn gate(name: &str, abb: &mut dyn Abb, x: &Shared) -> Result<Shared> {
    let rows = |range: std::ops::Range<usize>| x.select_rows(range);
    let product = |field: Field, scalar, vector| Product { field, scalar, vector };
    Ok(match name {
        "random" => abb.random(16, LANES)?,
        "input" => {
            let value = |owner| (owner == abb.net().me()).then_some(&x.planes()[0]);
            let inputs = [0, 1].map(value).into_iter().enumerate();
            let inputs = Vec::from_iter(inputs.map(|(owner, value)| Input { owner, shape: (16, LANES), value }));
            abb.input(&inputs)?.remove(0)
        }
        "products" => {
            let [a, b, c, d, e] = [0..1, 0..2, 0..4, 4..8, 8..16].map(rows);
            let products = [product(Field::Gf2, &a, &d), product(Field::Gf4, &b, &d), product(Field::Gf16, &c, &e)];
            abb.mul(&products)?.remove(2)
        }
        "masked" => {
            let opened = abb.mul_masked(product(Field::Gf16, &rows(0..4), &rows(4..8)), &rows(8..12))?;
            Shared::from_planes(vec![opened])
        }
        "inverse" => abb.gf256_inverse(&rows(0..8))?,
        "chi" => abb.chi(&rows(0..5))?,
        // Large enough to go through a king, once for each.
        "wide" => {
            let wide = Shared::concat(&[x; 16]);
            let products = [Product { field: Field::Gf2, scalar: &wide.select_rows(0..1), vector: &wide }];
            (0..4).try_for_each(|_| abb.mul(&products).map(drop))?;
            abb.mul(&products)?.remove(0)
        }
        _ => abb.gf128_mul(&rows(0..2).reshape(16, 128), &rows(2..4).reshape(16, 128))?,
    })
}

const GATES: [&str; 7] = ["random", "input", "products", "masked", "inverse", "chi", "gf128"];

pub fn gates(ops: &mut Ops) {
    for (set, backend, parties) in BACKENDS {
        // Nothing is verified before an opening, so share, draws and messages can take any values.
        for name in GATES.into_iter().chain((parties > 3).then_some("wide")) {
            let run = move |mut x: Bytes, out: &mut Out| {
                let (mut own, draws) = (Bytes(x.slice(6 * LANES)), x.slice(1024));
                let tapes = Vec::from_iter([draws].into_iter().chain(x.0.chunks(1024)).take(parties));
                play(&tapes, |net| {
                    let abb = &mut start(backend, net).unwrap();
                    let x = share(abb, &mut own);
                    mark();
                    out.put(gate(name, abb, &x).unwrap().planes()[0].words())
                })
            };
            ops.plain([set, name, "Share:6144,Draws:1024,Messages:4096"], run);
        }
        // The check of all gates, in an honest run. Its coins are the same for all inputs, and the shares are not.
        let check = move |net, mut x: Bytes| -> Result<BitMatrix> {
            let abb = &mut start(backend, net)?;
            let x = share(abb, &mut x);
            let results = GATES.map(|name| gate(name, abb, &x));
            mark();
            Ok(abb.open(&[&(results.into_iter().next().unwrap()? ^ &x)])?.remove(0))
        };
        let honest = move |mut x: Bytes| {
            let random = |net| start(backend, net).unwrap().random(16, LANES).unwrap();
            let bytes = |x: &Shared| x.planes().iter().flat_map(BitMatrix::to_bytes).collect::<Vec<_>>();
            let shares = Vec::from_iter(record(Work::default(), parties, x.array(), random).1.iter().map(bytes));
            let work = Work::default().section(&shares[0]);
            record(work, parties, x.array(), |net| {
                let own = Bytes(&shares[net.me()]);
                check(net, own).unwrap()
            })
            .0
        };
        ops.prepared([set, "check", "Sharing:32,coins=32"], honest, move |mut x, out| {
            let own = Bytes(x.section());
            replay(&mut x, parties, |net| check(net, own)).map(|opened| out.put(opened.words())).is_ok()
        });
    }
}

/// One protocol, and a public part of its result.
fn protocol(name: &str, backend: &str, mut net: Net, key: &KeyShare, secret: &SecretKey) -> Result<Vec<u8>> {
    let (everyone, scheme) = (key.parties(), key.public_key().scheme);
    if name == "reshare" || name == "hand_over" {
        let terms = Terms { public_key: *key.public_key(), access: key.threshold().into(), holders: everyone.len() };
        let part = reshare::hand_over(&mut net, &terms, Some(key))?.expect("every party is a new holder");
        if name == "reshare" {
            part.finish(&mut start(backend, net)?)?;
        }
        return Ok(Vec::new());
    }
    let abb = &mut start(backend, net)?;
    Ok(match name {
        "start" => Vec::new(),
        "keygen" => keygen::generate(abb, scheme, key.threshold())?.public_key().y.to_vec(),
        "import" => {
            let own = (key.me() == 0).then_some(secret);
            keygen::import(abb, key.threshold(), secret.public_key(), 0, own)?.public_key().y.to_vec()
        }
        "presign" => {
            let node_code = if everyone.len() == 3 { NodeCode::Table } else { NodeCode::Sketch };
            // At this price the inner tree uses the circuit with fewer rounds and the leaves do not, so both run.
            let request = Request { node_code, round_price: RoundPrice::LOW, ..Request::new(everyone, everyone, 1) };
            potluck::presign(abb, key, &MemoryStore::new(key), &request)?[0].sid().to_vec()
        }
        _ => v3::sign(abb, key, everyone, RoundPrice::HIGH, b"message")?,
    })
}

pub fn parties(ops: &mut Ops) {
    for (set, backend, parties) in BACKENDS {
        for name in ["start", "keygen", "import", "hand_over", "reshare", "presign", "sign_v3"] {
            if name == "sign_v3" && set != "rep3" {
                continue;
            }
            let v3 = Scheme { params: FAEST_128F, variant: Variant::V3 };
            let scheme = if name == "sign_v3" { v3 } else { PRIME_EM_128F };
            let honest = move |mut x: Bytes| {
                let keys = split(scheme, parties.div_ceil(2), parties, x.array());
                let (k, work) = (x.array(), with_share(Work::default(), &keys[0].to_bytes(), parties));
                let (secret, work) = (secret_key(scheme, k, [5; 16]), work.secret(&k));
                record(work, parties, x.array(), |net| {
                    let me = net.me();
                    protocol(name, backend, net, &keys[me], &secret).unwrap()
                })
                .0
            };
            ops.varying([set, name, "Sharing:32,Key:16,Draws:32"], honest, move |mut x, out| {
                let Ok(key) = KeyShare::from_bytes(x.section()) else { return false };
                out.put(&x.0[..16]);
                let secret = secret_key(scheme, x.array(), [5; 16]);
                mark();
                let result = replay(&mut x, parties, |net| protocol(name, backend, net, &key, &secret));
                result.map(|bytes| out.put(&bytes)).is_ok()
            });
        }
    }
}
