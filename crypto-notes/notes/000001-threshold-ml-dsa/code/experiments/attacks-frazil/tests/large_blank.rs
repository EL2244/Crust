//! Frazil for large groups: a line of the record that was left blank. Its ML-KEM key passes the checks of FIPS 203 and hides
//! nothing, so the network speaks for this line in the run of pair keys and in key generation. Reports are not played.
use attacks_frazil::{forges, outcome};
use frazil_large::key::Share;
use frazil_large::keygen::{Host, Keygen};
use frazil_large::profile::Profile;
use frazil_large::view;
use harness::seed::Seeds;
use kem::Set::MlKem1024;
use large_engine::base::{Planes, Small, Wide, mask};
use large_engine::hash;
use large_engine::keys::Keys;
use large_engine::points::{self, Element};
use large_engine::setup::{self, Setup};
use mldsa::{Q, ring};

const SEEDS: Seeds = Seeds::Fixed("large blank");
const KEM: usize = 1568;
type Messages = Vec<Vec<u8>>;

/// A run of pair keys in which the network answers for the last line from public values alone. None if a holder refuses.
fn set_up(p: &Profile, kems: &[Vec<u8>]) -> Option<Vec<Keys>> {
    let (n, terms) = (p.terms.n, &p.terms);
    let last = n - 1;
    let start = |j| Setup::new(terms, j, kems, &SEEDS.get("kem", j, 0), &SEEDS.get("set-up", j, 0)).ok();
    let (all, mut sent): (Vec<_>, Messages) =
        (0..last).map(start).collect::<Option<Vec<_>>>()?.into_iter().unzip();
    sent.push(vec![7; 64]);
    let name = hash::digest("large-engine/setup-name", &[&terms.encode(), &kems.concat(), &sent.concat()]);
    let step = |all: Vec<Setup>, replies: &Messages| -> Option<(Vec<Setup>, Messages)> {
        let next = all.into_iter().zip(replies).map(|(x, r)| x.step(r).ok()).collect::<Option<Vec<_>>>()?;
        Some(next.into_iter().unzip())
    };
    let (all, mut sent) = step(all, &setup::relay(terms, 1, &sent).unwrap())?;
    let made: Vec<_> =
        (0..last).map(|l| kem::encapsulate(MlKem1024, &kems[l], &[l as u8; 32]).unwrap()).collect();
    sent.push(made.iter().flat_map(|x| x.0.clone()).collect());
    let replies = setup::relay(terms, 2, &sent).unwrap();
    let ek = &kems[last];
    let dk = [&[0; 1536][..], ek, &mldsa::Xof::sha3_256().with(ek).digest32(), &[0; 32]].concat();
    let (mut pairs, mut macs) = (vec![[0u8; 32]; n], Vec::new());
    for l in 0..last {
        let theirs = kem::decapsulate_expanded(MlKem1024, &dk, &replies[last][KEM * l..][..KEM]).unwrap();
        let parts: [&[u8]; 4] = [&name, &[l as u8, last as u8], &theirs[..], &made[l].1[..]];
        hash::oracle("large-engine/setup-pair", &parts).squeeze(&mut pairs[l]);
        macs.extend(hash::short(&pairs[l], "large-engine/setup-echo", &[&name, &[last as u8, l as u8]]));
    }
    let (all, mut sent) = step(all, &replies)?;
    sent.push(macs);
    let replies = setup::relay(terms, 3, &sent).unwrap();
    let mut keys =
        all.into_iter().zip(&replies).map(|(x, r)| x.finish(r).ok()).collect::<Option<Vec<_>>>()?;
    let holders = setup::holders(kems).unwrap();
    let body = [&terms.encode()[..], &[last as u8], &name, &holders, pairs.as_flattened()].concat();
    let end = hash::digest("large-engine/keys", &[&body]);
    keys.push(Keys::decode(&[&body[..], &end].concat()).unwrap());
    Some(keys)
}

/// Key generations until one passes.
fn generate(p: &Profile, kems: &[Vec<u8>], keys: &[Keys]) -> Vec<Share> {
    let one = |run: u64| {
        let mut host = Host::new(p, &keys[0].name()).unwrap();
        let start = |k: &Keys| Keygen::new(p, kems, k, &SEEDS.get("keygen", k.me(), run)).unwrap();
        let (mut all, mut sent): (Vec<_>, Messages) = keys.iter().map(start).unzip();
        for round in 0.. {
            let (replies, number) = (host.round(&sent).ok()?, run << 16 | round);
            if all[0].waits_for_end() {
                let end = |(x, k): (Keygen, &Keys)| {
                    x.finish(k, &[], &replies[k.me()], &SEEDS.get("own", k.me(), number))
                };
                return all.into_iter().zip(keys).map(end).collect::<Result<Vec<_>, _>>().ok();
            }
            let step = |(x, k): (&mut Keygen, &Keys)| {
                x.step(k, &replies[k.me()], &SEEDS.get("keys", k.me(), number))
            };
            sent = all.iter_mut().zip(keys).map(step).collect::<Result<_, _>>().ok()?;
        }
        None
    };
    (0..8).find_map(one).unwrap()
}

fn point(x: &Planes<Small>, i: usize) -> Element {
    core::array::from_fn(|c| x.plane(c)[i] as u64)
}

/// s_1 from the points of these holders modulo 2^17, on wires with equal slots.
fn read(p: &Profile, holders: &[usize], shares: &[Share]) -> Vec<u32> {
    let (last, low) = (holders.len() - 1, |x: Element| x.map(|y| y & mask(17)));
    let slots = (0..p.terms.slots).map(|s| p.terms.slot::<Wide>(s));
    let nodes: Vec<_> = slots.chain(view::nodes::<Wide>(p, &holders[..last])).collect();
    let mut by = points::lagrange::<Wide>(&nodes, &[p.terms.point::<Wide>(holders[last])]);
    let rest = by.split_off(p.terms.slots);
    let lambda = view::combine(&by, &vec![points::constant(1); by.len()]);
    let value = |i: usize| {
        let at = |j: &usize| point(&shares[*j].points().ring, i);
        let known = view::combine(&rest, &holders[..last].iter().map(at).collect::<Vec<_>>());
        let gap = low(points::sub::<Wide>(&at(&holders[last]), &known));
        let s = (-4..5).find(|&s: &i64| low(lambda.map(|y| y.wrapping_mul(s as u64))) == gap).unwrap_or(0);
        ring::from_signed(s as i32) % Q
    };
    (0..1280).map(value).collect()
}

#[test]
fn a_blank_line() {
    let play = |(t, n, f): (usize, usize, usize), blank: bool| {
        let p = Profile::row(t, n, f).unwrap();
        let mut kems: Vec<_> = (0..n).map(|j| setup::kem_key(&SEEDS.get("kem", j, 0))).collect();
        if blank {
            kems[n - 1] = vec![0; KEM];
        }
        let head =
            format!("{t} of {n}, {} at the last line", if blank { "zeros" } else { "the key of its holder" });
        let Some(keys) = set_up(&p, &kems) else { return format!("{head}: no holder stores the run") };
        let shares = generate(&p, &kems, &keys);
        let (group, mut t) = (shares[0].group().encode(), [[0; 256]; 6]);
        t.as_flattened_mut().copy_from_slice(&seed_engine::wire::take_residues(&group[165..], 1536).unwrap());
        let held: Vec<_> = (0..f).chain([n - 1]).collect();
        let gain = forges(shares[0].group().pk(), &t, &read(&p, &held, &shares));
        format!("{head}: all holders store a key; f cheaters and the network forge: {gain}")
    };
    let run = move || [play((5, 7, 2), false), play((5, 7, 2), true), play((9, 13, 4), true)];
    let lines = std::thread::Builder::new().stack_size(256 << 20).spawn(run).unwrap().join().unwrap();
    outcome("large-blank", &lines);
}
