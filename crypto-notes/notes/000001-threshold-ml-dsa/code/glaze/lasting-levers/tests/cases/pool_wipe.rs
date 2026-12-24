//! The tests on freed blocks of a pool. The root of a test gives the keys.
use crate::alike::alike;
use crate::common::host::Ask;
use crate::common::play::{self, Play, why};
use crate::keep::{freed, frees, left, raw, watched};
use crate::wiped::{dense, drawn, each, hedged, held, kept, keys, masks, nonces, started, twins};
use glaze_lasting_levers::claims::Lanes;
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::coordinator::{Block, commit_request};
use glaze_lasting_levers::inner::{self, Label, Use};
use glaze_lasting_levers::layout::Layout;
use glaze_lasting_levers::matrix::Matrix;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::pairs::Pairs;
use glaze_lasting_levers::params::Chain;
use glaze_lasting_levers::program::{self, Program};
use glaze_lasting_levers::ring::{self, Vectors};
use glaze_lasting_levers::store::Loaded;
use glaze_lasting_levers::zq::Zq;
use moulin_core::field::Fp;
use moulin_mpc::wire::read_into;

/// Bytes of the sums of the early test: by column, with the claims, and packed.
const SUMS: [usize; 3] = [40 * 24, 43 * 24, 710 + 32];

/// The chains of nz, y, g and pm.
pub fn chains() -> [Chain; 4] {
    let c = Class::A.constants();
    [c.noise, c.projection, c.lane, c.product]
}

pub fn vectors(loaded: &Loaded, sid: &[u8; 64], samples: usize) -> Vectors {
    Vectors::new(loaded.name(), Class::A, sid, samples, loaded.form().rank())
}

/// The first product, which is the square of sample 0.
pub fn squares(vectors: &Vectors, t: &[Zq]) -> Vec<Zq> {
    vectors.bilinear(t, &[[0, 0]]).to_vec()
}

pub fn pad(pairs: &Pairs, digest: &[u8; 64], x: &mut [Zq]) {
    pairs.add_zero_q("glaze-levers/product", &[&[0, 0], digest], x);
}

/// What a call frees does not depend on its secret input.
#[test]
fn the_ring_frees_public_values_alone() {
    let values = |seed: u64, n| Vec::from_iter((0..n).map(|i| Zq::from_u64(seed * 977 + i).inverse()));
    let vectors = Vectors::new(&[1; 64], Class::A, &[2; 64], 2, 2);
    let matrix = Matrix::read(Class::A, &[3; 64], 256);
    let long =
        inner::Vectors::new(&Label { setup: [1; 64], prover: 0, run: [2; 64], using: Use::Upload }, 1, 0, 9);
    let run = |seed: u64| {
        let (mut x, mut y, z) = (values(seed, 512), values(seed, 512), values(seed, 768));
        let own = Vec::from_iter((0..256).map(|i| i * seed as i32));
        let small = Vec::from_iter((0..256).map(|i| (seed as i64 * 977 + i) << 31 | (seed as i64 * i)));
        [
            freed(|| ring::forward(&mut x)),
            freed(|| ring::backward(&mut y)),
            freed(|| vectors.inner(&z[..512])),
            freed(|| vectors.bilinear(&z, &[[0, 0], [1, 1], [0, 1]])),
            freed(|| ring::from_slots(&ring::slots(&small))),
            freed(|| inner::inner(&long, &[long.all()], &own)),
            freed(|| matrix.times(&small)),
        ]
    };
    assert!(run(1) == run(2));
    // Control: a plain copy differs.
    assert!(freed(|| values(1, 9)) != freed(|| values(2, 9)));
}

/// The same for the program of a block and the shares of the differences.
#[test]
fn the_program_frees_public_values_alone() {
    let l = Layout::new(2, 2, 2, 13, 128, true, Class::A).expect("a layout");
    let values = |seed: u64, n: usize| Vec::from_iter((1..=n as u64).map(|i| Fp::reduce(seed * i * i + 5)));
    let opened = Vec::from_iter(values(3, 2 * l.sources()).iter().map(|&x| x * x));
    let run = |seed| {
        let (slots, products) = (values(seed, 1 << 13), values(seed + 9, 1 << 14));
        freed(|| {
            let mut program =
                Program::start(&l, 9, 1, &slots, &products, true, opened.clone()).expect("bits");
            while let Some(shares) = program.next() {
                program.take(&values(4, shares.len()));
            }
            Lanes::new(&l, 9, &program.record(), 3, 1, &[6; 64]).shares(&slots)
        })
    };
    let both = [run(1), run(2)];
    assert!(alike(&both[0], &both[1]));
}

fn lasting(loaded: &mut Loaded) -> Vec<Vec<u8>> {
    let mut out = vec![raw(loaded.store().own(), 32), raw(loaded.store().share(), 24)];
    let mut hat = loaded.store().share().to_vec();
    ring::forward(&mut hat);
    out.extend([raw(&hat, 24), raw(&hat[512..], 24)]);
    for j in 1..5 {
        let (p, v) = loaded.store().parts(j);
        out.extend([raw(&p.long, 32), raw(&p.joined, 24), raw(&v.long, 32), raw(&v.joined, 24)]);
        out.extend([raw(&p.long[4864..], 32), raw(&v.long[4864..], 32), raw(&v.digits, 32)]);
    }
    out
}

#[test]
fn a_load_and_a_drop_leave_no_secret() {
    let (group, mut hosts) = play::hosts(5, 1, true);
    let member = watched(|| Member::of(&group, hosts[0].signer.key()).expect("a member"));
    let mut secrets = [lasting(&mut hosts[0].loaded), keys(hosts[0].signer.key(), &member)].concat();
    let file = |name| hosts[0].disk.read(name).expect("a read").expect("a file");
    let (store, mut marks) = (file("store"), file("marks"));
    secrets.extend([store[300..332].to_vec(), store[store.len() - 99..][..32].to_vec()]);
    watched(|| drop(Loaded::settled(&member, &store, &marks).expect("a store")));
    marks[9] ^= 1;
    assert!(watched(|| Loaded::settled(&member, &store, &marks).is_err()));
    watched(|| drop(member));
    assert_eq!(left(&secrets), 0);
}

fn ask(p: &mut Play, ask: Ask, requests: &[Vec<u8>]) -> Vec<Vec<u8>> {
    each(p, |i, h| h.block(ask, &requests[i % requests.len()], &[7; 32]).map_err(why))
}

fn wiped(p: &mut Play, b: usize) -> bool {
    let (seed, e, mu) = p.hosts[0].signer.block_view(b);
    seed == [0; 32] && e.iter().chain(&mu).all(|x| x.to_u64() == 0)
}

#[test]
fn the_early_secrets_go_once_they_are_used() {
    let mut p = Play::new(5, 1, 1, 1);
    let later = p.hosts[0].signer.early_secrets().1;
    p.upto(1);
    let [own, other] = [0, 1].map(|i| p.hosts[i].signer.early_secrets());
    assert!(later != own.1 && own.1 == [[0; 64]; 2] && own.0 != [0; 32]);
    watched(|| p.hosts[0].signer.end());
    assert_eq!(left(&[own.0.to_vec()]), 0);
    let replies = p.close();
    assert_eq!(p.hosts[1].round(&replies[1]).expect("an opening")[64..96], other.0);
    assert_eq!(p.hosts[1].signer.early_secrets().0, [0; 32]);
}

#[test]
fn a_pool_that_ends_in_its_chain_leaves_no_product() {
    let mut p = Play::new(5, 1, 3, 1);
    p.upto(6);
    let products = [0, 1].map(|i| p.hosts[i].signer.seen().0[1].clone());
    let secrets = products.each_ref().map(|x| [raw(x, 24), raw(&x[x.len() - 256..], 24)]).concat();
    watched(|| p.hosts[0].signer.end());
    // A refused reply ends the pool too.
    assert!(watched(|| p.hosts[1].round(&[0])).is_err() && !p.pooled()[1]);
    assert_eq!(left(&secrets), 0);
}

#[test]
fn a_pool_and_its_calls_leave_no_secret() {
    let mut p = Play::new(5, 2, 4, 2);
    let key = p.hosts[0].signer.key();
    let member = Member::of(&p.group, key).expect("a member");
    let (mut secrets, pairs) = (keys(key, &member), Pairs::new(&member, p.request.set()));
    secrets.extend([raw(&key.share[0], 32), raw(&key.kappa(), 32), raw(&key.tested.kappa, 32)]);
    secrets.extend(lasting(&mut p.hosts[0].loaded));
    let (start, mut digests) = (started(&mut p), Vec::new());
    secrets.extend(start.map(|x| x[..32].to_vec()));
    let (l, mut opened, mut products) = (p.layout(), Vec::new(), Vec::new());
    while !p.hub.over() {
        p.messages.iter().enumerate().for_each(|(i, m)| p.hub.take(i, m).expect("a message"));
        p.hub.close().expect("a closed round");
        let replies = p.hub.replies(p.hub.takes_word()).expect("replies");
        if p.round == 5 {
            read_into(&replies[0][..11 * l.sources()], &mut opened);
        }
        if p.round == 3 {
            let lists = (0..4).flat_map(|k| p.hosts[0].signer.macs(k));
            secrets.extend(
                lists.flat_map(|x| [0, 46, 47, 52, 53, 54, 55, 60, 65, 74].map(|v| raw(&x[v..], 24))),
            );
        }
        let (early, mut messages) = (p.round == 3 || p.round == 4, Vec::new());
        let step = || messages = each(&mut p, |i, h| h.round(&replies[i]).map_err(why));
        // The early test frees no list of sums.
        assert!(!(frees(step, |x| dense(x, &SUMS)) && early));
        (p.messages, p.round) = (messages, p.round + 1);
        secrets.extend(kept(&mut p, &pairs));
        // The last reply erases the shares of products.
        if !p.hub.over() {
            [_, products] = p.hosts[0].signer.seen().0;
            secrets.extend(products.get(..3).map(|first| raw(first, 24)));
        }
        digests.push(p.hosts[0].signer.seen().1);
    }
    secrets.extend(drawn(&mut p, &start[3]));
    secrets.sort();
    secrets.dedup();
    let [slots, _] = p.hosts[0].signer.seen().0;
    secrets.extend([raw(&slots, 24), raw(&slots[200..], 24), raw(&products[30..], 24)]);
    secrets.push(raw(&products[products.len() - 256..], 24));
    // Cells, first openings, squares of a later block and spare sums, with no pad.
    let first =
        Program::start(&l, p.group.follows.far, 0, &slots, &products, true, opened).expect("a program");
    secrets.push(raw(&[0, 1, 2].map(|i| slots[l.source(7, i)]), 24));
    secrets.extend([raw(&first.next().expect("a round"), 24), raw(&program::squares(&l, 3, &products), 24)]);
    secrets.push(raw(&program::spare_sums(&l, &slots, &products), 24));
    (0..4).for_each(|b| secrets.extend(held(&mut p, b)));
    assert_eq!(left(&secrets), 0);
    let parts = p.parts();
    let [own, early, radii] = nonces(&mut p, &parts.1, 0);
    secrets.extend(own);
    let cells = ask(&mut p, Ask::Commit, &[commit_request(&parts.1, 0)]);
    let mut block = Block::new(&parts.0, &parts.1, 0, &cells).expect("cells");
    assert_eq!(left(&[&secrets[..], &early].concat()), 0);
    p.approve(b"m");
    let reveal = block.reveal_request();
    assert!(block.take_seeds(b"m", &ask(&mut p, Ask::Reveal, std::slice::from_ref(&reveal))));
    let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
    secrets.push(hedged(&p, 3, &request));
    assert!(block.take_scores(&ask(&mut p, Ask::Score, &[request])) && !wiped(&mut p, 0));
    let (prove, mut proved) = (block.prove_request(0, 0), Vec::new());
    secrets.push(hedged(&p, 4, &prove));
    let step = || proved = ask(&mut p, Ask::Prove, std::slice::from_ref(&prove));
    assert!(!frees(step, |x| twins(x, &radii)) && wiped(&mut p, 0) && left(&secrets) == 0);
    let request = block.weigh_request(&p.hub, &proved).expect("a request");
    // The block reads one of the digests of the session.
    secrets.extend(digests.iter().map(|last| masks(&mut p, last, [&reveal, &prove, &request])));
    let requests = block.answer_requests(&ask(&mut p, Ask::Weigh, &[request])).expect("requests");
    ask(&mut p, Ask::Answer, &requests);
    assert_eq!(left(&secrets), 0);
    // A refused call, a retired block, and a committed one at the end of the pool.
    let block = p.scored(&parts, 1);
    let mut request = block.prove_request(0, 1);
    request[20] ^= 1;
    assert!(watched(|| p.one(0, Ask::Prove, &request)).is_err() && wiped(&mut p, 1));
    assert!(watched(|| p.hosts[0].signer.retire(2)).is_ok() && wiped(&mut p, 2) && !wiped(&mut p, 3));
    secrets.extend(nonces(&mut p, &parts.1, 3)[..2].concat());
    assert!(watched(|| p.one(0, Ask::Commit, &commit_request(&parts.1, 3))).is_ok());
    watched(|| p.hosts[0].signer.end());
    assert_eq!(left(&secrets), 0);
    // Control: the watch finds a copy.
    watched(|| drop(std::hint::black_box(slots)));
    assert_eq!(left(&secrets), 1);
}
