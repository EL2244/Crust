//! The tests on freed blocks of a pool. The root of a test gives the keys.
use crate::alike::alike;
use crate::common::host::{Ask, Host};
use crate::common::play::{self, Play, Sent, sent, why};
use crate::keep::{freed, frees, left, raw, watched};
use glaze::draw::Draw;
use glaze::latent::{self, Toss};
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::Key;
use glaze_joined::{rotation, toss, wire};
use glaze_lasting::check::{self, Claim};
use glaze_lasting::claims::Lanes;
use glaze_lasting::code::{self, Table};
use glaze_lasting::coordinator::{Block, Pool, Public, commit_request};
use glaze_lasting::draws::{Draws, near};
use glaze_lasting::error::Abort;
use glaze_lasting::layout::Layout;
use glaze_lasting::matrix::Matrix;
use glaze_lasting::member::Member;
use glaze_lasting::pairs::{Pairs, draw_p};
use glaze_lasting::params::{LANE, NOISE, PRODUCT, PROJECTION};
use glaze_lasting::program::Program;
use glaze_lasting::ring::{self, Vectors};
use glaze_lasting::store::{self, Loaded};
use glaze_lasting::zq::Zq;
use glaze_lasting::{columns, deal, strings, zq};
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;

/// Bytes of 31 residues in memory.
const COLUMNS: usize = 31 * 24;

/// What a call frees does not depend on its secret input.
#[test]
fn ring_code_columns_and_pads_free_public_values_alone() {
    let values = |seed: u64, n| Vec::from_iter((0..n).map(|i| Zq::from_u64(seed * 977 + i).inverse()));
    let vectors = Vectors::new(&[1; 64], &[2; 64], 2, 2);
    let (weights, matrix) = ([code::encode_grouped(&values(9, 96))], Matrix::of(vec![3; 48 * 64]));
    let run = |seed: u64| {
        let (mut x, mut y, z) = (values(seed, 512), values(seed, 512), values(seed, 768));
        let members = deal::members(3, 7, &[seed as u8; 32]);
        let (pairs, mut pad) = (Pairs::new(&members[2], &[0, 1, 2, 3, 4, 5, 6]), vec![Zq::ZERO; 40]);
        let table = Table { rows: 8, data: Secret::new(values(seed, 31 * 8)) };
        let small = Vec::from_iter((0..256).map(|i| (seed as i64 * 977 + i) << 31 | (seed as i64 * i)));
        let stores = deal::stores(crate::common::SMALL, &members, &[seed as u8; 32]).0;
        let (_, provers, verifiers) = glaze_lasting::setup::view(&stores[2]);
        let label = columns::session_label(&[1; 64], &[2; 64], 2, 0);
        [
            freed(|| ring::forward(&mut x)),
            freed(|| ring::backward(&mut y)),
            freed(|| vectors.inner(&z[..512])),
            freed(|| vectors.quadratic(&z)),
            freed(|| pairs.add_zero_q("glaze-lasting/sample", &[&[3; 64]], &mut pad)),
            freed(|| zeroize::Zeroizing::new(code::dots(&weights, &table))),
            freed(|| code::encode(&z[..96])),
            freed(|| columns::hash(&[4; 64], 0, 1, &[table.row(3)])),
            freed(|| matrix.times(&small[..64])),
            freed(|| ring::from_slots(&ring::slots(&small))),
            freed(|| (provers[0].draw(&label, 9), verifiers[0].draw(&label, 9))),
        ]
    };
    assert!(run(1) == run(2));
    // Control: a plain copy differs.
    assert!(freed(|| values(1, 9)) != freed(|| values(2, 9)));
}

/// The same for the program of the coins and the shares of the differences.
#[test]
fn the_program_frees_public_values_alone() {
    let l = Layout::new(2, 2, 2, 13, 128, true).expect("a layout");
    let values = |seed: u64, n: usize| Vec::from_iter((1..=n as u64).map(|i| Fp::reduce(seed * i * i + 5)));
    let opened = Vec::from_iter(values(3, l.coins() * l.sources()).iter().map(|&x| x * x));
    let run = |seed| {
        let (slots, squares) = (values(seed, 1024), values(seed + 9, 1024));
        freed(|| {
            let mut program = Program::start(&l, 9, &slots, &squares, true, opened.clone()).expect("bits");
            while let Some(shares) = program.next() {
                program.take(&values(4, shares.len()));
            }
            Lanes::new(&l, 9, &program.record(), 1, 1, &[6; 64]).shares(&slots)
        })
    };
    let both = [run(1), run(2)];
    assert!(alike(&both[0], &both[1]));
}

/// The secrets of both tosses, at a signer that ends before they open, and that of a call which stops after Fix.
#[test]
fn secrets_that_never_open_are_wiped() {
    let mut p = Play::new(Kind::TOSSED, 5, 1, 1, 1);
    let start = started(&mut p);
    p.upto(1);
    let mut d = Draw::new("glaze-lasting/list", &[&start[2], &p.hub.public().sid, &[0, 0]]);
    let secrets = [d.key().to_vec(), d.key().to_vec()];
    watched(|| p.hosts[0].signer.end());
    assert_eq!(left(&secrets), 0);
    p.again();
    p.ready();
    let (parts, seed) = (p.parts(), p.hosts[0].signer.block_view(0).0);
    let secret = glaze_joined::tossed::call_secret(&toss::context(&parts.1.sid, 0, 0), &seed);
    let request = p.scored(&parts, 0).prove_request(0, 0);
    ask(&mut p, Ask::Prove, &[request]);
    watched(|| p.hosts[0].signer.end());
    assert_eq!(left(&[secret.to_vec()]), 0);
}

fn lasting(loaded: &mut Loaded) -> Vec<Vec<u8>> {
    let mut out = vec![raw(&loaded.rows().data, 24), raw(loaded.store().share(), 24)];
    let mut hat = loaded.store().share().to_vec();
    ring::forward(&mut hat);
    out.extend([raw(&hat, 24), raw(&hat[512..], 24)]);
    for j in 1..5 {
        let (p, v) = loaded.store().parts(j);
        out.extend([raw(&p.roots, 32), raw(&p.tags.data, 24), raw(&v.held.paths, 32), raw(&v.keys.data, 24)]);
        out.push(raw(&v.held.digits, 62));
    }
    out
}

/// The keys of a member, those that are formed from its pair keys, and its digest.
fn keys(key: &Key, member: &Member) -> Vec<Vec<u8>> {
    let mut out = Vec::from_iter(key.pairs.iter().map(|x| x.to_vec()));
    for (pair, label) in key.pairs.iter().flat_map(|x| [(x, "lasting/pair"), (x, "joined/engine-pair")]) {
        out.push(Draw::new(&format!("glaze-{label}"), &[pair]).key().to_vec());
    }
    let parts: [&[u8]; 3] = [member.key(), &[0, member.threshold() as u8], &key.pairs.concat()];
    out.push(Draw::new("glaze-lasting/member", &parts).key().to_vec());
    out
}

#[test]
fn a_load_and_a_drop_leave_no_secret() {
    let (group, mut hosts) = play::hosts(Kind::PLAIN, 5, 1, true);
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

/// Whether a block has this size and is no list of pointers, most of whose bytes are zero.
fn dense(block: &[u8], size: usize) -> bool {
    block.len() == size && 2 * block.iter().filter(|&&b| b != 0).count() > size
}

/// One call at all parties, with the watch on party 0.
fn each(p: &mut Play, f: impl Fn(usize, &mut Host) -> Sent + Sync) -> Vec<Vec<u8>> {
    let first = watched(|| f(0, &mut p.hosts[0]));
    let rest = p.hosts.iter_mut().enumerate().skip(1).map(|(i, h)| f(i, h));
    sent([first].into_iter().chain(rest).collect())
}

fn ask(p: &mut Play, ask: Ask, requests: &[Vec<u8>]) -> Vec<Vec<u8>> {
    each(p, |i, h| h.block(ask, &requests[i % requests.len()], &[7; 32]).map_err(why))
}

/// What a block holds until its call, in the forms of memory.
fn held(p: &mut Play, b: usize) -> Vec<Vec<u8>> {
    let (seed, e, mu, cap) = p.hosts[0].signer.block_view(b);
    let plain = [e[0], e[1]].map(|x| x.to_u64());
    // Node 4 of the cap, which the proofs of these runs do not send, also lies in working copies.
    let mut out = vec![seed.to_vec(), raw(&e, 16), raw(&plain, 16), raw(&mu, 32), cap[192..224].to_vec()];
    for a in 2 * b..2 * b + 2 {
        let fixed = strings::fixed(&toss::context(&p.hub.public().sid, 0, b as u32), &seed, a);
        out.extend([
            raw(&fixed.direction, 32),
            raw(&fixed.a, 32),
            raw(&strings::pre(&fixed, e[0], &mu).a, 32),
        ]);
    }
    out
}

/// A new pool with the watch on its start, and the four strings of this start.
fn started(p: &mut Play) -> [[u8; 64]; 4] {
    let ((hub, task), request) = (Pool::new(&p.request), p.request.clone());
    let count = p.hosts[0].disk.counts().expect("counts")[1].to_le_bytes();
    let seed = p.hosts[0].signer.key().hedge(16, &[&task[..], &count].concat(), &[9; 64]);
    let (mut d, mut parts) = (Draw::new("glaze-lasting/pool-coins", &[&seed]), [[0; 64]; 4]);
    parts.iter_mut().for_each(|x| d.fill(x));
    p.hosts[0].signer.end();
    (p.messages, p.hub, p.round) = (each(p, |_, h| h.start(&request, &task, &[9; 64]).map_err(why)), hub, 0);
    parts
}

/// The draws of a session, in the forms of memory.
fn drawn(later: &[u8; 64], sid: &[u8; 64]) -> Vec<Vec<u8>> {
    let (draws, mut key) = (Draws::new(later, sid), vec![0; 64]);
    Draw::new("glaze-lasting/draw-key", &[later, sid]).fill(&mut key);
    let chains = [("nz", NOISE), ("y", PROJECTION), ("g", LANE), ("pm", PRODUCT)];
    let mut out = Vec::from_iter(chains.map(|(name, chain)| raw(&draws.chain(name, 0, chain, 1), 24)));
    let (y, g) = (draws.chain("y", 0, PROJECTION, 1)[0], draws.chain("g", 1, LANE, 1)[0]);
    out.extend([key, raw(&[Zq::from_big(y)], 24), raw(&[Zq::from_big(near(g, Fp::ZERO))], 24)]);
    out.push(raw(&draws.uniform_p("hm", 0, 3), 24));
    out
}

/// What the session keeps now, and what its steps form from <a, lambda x> and the phase.
fn inner(p: &mut Play, pairs: &Pairs) -> Vec<Vec<u8>> {
    let (sid, host) = (p.hub.public().sid, &mut p.hosts[0]);
    let digest = host.signer.seen().1;
    let (lists, phase) = host.signer.session().inner();
    let ends = lists.iter().filter(|x| !x.is_empty()).flat_map(|x| [&x[..1], &x[x.len() - 1..]]);
    let mut out = Vec::from_iter(ends.filter(|x| x[0] != Zq::ZERO).map(|x| raw(x, 24)));
    if phase.is_empty() || lists[1].is_empty() {
        return out;
    }
    let (keyed, n, mut padded) = (lists[0], phase.len(), lists[0].to_vec());
    pairs.add_zero_q("glaze-lasting/sample", &[&sid], &mut padded);
    let mut wide = Vec::from_iter(phase.iter().map(|&x| Zq::from_i64(x)));
    let mut ct = Vec::from_iter((0..n).map(|i| lists[1][i] + keyed[i] + wide[i]));
    out.extend([
        raw(&padded, 24),
        raw(phase, 24),
        raw(&wide, 24),
        raw(&[lists[3][lists[3].len() / 5 + 1] + lists[2][0]], 24),
    ]);
    let (mut keyed, mut hat) = (keyed.to_vec(), host.loaded.store().share().to_vec());
    [&mut keyed, &mut wide, &mut ct, &mut hat].into_iter().for_each(|x| ring::forward(x));
    let (form, weight) = (host.loaded.form(), zq::lagrange(&pairs.set, 0, 0));
    let mut x = Vectors::new(host.loaded.name(), &sid, n / 256, form.rank()).quadratic(&hat[form.keyed()..]);
    out.push(raw(&x, 24));
    (0..n).for_each(|i| x[i] = x[i] * weight + ct[i] * (ct[i] - keyed[i] - keyed[i]) - wide[i] * wide[i]);
    out.extend([raw(&keyed, 24), raw(&wide, 24), raw(&x, 24)]);
    ring::backward(&mut x);
    out.push(raw(&x, 24));
    pairs.add_zero_q("glaze-lasting/product", &[&digest], &mut x);
    out.push(raw(&x, 24));
    out
}

/// What Multiply rounds toward, from the shares as they stand after this step.
fn target(p: &mut Play) -> Vec<Vec<u8>> {
    let [slots, squares] = p.hosts[0].signer.seen().0;
    let w = Vec::from_iter(slots.iter().zip(&squares).take(256).map(|(&x, &y)| x * x - y));
    if w.is_empty() { Vec::new() } else { vec![raw(&w, 24), raw(&ring::from_slots(&w), 24)] }
}

/// Both attempts of a block, drawn again from the bytes of Commit, what stays secret until Reveal, and both radii.
fn nonces(p: &mut Play, public: &Public, b: usize) -> [Vec<Vec<u8>>; 3] {
    let (head, context) = (commit_request(public, b), toss::context(&public.sid, 0, b as u32));
    let (g, seed, seeded) = (&p.group, p.hosts[0].signer.block_view(b).0, p.hosts[0].signer.seen().2[0]);
    let key = p.hosts[0].signer.key();
    let hedged = key.hedge(2, &[&context[..], &head].concat(), &[7; 32]);
    let mut d = Draw::new("glaze-joined/commit", &[&context, &hedged[..32]]);
    let (pad, turn) = (d.key(), rotation::expand(&seeded, 0, b));
    let first = wire::cell_pad(&context, &pad, 0, 16, g.row.core.cell_bits);
    let (mut out, mut early) = (vec![raw(&hedged, 32)], vec![pad.to_vec(), raw(&first, 32)]);
    let mut radii = Vec::new();
    for a in 2 * b..2 * b + 2 {
        let [shift, shift2] = toss::shifts(&seeded, 0, a).map(|x| x as usize);
        let fixed = strings::fixed(&context, &seed, a);
        let drawn = latent::draw(&mut d, &fixed, &Toss { shift, shift2 }, &turn);
        let nonce = glaze::nonce::build(&mut d, &g.samplers, &g.public, &key.tested, &drawn.g[..256]);
        let down = glaze::fixed::FRAC - glaze::params::RADIUS_BITS;
        radii.push(raw(&[((drawn.rho + (1 << (down - 1))) >> down) as i64], 8));
        out.extend([raw(&fixed.direction, 32), raw(&fixed.a, 32), raw(&drawn.g, 32), raw(&[drawn.rho], 16)]);
        out.extend([raw(&nonce.y[0], 32), raw(&nonce.y[6], 32)]);
        early.push(raw(&nonce.cells[0], 32));
    }
    [out, early, radii]
}

/// The first masks of the response of party 0, from the requests for Reveal, Prove and Weigh on attempt 0 of block 0.
fn masks(p: &mut Play, public: &Public, [reveal, prove, weigh]: [&[u8]; 3]) -> Vec<u8> {
    let (_, last, [seeded, _]) = p.hosts[0].signer.seen();
    let (mu, bound) = (glaze::fips::mu(&p.group.public, b"m"), wire::arrays::<64>(&reveal[12..])[0]);
    let scores = wire::get_fps(&prove[prove.len() - 30..prove.len() - 2], 5).expect("scores");
    let content = strings::content(&public.sid, &seeded, 0, &public.set, &mu, &bound);
    let (first, end) = (strings::first_view(&content, &last, 0, 0, &scores), 122 + 240 * p.tossed() as usize);
    let label =
        strings::label(&strings::second_view(&first, &weigh[12..122], &weigh[122..end], &weigh[end..]));
    let (mut out, prime) = ([0u64; 4], (1 << 20) - 3);
    for pair in &p.hosts[0].signer.key().pairs[1..] {
        let mut d = Draw::new("glaze-joined/mask", &[pair, &label]);
        for x in out.iter_mut() {
            let (mut low, mut high) = ([0; 8], [0; 8]);
            d.fill(&mut low[..5]);
            d.fill(&mut high[..5]);
            let [low, high] = [low, high].map(|x| u64::from_le_bytes(x) % prime);
            *x += high * ((1 << 40) % prime) % prime + low;
        }
    }
    raw(&out, 32)
}

fn wiped(p: &mut Play, b: usize) -> bool {
    let (seed, e, mu, cap) = p.hosts[0].signer.block_view(b);
    seed == [0; 32] && cap.is_empty() && e.iter().chain(&mu).all(|x| x.to_u64() == 0)
}

#[test]
fn a_pool_and_its_calls_leave_no_secret() {
    for kind in [Kind::PLAIN, Kind::TOSSED] {
        let mut p = Play::new(kind, 5, 2, 4, 2);
        let key = p.hosts[0].signer.key();
        let member = Member::of(&p.group, key).expect("a member");
        let (mut secrets, pairs) = (keys(key, &member), Pairs::new(&member, p.request.set()));
        secrets.extend([raw(&key.share[0], 32), raw(&key.kappa(), 32), raw(&key.tested.kappa, 32)]);
        secrets.extend(lasting(&mut p.hosts[0].loaded));
        let start = started(&mut p);
        secrets.extend(start.map(|x| x[..32].to_vec()));
        while p.round < p.request.rounds() {
            let replies = p.close();
            let (early, mut messages) = (p.round == 4 || p.round == 5, Vec::new());
            let step = || messages = each(&mut p, |i, h| h.round(&replies[i]).map_err(why));
            // The early test frees no list of sums over rows.
            assert!(!(frees(step, |x| dense(x, COLUMNS)) && early));
            (p.messages, p.round) = (messages, p.round + 1);
            secrets.extend([inner(&mut p, &pairs), target(&mut p)].concat());
        }
        secrets.extend(drawn(&start[3], &p.hub.public().sid));
        secrets.sort();
        secrets.dedup();
        let [slots, squares] = p.hosts[0].signer.seen().0;
        secrets.extend([raw(&slots, 24), raw(&slots[200..], 24), raw(&squares[30..], 24)]);
        (0..4).for_each(|b| secrets.extend(held(&mut p, b)));
        assert_eq!(left(&secrets), 0);
        let parts = p.parts();
        let (g, head, context) = (&parts.0, commit_request(&parts.1, 0), toss::context(&parts.1.sid, 0, 0));
        let [own, early, radii] = nonces(&mut p, &parts.1, 0);
        secrets.extend(own);
        let mut block = Block::new(g, &parts.1, 0, &ask(&mut p, Ask::Commit, &[head])).expect("cells");
        assert_eq!(left(&[&secrets[..], &early].concat()), 0);
        p.approve(b"m");
        let reveal = block.reveal_request();
        assert!(block.take_seeds(b"m", &ask(&mut p, Ask::Reveal, std::slice::from_ref(&reveal))));
        let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
        let hedged = |p: &Play, step, request: &[u8]| {
            p.hosts[0].signer.key().hedge(step, &[&context[..], request].concat(), &[7; 32])[..32].to_vec()
        };
        secrets.push(hedged(&p, 3, &request));
        assert!(block.take_scores(&ask(&mut p, Ask::Score, &[request])) && !wiped(&mut p, 0));
        let prove = block.prove_request(0, 0);
        secrets.push(hedged(&p, 4, &prove));
        let mut proved = Vec::new();
        // A radius is short, so both are sought at one place in the two halves of a list.
        let twins = |x: &[u8]| x.chunks(8).zip(x[x.len() / 2..].chunks(8)).any(|x| [x.0, x.1] == radii[..]);
        assert!(!frees(|| proved = ask(&mut p, Ask::Prove, std::slice::from_ref(&prove)), twins));
        assert!(wiped(&mut p, 0) && left(&secrets) == 0);
        let mut request = block.weigh_request(&p.hub, &proved).expect("a request");
        secrets.push(masks(&mut p, &parts.1, [&reveal, &prove, &request]));
        if kind.tossed() {
            request = block.open_request(&ask(&mut p, Ask::Weigh, &[request])).expect("a request");
        }
        // Check frees no list of sums over rows, with one entry for each lane.
        let (step, size) = if kind.tossed() { (Ask::Open, 3 * COLUMNS) } else { (Ask::Weigh, 5 * COLUMNS) };
        let mut replies =
            p.ask(step, &[vec![], request.clone(), request.clone(), request.clone(), request.clone()]);
        assert!(!frees(|| replies[0] = p.one(0, step, &request), |x| dense(x, size)));
        let requests = block.answer_requests(&p.hub, &sent(replies)).expect("requests");
        let answer = || drop(p.one(0, Ask::Answer, &requests[0]).expect("a response"));
        assert!(!frees(answer, |x| dense(x, size)) && left(&secrets) == 0);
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
}

/// Two committed blocks, whose indices, shells and radii differ, leave the same words behind.
#[test]
fn retired_blocks_leave_sizes_and_addresses_alone() {
    let mut p = Play::new(Kind::PLAIN, 5, 2, 2, 1);
    p.ready();
    let public = p.hub.public();
    let both = [0, 1].map(|b| {
        p.one(0, Ask::Commit, &commit_request(&public, b)).expect("cells");
        freed(|| p.hosts[0].signer.retire(b))
    });
    assert!(!both[0].is_empty() && alike(&both[0], &both[1]));
}

/// Whether a block holds the verdicts on four partners, of which the second one failed, or the marks, under their name
/// or before their tag.
fn verdicts(block: &[u8]) -> bool {
    *block == raw(&[0u64, 255, 0, 0], 32)
        || (block.len() == 69 && block[64..] == [0, 4, 0, 0, 0])
        || (block.len() == 36 && block[..4] == [4, 0, 0, 0])
}

/// Whether a load of the files of party 0, whose write is lost, frees its marks.
fn load_frees(p: &Play) -> bool {
    let member = Member::of(&p.group, p.hosts[0].signer.key()).expect("a member");
    let file = |name| p.hosts[0].disk.read(name).expect("a read").expect("a file");
    let (bytes, marks) = (file("store"), file("marks"));
    assert!(verdicts(&marks));
    frees(|| drop(store::load(&member, &bytes, &marks).expect("a store")), verdicts)
}

/// The verdicts of a failed early test and of a failed Check, which stay secret until the marks are written.
#[test]
fn verdicts_are_wiped() {
    for early in [true, false] {
        let mut p = Play::new(Kind::PLAIN, 5, 1, 1, 1);
        p.upto(if early { 0 } else { p.request.rounds() });
        p.hosts[2].loaded.store().parts(0).0.tags.data[0] += Zq::ONE;
        p.upto(5);
        let mut end = None;
        if early {
            let replies = p.close();
            assert!(!frees(|| end = p.hosts[0].round(&replies[0]).map_err(why).err(), verdicts));
            assert!(!load_frees(&p));
        } else {
            let (claims, vw) = ([Claim { terms: vec![(7, Fp::ONE)], value: Fp::ZERO }], [5; 64]);
            let call = |h: &mut Host| h.signer.session().check(&h.loaded, 0, &claims, &vw).expect("a call");
            let (call, rest) = (call(&mut p.hosts[0]).0, p.hosts[1..].iter_mut().map(|h| call(h).1));
            let (messages, h) =
                (Vec::from_iter(rest.flat_map(|m| m[..check::bytes(5)].to_vec())), &mut p.hosts[0]);
            let mut out = None;
            assert!(!frees(|| out = h.signer.session().test(&mut h.loaded, call, &messages).ok(), verdicts));
            let (tested, write) = out.expect("tags");
            assert!(!frees(|| h.loaded.written(write).expect("the write"), verdicts));
            end = h.signer.session().accept(&h.loaded, tested).err();
        }
        assert!(end == Some(Abort::Column) && p.marks()[0] == [2]);
    }
}

/// Check on the claim that slot 7 is zero, which it refuses after the column tests.
#[test]
fn check_leaves_no_secret() {
    let mut p = Play::new(Kind::TOSSED, 5, 1, 1, 2);
    p.ready();
    let (claims, vw) = ([Claim { terms: vec![(7, Fp::ONE)], value: Fp::ZERO }], [5; 64]);
    let session = p.hosts[0].signer.session();
    let (slots, lists) = (session.slots(), session.inner().0);
    let context = check::context(&vw, 1, &claims, slots.len()).expect("a context");
    let mut s = Xof::labelled(b"glaze-lasting/lanes").with(&context).finish();
    let (x, mut weights) = ([(); 3].map(|()| draw_p(&mut s)), vec![Fp::ZERO; slots.len()]);
    let beta = [(); 3].map(|()| Zq::draw(&mut s));
    weights[7] = x[0];
    let g = Vec::from_iter(ring::functional(&weights).into_iter().map(Zq::from_i64));
    // Lane 0 of zeta + beta zeta' modulo X^3 - X - 4, on the pads of group 1 toward the party itself.
    let (pads, four) = (&lists[3][7..13], Zq::from_u64(4));
    let own = pads[0] + beta[0] * pads[3] + four * (beta[2] * pads[4] + beta[1] * pads[5]);
    let mut secrets = vec![raw(&[zq::dot(&g, lists[0])], 24), raw(&[own + zq::dot(&g, lists[1])], 24)];
    secrets.push(raw(&x.map(|x| -(x * slots[7])), 24));
    // Values, tags and keys on the last two covers, which stand at the ends of the columns.
    let covers = lists[4..].iter().flat_map(|x| [x[x.len() / 31 - 2], x[x.len() / 31 - 1]]);
    secrets.extend(covers.map(|x| raw(&[x], 24)));
    let call = |h: &mut Host| h.signer.session().check(&h.loaded, 1, &claims, &vw).expect("a call");
    let (call, rest) = (watched(|| call(&mut p.hosts[0]).0), p.hosts[1..].iter_mut().map(|h| call(h).1));
    let messages = Vec::from_iter(rest.flat_map(|m| m[..check::bytes(3)].to_vec()));
    let h = &mut p.hosts[0];
    let (tested, write) = watched(|| h.signer.session().test(&mut h.loaded, call, &messages)).expect("tags");
    h.loaded.written(write).expect("the write");
    assert!(watched(|| h.signer.session().accept(&h.loaded, tested)).is_err());
    assert_eq!(left(&secrets), 0);
}

/// The share of the link stays behind in none of three forms when the own proof fails and nothing is sent.
#[test]
fn an_unsent_share_of_the_link_is_wiped() {
    for kind in [Kind::PLAIN, Kind::TOSSED] {
        let mut p = Play::new(kind, 5, 1, 1, 1);
        p.ready();
        let parts = p.parts();
        let (block, s) = (p.scored(&parts, 0), &mut p.hosts[0].signer);
        let (toss, (seed, mut e, mut link, _)) = (s.seen().2[0], s.block_view(0));
        e[0] += glaze_proof::Fp::new(1 << 33);
        s.take_over(&parts.1.sid, &toss, &seed, &e);
        link.iter_mut().zip(strings::lambda(&toss, 0)).for_each(|(x, l)| *x += l * e[0]);
        let after = wire::put_fps(&[&[e[0]], &link[..]].concat())[6..27].to_vec();
        let forms = [after, wire::put_fps(&link)[..21].to_vec(), raw(&link, 32)];
        assert_eq!(watched(|| p.one(0, Ask::Prove, &block.prove_request(0, 0))), Err(Abort::Nobody));
        assert_eq!(left(&forms), 0);
    }
}

/// The halves leave no copy in a session, and go with the pool. So do the kept digests of leaves, and the path that
/// waits for Open, which is one of them.
#[test]
fn kept_hashes_are_wiped() {
    for kind in [Kind::PLAIN, Kind::TOSSED] {
        let mut p = Play::new(kind, 5, 2, 4, 1);
        while p.round < p.request.rounds() {
            let replies = p.close();
            (p.messages, p.round) = (each(&mut p, |i, h| h.round(&replies[i]).map_err(why)), p.round + 1);
        }
        let ((leaves, halves), parts) = (p.hosts[0].signer.hashes(), p.parts());
        let cut = |x: &[u8]| Vec::from_iter(x.chunks(strings::SHORT).map(<[u8]>::to_vec));
        assert_eq!((halves.is_empty(), left(&cut(&halves))), (!kind.tossed(), 0));
        let mut block = p.scored(&parts, 0);
        p.proved(&mut block, 0);
        watched(|| p.hosts[0].signer.end());
        assert_eq!(left(&cut(&[halves, leaves.concat()].concat())), 0);
    }
}

/// A load that leaves the heap and ends while its write is owed leaves no mark behind.
#[test]
fn marks_that_wait_for_a_write_are_wiped() {
    let (group, hosts) = play::hosts(Kind::PLAIN, 5, 1, true);
    let member = Member::of(&group, hosts[0].signer.key()).expect("a member");
    let file = |name| hosts[0].disk.read(name).expect("a read").expect("a file");
    let [first, second] = [[1, 3], [2, 4]].map(|parties| {
        let mut loaded = Box::new(Loaded::settled(&member, &file("store"), &file("marks")).expect("a store"));
        drop(loaded.tested(&parties, &[255; 2]));
        freed(move || {
            let held = std::hint::black_box(loaded);
            *held
        })
    });
    let marks = |x: (&[u8], &[u8])| x == (&[10, 0, 0, 0], &[20, 0, 0, 0]);
    let shows = |a: &Vec<u8>, b: &Vec<u8>| a.len() == b.len() && a.chunks(4).zip(b.chunks(4)).any(marks);
    assert!(first.iter().any(|a| a.len() == size_of::<Loaded>()));
    assert!(!first.iter().any(|a| second.iter().any(|b| shows(a, b))));
}
