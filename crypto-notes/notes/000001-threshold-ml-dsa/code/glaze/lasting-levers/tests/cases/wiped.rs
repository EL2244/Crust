//! The secrets of party 0 in a pool, in the forms of memory, for the tests on freed blocks. The root of a test names
//! chains, vectors, squares and pads.
use crate::alike::alike;
use crate::common::host::{Ask, Host};
use crate::common::play::{self, Play, Sent, sent, why};
use crate::keep::{freed, frees, left, raw, watched};
use glaze::draw::Draw;
use glaze::latent::{self, Toss};
use glaze_joined::keys::Key;
use glaze_joined::{rotation, toss, wire};
use glaze_lasting_levers::check::{self, Claim};
use glaze_lasting_levers::coordinator::{Pool, Public, commit_request};
use glaze_lasting_levers::draws::{Draws, near};
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::inner::{self, Label, Use};
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::pairs::{Pairs, draw_p};
use glaze_lasting_levers::params::{DITHER, ERROR};
use glaze_lasting_levers::store::{self, Loaded};
use glaze_lasting_levers::wide::{Modulus, reduce};
use glaze_lasting_levers::zq::{self, Zq};
use glaze_lasting_levers::{ring, samples, strings};
use mldsa::keccak::Xof;
use moulin_core::field::Fp;

/// One call at all parties, with the watch on party 0.
pub fn each(p: &mut Play, f: impl Fn(usize, &mut Host) -> Sent + Sync) -> Vec<Vec<u8>> {
    let first = watched(|| f(0, &mut p.hosts[0]));
    let rest = p.hosts.iter_mut().enumerate().skip(1).map(|(i, h)| f(i, h));
    sent([first].into_iter().chain(rest).collect())
}

/// Whether a block has one of these sizes and is no list of pointers, most of whose bytes are zero.
pub fn dense(block: &[u8], sizes: &[usize]) -> bool {
    sizes.contains(&block.len()) && 2 * block.iter().filter(|&&b| b != 0).count() > block.len()
}

/// The keys of a member, those that are formed from its pair keys, and its digest.
pub fn keys(key: &Key, member: &Member) -> Vec<Vec<u8>> {
    let mut out = Vec::from_iter(key.pairs.iter().map(|x| x.to_vec()));
    for (pair, label) in key.pairs.iter().flat_map(|x| [(x, "lasting/pair"), (x, "joined/engine-pair")]) {
        out.push(Draw::new(&format!("glaze-{label}"), &[pair]).key().to_vec());
    }
    let parts: [&[u8]; 3] = [member.key(), &[0, member.threshold() as u8], &key.pairs.concat()];
    out.push(Draw::new("glaze-lasting/member", &parts).key().to_vec());
    out
}

/// A new pool with the watch on its start, and the four strings of this start.
pub fn started(p: &mut Play) -> [[u8; 64]; 4] {
    let ((hub, task), request) = (Pool::new(&p.request), p.request.clone());
    let count = p.hosts[0].disk.counts().expect("counts")[1].to_le_bytes();
    let seed = p.hosts[0].signer.key().hedge(16, &[&task[..], &count].concat(), &[9; 64]);
    let (mut d, mut parts) = (Draw::new("glaze-samples/pool-coins", &[&seed]), [[0; 64]; 4]);
    parts.iter_mut().for_each(|x| d.fill(x));
    p.hosts[0].signer.end();
    (p.messages, p.hub, p.round) = (each(p, |_, h| h.start(&request, &task, &[9; 64]).map_err(why)), hub, 0);
    parts
}

/// The draws of a session, and the first numbers behind the samples, tags and keys of Upload with party 1.
pub fn drawn(p: &mut Play, later: &[u8; 64]) -> Vec<Vec<u8>> {
    let (sid, store) = (p.hub.public().sid, p.hosts[0].loaded.store());
    let (draws, mut key, chains) = (Draws::new(later, &sid), vec![0; 64], crate::chains());
    Draw::new("glaze-lasting/draw-key", &[later, &sid]).fill(&mut key);
    let first = |(name, chain)| raw(&draws.chain(name, 0, chain, 1), 24);
    let mut out = Vec::from_iter(["nz", "y", "g", "pm"].into_iter().zip(chains).map(first));
    let y = Vec::from_iter(draws.chain("y", 0, chains[1], 2).iter().map(|&y| Zq::from_big(y)));
    let mask = Zq::from_big(near(draws.chain("g", 0, chains[2], 1)[0], Fp::ZERO));
    out.extend([key, raw(&y, 24), raw(&[mask], 24), raw(&draws.uniform_q("cm", 1, 1), 24)]);
    out.push(raw(&draws.uniform_p("hm", 0, 3), 24));
    let setup = *store.sid();
    let at = |prover, x: &[i32]| {
        let vectors = inner::Vectors::new(&Label { setup, prover, run: sid, using: Use::Upload }, 1, 0, 2);
        inner::inner(&vectors, &[vectors.all()], x)
    };
    let (own, noise) = (at(0, store.own()), draws.chain("er", 0, ERROR, 2));
    let (rests, dithers) = (samples::commit(&own, &y, &noise).rests, draws.chain("dt", 20, DITHER, 2));
    let (tags, keys) = (at(0, &store.parts(1).0.long), at(1, &store.parts(1).1.long));
    let numbers = [0, 1].map(|v| tags[v].add(dithers[v]));
    let rounded = numbers.map(|x| <Zq as Modulus>::split(reduce(x)).1);
    let later = draws.chain("er", 2, ERROR, 2);
    let lists = [&own[..], &noise, &later, &rests, &dithers, &tags, &keys, &numbers, &rounded];
    out.extend(lists.map(|x| raw(x, 48)));
    out
}

/// What the session keeps now, and what its steps form from <a, lambda x> and the phase.
pub fn kept(p: &mut Play, pairs: &Pairs) -> Vec<Vec<u8>> {
    let (sid, host) = (p.hub.public().sid, &mut p.hosts[0]);
    let digest = host.signer.seen().1;
    let (lists, phase) = host.signer.session().inner();
    let ends = lists.iter().filter(|x| !x.is_empty()).flat_map(|x| [&x[..1], &x[x.len() - 1..]]);
    let mut out = Vec::from_iter(ends.filter(|x| x[0] != Zq::ZERO).map(|x| raw(x, 24)));
    let (keyed, n, mut padded) = (lists[0], phase.len(), lists[0].to_vec());
    pairs.add_zero_q("glaze-lasting/sample", &[&sid], &mut padded);
    out.extend(phase.get(..3).map(|x| raw(x, 24)));
    if phase.is_empty() || lists[1].is_empty() {
        return out;
    }
    let mut wide = Vec::from_iter(phase.iter().map(|&x| Zq::from_i64(x)));
    let mut ct = Vec::from_iter((0..n).map(|i| lists[1][i] + keyed[i] + wide[i]));
    let limbs =
        [0, 1].map(|k| Vec::from_iter(phase[..8].iter().map(|x| [x & ((1 << 30) - 1), x >> 30][k] as i32)));
    out.extend([raw(&padded, 24), raw(&wide, 24), raw(&limbs[0], 32), raw(&limbs[1], 32)]);
    let (mut keyed, mut hat) = (keyed.to_vec(), host.loaded.store().share().to_vec());
    [&mut keyed, &mut wide, &mut ct, &mut hat].into_iter().for_each(|x| ring::forward(x));
    let vectors = crate::vectors(&host.loaded, &sid, n / 256);
    let mut x = crate::squares(&vectors, &hat[host.loaded.form().keyed()..]);
    let weight = zq::lagrange(&pairs.set, 0, 0);
    out.push(raw(&x, 24));
    for i in 0..x.len() {
        x[i] = x[i] * weight + ct[i] * (ct[i] - keyed[i] - keyed[i]) - wide[i] * wide[i];
    }
    out.extend([raw(&keyed, 24), raw(&wide, 24), raw(&x, 24)]);
    ring::backward(&mut x);
    out.push(raw(&x, 24));
    crate::pad(pairs, &digest, &mut x);
    out.push(raw(&x, 24));
    out
}

/// What a block holds until its call, in the forms of memory.
pub fn held(p: &mut Play, b: usize) -> Vec<Vec<u8>> {
    let (seed, e, mu) = p.hosts[0].signer.block_view(b);
    let mut out = vec![seed.to_vec(), raw(&e, 16), raw(&[e[0], e[1]].map(|x| x.to_u64()), 16), raw(&mu, 32)];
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

/// Both attempts of a block, drawn again from the bytes of Commit, what stays secret until Reveal, and both radii.
pub fn nonces(p: &mut Play, public: &Public, b: usize) -> [Vec<Vec<u8>>; 3] {
    let (head, context) = (commit_request(public, b), toss::context(&public.sid, 0, b as u32));
    let (g, seed, seeded) = (&p.group, p.hosts[0].signer.block_view(b).0, p.hosts[0].signer.seen().2);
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

/// A radius is short, so both are sought at one place in the two halves of a list.
pub fn twins(block: &[u8], radii: &[Vec<u8>]) -> bool {
    block.chunks(8).zip(block[block.len() / 2..].chunks(8)).any(|x| [x.0, x.1] == *radii)
}

/// The bytes of a step of block 0.
pub fn hedged(p: &Play, step: u8, request: &[u8]) -> Vec<u8> {
    let context = toss::context(&p.hub.public().sid, 0, 0);
    p.hosts[0].signer.key().hedge(step, &[&context[..], request].concat(), &[7; 32])[..32].to_vec()
}

/// The first masks of the response, from the digest of block 0 and the requests for Reveal, Prove and Weigh.
pub fn masks(p: &mut Play, last: &[u8; 64], [reveal, prove, weigh]: [&[u8]; 3]) -> Vec<u8> {
    let (public, seeded) = (p.hub.public(), p.hosts[0].signer.seen().2);
    let (mu, bound) = (glaze::fips::mu(&p.group.public, b"m"), wire::arrays::<64>(&reveal[12..])[0]);
    let scores = wire::get_fps(&prove[prove.len() - 30..prove.len() - 2], 5).expect("scores");
    let content = strings::content(&public.sid, &seeded, 0, &public.set, &mu, &bound);
    let first = strings::first_view(&content, last, 0, 0, &scores);
    let label = strings::label(&strings::second_view(&first, &weigh[12..122], &[], &weigh[122..]));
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

/// Two committed blocks, whose indices, shells and radii differ, leave the same words behind.
#[test]
fn retired_blocks_leave_sizes_and_addresses_alone() {
    let mut p = Play::new(5, 2, 2, 1);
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

/// The verdicts of a failed early test and of a failed proof, which stay secret until the marks are written.
#[test]
fn verdicts_are_wiped() {
    let mut p = Play::new(5, 1, 1, 1);
    p.upto(2);
    p.hosts[2].signer.session().tag_moved(0, Some(0), 0);
    let mut end = None;
    while end.is_none() {
        let (replies, mut first) = (p.close(), None);
        assert!(!frees(|| first = Some(p.hosts[0].round(&replies[0]).map_err(why)), verdicts));
        let rest = (1..5).map(|i| p.hosts[i].round(&replies[i]).map_err(why));
        let all = Vec::from_iter(first.into_iter().chain(rest));
        (end, p.messages) = (all[0].clone().err(), all.into_iter().flatten().collect());
    }
    assert!(end == Some(Abort::Column) && p.marks()[0] == [2]);
    let mut p = Play::new(5, 1, 1, 1);
    p.ready();
    p.hosts[2].loaded.store().parts(0).0.long[0] += 1 << 20;
    let parts = p.parts();
    let mut block = p.scored(&parts, 0);
    let proved = sent(p.ask(Ask::Prove, &vec![block.prove_request(0, 0); 5]));
    let (request, mut end) = (block.weigh_request(&p.hub, &proved).expect("a request"), None);
    let weighed = sent(p.ask(Ask::Weigh, &vec![request; 5]));
    let requests = block.answer_requests(&weighed).expect("requests");
    assert!(!frees(|| end = p.one(0, Ask::Answer, &requests[0]).err(), verdicts));
    assert!(end == Some(Abort::Column) && p.marks()[0] == [2] && !load_frees(&p));
}

/// Check on the claim that slot 7 is zero, which it refuses after the digit tests.
#[test]
fn check_leaves_no_secret() {
    let mut p = Play::new(5, 1, 1, 2);
    p.ready();
    let (claims, vw) = ([Claim { terms: vec![(7, Fp::ONE)], value: Fp::ZERO }], [5; 64]);
    let (sid, set, host) = (p.hub.public().sid, [0, 1, 2, 3, 4], &mut p.hosts[0]);
    let session = host.signer.session();
    let (slots, lists, [_, tags, keys]) = (session.slots(), session.inner().0, session.macs(0));
    let context = check::context(&vw, 1, &claims, slots.len()).expect("a context");
    let mut s = Xof::labelled(b"glaze-lasting/lanes").with(&context).finish();
    let (x, mut weights) = ([(); 5].map(|()| draw_p(&mut s)), vec![Fp::ZERO; slots.len()]);
    let beta = [(); 5].map(|()| Zq::draw(&mut s));
    weights[7] = x[0];
    let g = Vec::from_iter(ring::functional(&weights).into_iter().map(Zq::from_i64));
    // Lane 0 of x + beta x' modulo X^5 - X - 4, on the last ten values of a list, which belong to group 1.
    let lane = |all: &[Zq]| {
        let x = &all[all.len() - 10..];
        (1..5).fold(x[0] + beta[0] * x[5], |sum, m| sum + Zq::from_u64(4) * beta[5 - m] * x[5 + m])
    };
    let own = lane(&lists[2][..lists[2].len() / 5]) + zq::dot(&g, lists[1]);
    let back = crate::vectors(&host.loaded, &sid, slots.len() / 256).adjoint(&g);
    let sum = lane(tags) - zq::lagrange(&set, 0, 0) * zq::dot(&back, &host.loaded.facing(1).0.joined);
    let values = [zq::dot(&g, lists[0]), own, sum, keys[keys.len() - 10]];
    let mut secrets = Vec::from_iter(values.map(|x| raw(&[x], 24)));
    secrets.push(raw(&x.map(|x| -(x * slots[7])), 24));
    // What the keys on party 1 must give is the sum of tags there, up to the sign.
    let other = &mut p.hosts[1];
    let theirs = lane(other.signer.session().macs(0)[1])
        - zq::lagrange(&set, 1, 0) * zq::dot(&back, &other.loaded.facing(0).0.joined);
    secrets.extend([theirs, -theirs].map(|x| raw(&[x], 24)));
    let call = |h: &mut Host| h.signer.session().check(&h.loaded, 1, &claims, &vw).expect("a call");
    let (call, rest) = (watched(|| call(&mut p.hosts[0]).0), p.hosts[1..].iter_mut().map(|h| call(h).1));
    let messages = Vec::from_iter(rest.flat_map(|m| m[..check::BYTES].to_vec()));
    let host = &mut p.hosts[0];
    let (session, loaded) = (host.signer.session(), &mut host.loaded);
    let read = watched(|| session.read_check(loaded, call, &messages)).expect("tags");
    let (tested, write) = watched(|| session.test(loaded, read, &[0; 4])).expect("a test");
    loaded.written(write).expect("the write");
    assert!(watched(|| session.accept(loaded, tested)).is_err() && loaded.marked() == Ok(Vec::new()));
    assert_eq!(left(&secrets), 0);
}

/// The share of the link stays behind in none of three forms when the own proof fails and nothing is sent.
#[test]
fn an_unsent_share_of_the_link_is_wiped() {
    let mut p = Play::new(5, 1, 1, 1);
    p.ready();
    let parts = p.parts();
    let (block, s) = (p.scored(&parts, 0), &mut p.hosts[0].signer);
    s.bend_share(Some(0), 0, 1 << 33);
    let (toss, (_, e, mut link)) = (s.seen().2, s.block_view(0));
    link.iter_mut().zip(strings::lambda(&toss, 0)).for_each(|(x, l)| *x += l * e[0]);
    let after = wire::put_fps(&[&[e[0]], &link[..]].concat())[6..27].to_vec();
    let forms = [after, wire::put_fps(&link)[..21].to_vec(), raw(&link, 32)];
    assert_eq!(watched(|| p.one(0, Ask::Prove, &block.prove_request(0, 0))), Err(Abort::Nobody));
    assert_eq!(left(&forms), 0);
}

/// The kept digests of leaves go with the pool.
#[test]
fn kept_digests_of_leaves_are_wiped() {
    let mut p = Play::new(5, 2, 2, 1);
    p.ready();
    let leaves = p.hosts[0].signer.leaves();
    watched(|| p.hosts[0].signer.end());
    assert_eq!((leaves.len(), left(&leaves)), (2, 0));
}

/// A load that leaves the heap and ends while its write is owed leaves no mark behind.
#[test]
fn marks_that_wait_for_a_write_are_wiped() {
    let (group, hosts) = play::hosts(5, 1, true);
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
