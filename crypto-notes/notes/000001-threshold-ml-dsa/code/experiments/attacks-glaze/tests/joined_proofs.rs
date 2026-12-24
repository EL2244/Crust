//! Two proofs on one commitment of joined Glaze (specs/glaze-joined.md, section 8), on the crate at row 207, 5 of 5.
//! The key stands under a fixed seed of the matrix, with no test of its file. Pools have 8 blocks, of the 8,192 of a
//! full one, and run on the lattice engine with their true coins. The adversary is the coordinator alone. It reads
//! messages, and it gets a second proof from a start on old bytes or from a copied process. A proof shows each row of
//! the commitment at five points, under five random values of the row, so a second proof gives five equations on each
//! row. One line shows its gain only under variants/joined-one-pad.toml. The last test is given kappa and the latents,
//! and it simulates the releases.
use attacks_glaze::copies_lattice::{Equations, Kind};
use attacks_glaze::joined::honest::keys::quick;
use attacks_glaze::joined::honest::run::{Desk, reveal, signers};
use attacks_glaze::report;
use attacks_glaze::roots::{C, at_roots, from_roots, ints_at_roots};
use glaze::draw::Draw;
use glaze::latent::{self, Toss};
use glaze_joined::coordinator::Block;
use glaze_joined::form::NARROW;
use glaze_joined::keys::{Group, Key};
use glaze_joined::listing::{FOUR, read_four, toss_seed};
use glaze_joined::pool::{Pool, Public, Ready, Request};
use glaze_joined::relation::{self, Statement};
use glaze_joined::sign::Signer;
use glaze_joined::wire::{self, Digest, HEAD, LINK};
use glaze_joined::{argument, blocks, keyblock, nonce, range, rotation, rows, short, toss};
use glaze_proof::Fp;
use glaze_proof::hash::{Transcript, sample_fp};
use glaze_proof::pack::Reader;
use glaze_proof::poly::{Interp, small_points};
use mldsa::Xof;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use moulin_mpc::session::Step;
use std::f64::consts::LN_2;
use std::sync::Arc;

/// The round of List on a chain of 8: nonces, three rounds of the engine and six of the program come first.
const LIST: usize = 10;
const BLOCKS: usize = 8;

/// The messages of a pool by round and place, and the common parts of the replies.
#[derive(Default)]
struct Record {
    sent: Vec<Vec<Vec<u8>>>,
    common: Vec<Vec<u8>>,
}

struct World {
    group: Arc<Group>,
    request: Request,
    crs: Crs,
}

impl World {
    fn new() -> (World, Vec<Key>) {
        let (group, keys) = quick(207, 0, 1);
        let (request, mut crs) = (Request::new(&group, &[0, 1, 2, 3, 4], BLOCKS), Crs::new());
        request.expand(&mut crs).expect("within the caps");
        (World { group, request, crs }, keys)
    }

    /// A pool in which the first parties run on this count and their usual bytes, and the coordinator takes the
    /// messages of the others from a record. It ends at a refusal, or where the record ends.
    #[allow(clippy::vec_box, clippy::type_complexity)]
    fn pool(&self, keys: &[Key], count: u64, old: &Record) -> Result<(Record, Vec<Box<Ready>>), String> {
        let (mut hub, task) = Pool::<Lattice>::coordinator(&self.request).expect("a task");
        let bytes = |i: usize| harness::seed::fixed::<64>("attacks-glaze/pool", i as u64);
        let start = |k: &Key| Pool::<Lattice>::party(&self.crs, k, &self.request, &task, count, &bytes(k.id));
        let (mut parties, mut sent): (Vec<_>, Vec<_>) =
            keys.iter().map(|k| start(k).expect("a start")).unzip();
        let (mut record, mut ready) = (Record::default(), Vec::new());
        for round in 0.. {
            sent.extend(old.sent.get(round).map_or(&[][..], |all| &all[keys.len()..]).iter().cloned());
            record.sent.push(sent.clone());
            if keys.len() < 5 && round == old.sent.len() {
                break;
            }
            sent.iter().enumerate().for_each(|(p, m)| hub.take(p, m).expect("a message"));
            let turn = hub.close(&self.crs).expect("replies");
            record.common.push(turn.replies.common(0).to_vec());
            let steps: Vec<_> = std::thread::scope(|scope| {
                let (crs, replies) = (&self.crs, &turn.replies);
                let each = parties.iter_mut().enumerate();
                let running: Vec<_> =
                    each.map(|(p, x)| scope.spawn(move || x.round(crs, &replies.to(p)))).collect();
                running.into_iter().map(|t| t.join().expect("a party ends")).collect()
            });
            sent = Vec::new();
            for step in steps {
                match step.map_err(|why| format!("refused in round {round}: {why:?}"))? {
                    Step::Send(message) => sent.push(message),
                    Step::Done(pool) => ready.push(pool),
                    _ => unreachable!("each party sends in each round"),
                }
            }
            if turn.done.is_some() {
                break;
            }
        }
        Ok((record, ready))
    }

    /// The toss seed, from the replies up to Toss.
    fn toss(&self, sid: &Digest, r: &Record) -> Digest {
        let view =
            |d: Digest, common: &Vec<u8>| moulin_mpc::hash::hash(moulin_mpc::labels::VIEW, &[&d, common]);
        let digest = r.common[..=LIST].iter().fold(*sid, view);
        toss_seed(self.request.setting(), sid, &digest, &r.common[LIST], &r.common[LIST + 1])
            .expect("openings")
    }
}

/// The tie of party 0 and the proof on its key block, in its message of Link.
fn linked(r: &Record) -> &[u8] {
    &r.sent[LIST + 2][0][FOUR * BLOCKS / 2..]
}

/// What a proof shows of the rows: at each point the weights of the 22 values of a row, and the value of each column.
#[derive(Clone)]
struct Seen {
    weights: Vec<Vec<Fp>>,
    values: Vec<Vec<Fp>>,
}

impl Seen {
    /// Reads on from the polynomials of step 5, on the transcript so far.
    fn read(mut t: Transcript, r: &mut Reader, columns: usize) -> Seen {
        r.rows(5, 58).iter().for_each(|q| t.absorb_fps(b"polynomial", q));
        let (counter, mut d, mut points) = (r.bits(32), [0u8; 64], Vec::new());
        t.stream(b"work").squeeze(&mut d);
        let mut s = Xof::labelled(b"glaze-joined/points").with(&d).with(&counter.to_le_bytes()).finish();
        s.squeeze(&mut [0; 4]);
        while points.len() < 5 {
            points.extend(Some(sample_fp(&mut s)).filter(|x| x.to_u64() >= 1 << 20 && !points.contains(x)));
        }
        let row = Interp::new(small_points(0, 22));
        Seen { weights: points.iter().map(|&x| row.weights(x)).collect(), values: r.rows(5, columns) }
    }

    fn and(&self, other: &Seen) -> Seen {
        let join = |a: &[Vec<Fp>], b: &[Vec<Fp>]| [a, b].concat();
        Seen { weights: join(&self.weights, &other.weights), values: join(&self.values, &other.values) }
    }

    /// The same, read as if the five random values of each row were one.
    fn merged(&self) -> Seen {
        let one = |w: &Vec<Fp>| {
            w[..17].iter().copied().chain([w[17..].iter().fold(Fp::ZERO, |s, &x| s + x)]).collect()
        };
        Seen { weights: self.weights.iter().map(one).collect(), values: self.values.clone() }
    }

    /// The equations on a row whose first places are short and whose other values are free.
    fn short(&self, places: usize) -> Option<Equations> {
        let kind = |c| if c < places { Kind::Small } else { Kind::Any };
        let kinds: Vec<Kind> = (0..self.weights[0].len()).map(kind).collect();
        Equations::new(&self.weights, &kinds)
    }

    /// The values of a row at the points, once these differences are added to its places.
    fn row(&self, r: usize, sent: &[Fp]) -> Vec<Fp> {
        let moved = |w: &Vec<Fp>| sent.iter().zip(w).fold(Fp::ZERO, |sum, (&d, &w)| sum + d * w);
        self.values.iter().zip(&self.weights).map(|(v, w)| v[1 + r] + moved(w)).collect()
    }

    /// The bits at the first places of these rows.
    fn bits(&self, rows: std::ops::Range<usize>, places: usize) -> Option<Vec<i64>> {
        let (e, mut out) = (self.short(places)?, Vec::new());
        for r in rows {
            out.extend(e.solve_within(&self.row(r, &[]), 1)?[..places].iter().map(|x| x.centered()));
        }
        out.iter().all(|&x| x >= 0).then_some(out)
    }
}

/// The value of n bits in the range from 0 to most.
fn ranged(bits: &[i64], most: u64) -> i64 {
    bits.iter().enumerate().map(|(i, b)| b * range::weight(most, i) as i64).sum()
}

/// kappa of party 0 from two Links, each with the name and the record of its pool.
fn kappa(w: &World, links: [(&Digest, &Record); 2]) -> Option<[i32; 128]> {
    let read = |(sid, r): (&Digest, &Record)| {
        let (seed, entry, end) = (w.toss(sid, r), linked(r), w.request.setting().entry() - 64);
        let (tie, upsilon) = (read_four(&entry[..FOUR]).expect("a tie"), toss::upsilon(&seed, 0));
        let binding = wire::digest("glaze-joined/key-statement", &[&seed, &[0, 0], &entry[..FOUR]]);
        let (context, mut digest) = (toss::context(sid, 0, u32::MAX), [0; 64]);
        digest[..48].copy_from_slice(&r.common[LIST][end - 48..end]);
        assert!(keyblock::verify(&NARROW, &context, &digest, &binding, &upsilon, &tie, &entry[FOUR..]));
        let (mut t, mut proof) = (Transcript::new(b"glaze-joined/key-proof"), Reader::new(&entry[FOUR..]));
        proof.digest(48);
        proof.fps(918);
        t.absorb(b"context", &context);
        t.absorb(b"block", &digest[..48]);
        t.absorb(b"binding", &binding);
        upsilon.iter().for_each(|row| t.absorb_fps(b"upsilon", row));
        t.absorb_fps(b"tie", &tie);
        (Seen::read(t, &mut proof, 92), tie, upsilon)
    };
    let [(one, tie, upsilon), (two, tie2, upsilon2)] = links.map(read);
    let seen = one.and(&two);
    let bits = [seen.bits(1..75, 17)?, seen.bits(75..76, 15)?].concat();
    let mut out = [0i32; 128];
    for t in 1..128 {
        out[t] = ranged(&bits[3 + 10 * (t - 1)..3 + 10 * t], 728) as i32 - 364;
    }
    // The mask of the tie is the same in both, so their difference is a linear equation in kappa_0.
    let moved = |k: &[i32; 128]| {
        keyblock::tie(k, &[Fp::ZERO; 4], &upsilon)[0] - keyblock::tie(k, &[Fp::ZERO; 4], &upsilon2)[0]
    };
    let first = std::array::from_fn(|t| i32::from(t == 0));
    out[0] = ((tie[0] - tie2[0] - moved(&out)) * moved(&first).inverse()).centered() as i32;
    Some(out)
}

#[test]
fn two_links_on_one_key_block() {
    let (w, keys) = World::new();
    let (first, ready) = w.pool(&keys, 1, &Record::default()).expect("a pool");
    let (second, later) = w.pool(&keys, 2, &Record::default()).expect("a pool");
    let (sid, other, truth) = (ready[0].public().sid, later[0].public().sid, keys[0].kappa());
    let count = |found: Option<[i32; 128]>| match found {
        Some(k) => format!("{} of 128 coefficients of kappa", (0..128).filter(|&t| k[t] == truth[t]).count()),
        None => "no solution".into(),
    };
    // The coordinator replays the record, with a secret of the toss of its own choice at the place of party 2.
    let mut old = Record { sent: first.sent[..LIST + 2].to_vec(), common: Vec::new() };
    old.sent[LIST + 1][2][0] ^= 1;
    let (at, cm) = (old.sent[LIST][2].len() - 64, [&sid[..], &[2, 0], &old.sent[LIST + 1][2]]);
    let cm = wire::digest("glaze-joined/toss-commit", &cm);
    old.sent[LIST][2][at..].copy_from_slice(&cm);
    for (play, number, expected) in [
        ("old bytes and the old count", 1, "128 of 128 coefficients of kappa"),
        ("old bytes and a new count", 3, "refused in round 2: Echo"),
    ] {
        let outcome = match w.pool(&keys[..1], number, &old) {
            Ok((again, _)) => count(kappa(&w, [(&sid, &first), (&sid, &again)])),
            Err(why) => why,
        };
        report(&format!("party 0 starts again on {play}"), &outcome, expected);
    }
    report("the Links of two pools", &count(kappa(&w, [(&sid, &first), (&other, &second)])), "no solution");
}

/// A proof on a block, as its verifier reads it.
struct Proof {
    seen: Seen,
    leaf: Vec<Fp>,
    masked: Vec<Fp>,
    z: Vec<Fp>,
    g: Vec<i16>,
    flips: Vec<u8>,
}

impl Proof {
    fn read(st: &Statement, bytes: &[u8]) -> Proof {
        assert!(relation::verify(st, bytes).is_some());
        let (mut r, mut t, n) = (Reader::new(bytes), Transcript::new(b"glaze-joined/proof"), st.numbers);
        let (root, test, leaf, salt, masked) = (r.digest(48), r.fps(952), r.fps(267), r.bytes(32), r.fps(70));
        let z: Vec<Fp> = (0..70).map(|_| Fp::from_i64(r.bits(26) as i64 - (1 << 25))).collect();
        let (later, flips): (_, Vec<u8>) = (r.fps(133), (0..215).map(|_| r.bits(1) as u8).collect());
        t.absorb(b"context", &st.context);
        t.absorb(b"block", &argument::digest(&NARROW.block, &st.context, &root, &test)[..48]);
        t.absorb(b"binding", &st.binding);
        t.absorb_number(b"attempt", st.attempt);
        t.absorb_fps(b"row", &[n.m0, n.m1, n.b, n.constant, n.slack, n.n1].map(Fp::from_i64));
        t.absorb(b"challenge", &st.c.map(|x| x as u8));
        t.absorb(b"rotation", &st.rotation.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>());
        t.absorb(b"shifts", &st.shifts);
        for j in 0..4 {
            t.absorb_fps(b"lambda", &st.lambda[j]);
            t.absorb_fps(b"upsilon", &st.upsilon[j]);
        }
        t.absorb_fps(b"tie", &st.tie);
        t.absorb_fps(b"score", &[st.score]);
        t.absorb_fps(b"link", &st.link);
        t.absorb_fps(b"leaf", &leaf);
        t.absorb(b"salt", &salt);
        t.absorb_fps(b"masked y", &masked);
        let g = short::matrix(&NARROW.test, &mut t.stream(b"matrix"));
        t.absorb_fps(b"z", &z);
        t.absorb_fps(b"later", &later);
        t.absorb(b"bits", &flips);
        Proof { seen: Seen::read(t, &mut r, 65), leaf, masked, z, g, flips }
    }
}

/// Shell, radius and direction of an attempt.
type Latent = (usize, i64, Vec<i64>);

/// Shell and radius for the attempt of the first proof, from what the listed proofs show.
fn radius(first: &Proof, seen: &Seen) -> Option<(usize, i64)> {
    // Rows 36 to 40 hold the places from 612 on, and so the masks of the bits from number 9 on.
    let masks = seen.bits(36..41, 17)?;
    let bit = |i: usize| masks[i - 9] ^ i64::from(first.flips[i]);
    let shell = (0..63).find(|s| bit(17 + s) == 1)?;
    let over: Vec<i64> = (80..93).map(bit).collect();
    Some((shell, i64::from(glaze::tables::LOW[shell]) + ranged(&over, 8191)))
}

/// The same with the direction.
fn latent(first: &Proof, seen: &Seen) -> Option<Latent> {
    let (shell, radius) = radius(first, seen)?;
    let (e, mut a) = (seen.short(17)?, Vec::new());
    for r in 0..15 {
        let found = e.solve_within(&seen.row(16 + r, &first.leaf[17 * r..17 * (r + 1)]), 4101)?;
        a.extend(found[..17].iter().map(|x| x.centered()));
    }
    // Row 32 holds the masks of y_11 to y_27, and y = z - G a is now known but for the last two entries of a.
    let g = |c: usize, i: usize| Fp::from_i64(first.g[257 * (11 + c) + i].into());
    let known = |c: usize| (0..255).fold(first.z[11 + c], |y, i| y - g(c, i) * Fp::from_i64(a[i]));
    let sent: Vec<Fp> = (0..17).map(|c| first.masked[11 + c] - known(c)).collect();
    let last = |w: &Vec<Fp>, i: usize| (0..17).fold(Fp::ZERO, |sum, c| sum - w[c] * g(c, i));
    let left = |w: &Vec<Fp>| [&[last(w, 255), last(w, 256)], &w[17..]].concat();
    let kinds = [vec![Kind::Small; 2], vec![Kind::Any; 5]].concat();
    let e = Equations::new(&seen.weights.iter().map(left).collect::<Vec<_>>(), &kinds)?;
    a.extend(e.solve_within(&seen.row(32, &sent), 4101)?[..2].iter().map(|x| x.centered()));
    Some((shell, radius, a))
}

/// For the judge: what signer 0 drew at Commit for the attempts of block b.
fn drawn(s: &Signer, g: &Group, pool: &Public, b: usize) -> Vec<Latent> {
    let (view, context) = (s.held(b).expect("a pool").0, toss::context(&pool.sid, 0, b as u32));
    let hedged = s.key().hedge(2, &[&context[..], &wire::head(&pool.sid, b)].concat(), &[7; 32]);
    let (mut d, turn) =
        (Draw::new("glaze-joined/commit", &[&context, &hedged[..32]]), rotation::expand(&view.toss, 0, b));
    d.fill(&mut [0; 32]);
    let each = |k: usize| {
        let (fixed, by) =
            (blocks::fixed(&context, &view.seeds[b], 2 * b + k), toss::shifts(&view.toss, 0, 2 * b + k));
        let l = latent::draw(&mut d, &fixed, &Toss { shift: by[0].into(), shift2: by[1].into() }, &turn);
        let (round, cell) = (nonce::Rounder::new(), g.follows.score.cell);
        let y = nonce::build(&mut d, &g.samplers, &round, &g.public, cell, &s.key().tested, &l.g[..256]);
        assert!(y.y[..7] == s.nonce(b, k).expect("a nonce")[..]);
        (l.shell, ((l.rho + (1 << 53)) >> 54) as i64, fixed.a.clone())
    };
    (0..2).map(each).collect()
}

/// What a coordinator holds of a ready pool, with the toss seed and the tie of party 0.
struct Known<'a> {
    g: &'a Group,
    pool: &'a Public,
    seed: Digest,
    tie: [Fp; 4],
}

impl Known<'_> {
    /// The proof of signer 0 on attempt k of block b, whose request for Score and scores at this signer are given.
    fn proof(
        &self,
        s: &mut Signer,
        block: &Block,
        (b, k): (usize, usize),
        asked: [&[u8]; 2],
        bytes: u8,
    ) -> Proof {
        let (g, pool, seed, tie) = (self.g, self.pool, &self.seed, self.tie);
        let set: Vec<u8> = (0..5u16).flat_map(u16::to_le_bytes).collect();
        let (mu, bound) = (glaze::fips::mu(&g.public, b"m"), block.reveal_request());
        let parts: [&[u8]; 6] = [&pool.last, seed, &(b as u32).to_le_bytes(), &set, &mu, &bound[HEAD..]];
        let content = wire::digest("glaze-joined/content", &parts);
        let reply = s.prove(&block.prove_request(k), &[bytes; 32]).expect("a proof");
        let (link, c_tilde) = (read_four(&reply[..LINK]).expect("a link"), &asked[0][HEAD + 64 * k..][..64]);
        let score = wire::get_fps(asked[1], 2).expect("scores")[k];
        let values = wire::put_fps(&[&[score][..], &link, &tie].concat());
        let parts: [&[u8]; 6] = [&content, &[0, 0], &[k as u8, 0], c_tilde, &values, &rows::record(&g.row)];
        let st = Statement {
            context: toss::context(&pool.sid, 0, b as u32),
            binding: wire::digest("glaze-joined/statement", &parts),
            attempt: (2 * b + k) as u64,
            numbers: g.follows.numbers,
            c: wire::challenge(g, c_tilde),
            rotation: rotation::matrix(seed, 0, b),
            shifts: toss::shifts(seed, 0, 2 * b + k),
            lambda: toss::lambda(seed),
            upsilon: toss::upsilon(seed, 0),
            tie,
            score,
            link,
        };
        Proof::read(&st, &reply[LINK + 48..])
    }

    /// Block b on these cells and seeds, and its request for Score.
    fn block(&self, b: usize, cells: &[Vec<u8>], seeds: &[Vec<u8>]) -> (Block<'_>, Vec<u8>) {
        let mut block = Block::new(self.g, self.pool, b, cells).expect("sums");
        assert!(block.take_seeds(b"m", seeds));
        let request = block.score_request(vec![block.steer(0), block.steer(1)]);
        (block, request)
    }

    /// Makes up scores beside those of signer 0, so that each sum lies in the window. Prove asks for no proof of them.
    fn fill(&self, block: &mut Block, own: &[u8]) {
        let level = Fp::from_i64(self.g.follows.score.level);
        let rest: Vec<Fp> = wire::get_fps(own, 2).expect("scores").iter().map(|&o| level - o).collect();
        let (rest, zero) = (wire::put_fps(&rest), wire::put_fps(&[Fp::ZERO; 2]));
        assert!(block.take_scores(&[own.to_vec(), rest, zero.clone(), zero.clone(), zero]));
    }

    /// A proof from a signer that holds the pool again and draws new bytes, beside cells and seeds of the true run.
    fn replayed(&self, s: &mut Signer, b: usize, cells: &[Vec<u8>], seeds: &[Vec<u8>]) -> Proof {
        let own = s.commit(&wire::head(&self.pool.sid, b), &[11; 32]).expect("cells");
        let cells = [&[own], &cells[1..]].concat();
        let bound = Block::new(self.g, self.pool, b, &cells).expect("sums").reveal_request();
        let seed = reveal(s, &bound, b"m").expect("a seed");
        let (mut block, request) = self.block(b, &cells, &[&[seed], &seeds[1..]].concat());
        let scores = s.score(&request, &[12; 32]).expect("scores");
        self.fill(&mut block, &scores);
        self.proof(s, &block, (b, block.call().expect("a pick")), [&request, &scores], 13)
    }
}

#[test]
fn two_proofs_on_one_block() {
    let (w, keys) = World::new();
    let (record, ready) = w.pool(&keys, 1, &Record::default()).expect("a pool");
    let (g, pool) = (w.group.clone(), ready[0].public());
    let (seed, tie) = (w.toss(&pool.sid, &record), read_four(&linked(&record)[..FOUR]).expect("a tie"));
    let public = Known { g: &g, pool: &pool, seed, tie };
    // On the old bytes and count of its start, signer 0 takes the recorded replies up to the end and holds the pool
    // again. Three such processes that also repeat their bytes up to Score stand for copies from before Prove.
    let again = || {
        let key = quick(207, 0, 1).1.swap_remove(0);
        let ready = w.pool(std::slice::from_ref(&key), 1, &record).expect("a pool").1;
        signers(&g, vec![key], ready).swap_remove(0)
    };
    let (mut copies, mut restarted) = ([again(), again(), again()], again());
    let mut d = Desk { signers: signers(&g, keys, ready), group: g.clone(), pool: pool.clone() };
    let (mut found, mut truth) = (Vec::new(), Vec::new());
    for b in 0..BLOCKS {
        let (committed, drew) = (d.commit(b), drawn(&d.signers[0], &g, &pool, b));
        let bound = Block::new(&g, &pool, b, &committed).expect("sums").reveal_request();
        let seeds = d.all(|s| reveal(s, &bound, b"m")).expect("seeds");
        let ((mut block, request), mut other) =
            (public.block(b, &committed, &seeds), public.block(b, &committed, &seeds).0);
        let scores = d.score(&mut block, &request);
        let Some(k) = block.call() else { continue };
        public.fill(&mut other, &scores[0]);
        for s in copies.iter_mut() {
            s.commit(&request[..HEAD], &[7; 32]).expect("the same reply");
            reveal(s, &bound, b"m").expect("a seed");
            s.score(&request, &[8; 32]).expect("scores");
        }
        let proof = |s, block, k, bytes| public.proof(s, block, (b, k), [&request, &scores[0]], bytes);
        let [one, two, three] = &mut copies;
        found.push([
            proof(&mut d.signers[0], &block, k, 9),
            proof(one, &block, k, 10),
            proof(two, &other, 1 - k, 9),
            public.replayed(&mut restarted, b, &committed, &seeds),
            proof(three, &block, k, 9),
        ]);
        truth.push([drew[k].clone(), drew[1 - k].clone()]);
    }
    let all = found.len();
    assert!(all > 4, "most blocks are called");
    let play = |name: &str, shows: &dyn Fn(usize) -> bool, expected: usize| {
        let line = |count: usize| format!("shell, radius and direction in {count} of {all} blocks");
        report(name, &line((0..all).filter(|&x| shows(x)).count()), &line(expected));
    };
    let seen = |x: usize, a: usize, y: usize, b: usize| {
        latent(&found[x][a], &found[x][a].seen.and(&found[y][b].seen))
    };
    let pair = |x: usize, a: usize, b: usize, want: usize| seen(x, a, x, b).as_ref() == Some(&truth[x][want]);
    play("a copy proves the called attempt on other bytes", &|x| pair(x, 0, 1, 0), all);
    play(
        "a copy proves the other attempt, for both attempts",
        &|x| pair(x, 0, 2, 0) && pair(x, 2, 0, 1),
        all,
    );
    play("a replayed start, with new bytes at each later call", &|x| pair(x, 0, 3, 0), all);
    play("a copy repeats request and bytes", &|x| seen(x, 0, x, 4).is_some(), 0);
    play("one proof", &|x| latent(&found[x][0], &found[x][0].seen).is_some(), 0);
    let alone =
        |x: usize| radius(&found[x][0], &found[x][0].seen.merged()) == Some((truth[x][0].0, truth[x][0].1));
    let outcome = format!("shell and radius in {} of {all} blocks", (0..all).filter(|&x| alone(x)).count());
    report(
        "one proof, read as if a row had one random value",
        &outcome,
        &format!("shell and radius in 0 of {all} blocks"),
    );
    play("proofs on two blocks", &|x| seen(x, 0, (x + 1) % all, 0).is_some(), 0);
}

/// The sums of z g* and of g g* at the roots over some simulated releases, where z is the sum of all responses and g
/// is the latent of signer 0 as the rounded radius and direction give it, or another latent if blind.
fn regressed(g: &Group, keys: &[Key], part: u64, count: usize, blind: bool) -> (Vec<[C; 128]>, [f64; 128]) {
    let mut d = Draw::new("attacks-glaze/latents", &[&part.to_le_bytes()]);
    let (turn, round) = (rotation::expand(&[5; 64], 0, 0), nonce::Rounder::new());
    let (mut top, mut bottom) = (vec![[C::default(); 128]; 7], [0.0; 128]);
    for _ in 0..count {
        let (mut c_tilde, mut z, mut known) = ([0; 64], vec![[0i64; 256]; 7], Vec::new());
        d.fill(&mut c_tilde);
        let c = wire::challenge(g, &c_tilde);
        for key in keys {
            let (fixed, by) = (latent::fix(&mut d), [d.below(32) as usize, d.below(32) as usize]);
            let l = latent::draw(&mut d, &fixed, &Toss { shift: by[0], shift2: by[1] }, &turn);
            let cell = g.follows.score.cell;
            let y = nonce::build(&mut d, &g.samplers, &round, &g.public, cell, &key.tested, &l.g[..256]);
            for j in 0..7 {
                let cs = glaze::ring::mul_sparse(&c, &key.share[j]);
                (0..256).for_each(|i| z[j][i] += y.y[j][i] + cs[i]);
            }
            known.push((fixed.a.clone(), (l.rho + (1 << 53)) >> 54));
        }
        let (a, radius) = &known[0];
        let a = if blind { latent::fix(&mut d).a.clone() } else { a.clone() };
        let turned = turn.apply(&a.iter().map(|&x| i128::from(x) << 68).collect::<Vec<i128>>());
        let h = at_roots(&std::array::from_fn(|i| turned[i] as f64 * *radius as f64 / 2f64.powi(90)));
        for j in 0..7 {
            let v = ints_at_roots(&z[j]);
            (0..128).for_each(|k| top[j][k] = top[j][k] + v[k] * h[k].conj());
        }
        (0..128).for_each(|k| bottom[k] += h[k].norm2());
    }
    (top, bottom)
}

/// From the leak to the share, at N = T. The centre of a nonce is (1 + t) x g / kappa for the share x, so a coordinator
/// that knows kappa and the latents of signer 0 regresses the sums of responses on g. Here it is given kappa, radius
/// and direction, which the plays above read from proofs. Nonces come from the crate's program at all five signers,
/// under one rotation and on challenges with no steering or test. Pool, proofs and joint test do not run; the test
/// reads no value of a nonce beside its latent.
fn known_latents(plays: &[(&str, usize, bool, &str)]) {
    let (g, keys) = quick(207, 0, 1);
    let (n, kappa) = (g.follows.numbers, keys[0].kappa());
    let (scale, t) = (6.0 * 2f64.powi(21) / (n.m0 as f64 * LN_2), LN_2 * n.m1 as f64 / (3.0 * 2f64.powi(16)));
    let whole = |i: usize| {
        if i < 128 {
            kappa[i]
        } else if i == 128 {
            0
        } else {
            -kappa[256 - i]
        }
    };
    let kappa = at_roots(&std::array::from_fn(|i| f64::from(whole(i)) / (scale * (1.0 + t))));
    let zeros = keys[0].share[..7].as_flattened().iter().filter(|&&x| x == 0).count();
    report("a guess of zero", &format!("{zeros} of 1792 coefficients"), "736 of 1792 coefficients");
    for &(play, count, blind, expected) in plays {
        let parts: Vec<_> = std::thread::scope(|scope| {
            let (g, keys) = (&g, &keys);
            let each = |p| scope.spawn(move || regressed(g, keys, p, count / 10, blind));
            let running: Vec<_> = (0..10).map(each).collect();
            running.into_iter().map(|x| x.join().expect("a part")).collect()
        });
        let (mut right, mut squares) = (0, 0.0);
        for j in 0..7 {
            let top = |k: usize| parts.iter().fold(C::default(), |sum, p| sum + p.0[j][k]);
            let bottom = |k: usize| parts.iter().map(|p| p.1[k]).sum::<f64>();
            let x = from_roots(&std::array::from_fn(|k| (top(k) * kappa[k]).scale(1.0 / bottom(k))));
            right += (0..256).filter(|&i| x[i].round() as i64 == keys[0].share[j][i]).count();
            squares += (0..256).map(|i| (x[i] - keys[0].share[j][i] as f64).powi(2)).sum::<f64>();
        }
        let outcome = format!("{right} of 1792 coefficients, mean squared error {:.3}", squares / 1792.0);
        report(&format!("{count} simulated releases on {play} latents of signer 0"), &outcome, expected);
    }
}

#[test]
#[ignore = "two minutes"]
fn known_latents_under_releases() {
    // A full pool of this row gives about 6,200 releases.
    known_latents(&[
        ("known", 1550, false, "1307 of 1792 coefficients, mean squared error 0.208"),
        ("known", 6200, false, "1753 of 1792 coefficients, mean squared error 0.050"),
        ("unknown", 1550, true, "651 of 1792 coefficients, mean squared error 1.198"),
    ]);
}
