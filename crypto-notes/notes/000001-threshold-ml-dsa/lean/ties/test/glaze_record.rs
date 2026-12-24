//! Writes three runs of the crate glaze, call by call, for GlazeRun.lean. glaze-run.sh copies it into the tests of the crate
//! for one run.
#[allow(dead_code)]
mod common;
use glaze::draw::Draw;
use glaze::params::{self, Format, Row};
use glaze::rotation::Rotation;
use glaze::session::{self, step, Abort, Group, Key, Signer};
use glaze::{fips, latent, nonce, steer, tables};
use glaze_proof::{Fp, Params, Pre, Statement};
use std::fmt::Write;
use std::sync::Arc;

fn line(out: &mut String, name: &str, bytes: impl IntoIterator<Item = u8>) {
    let hex: String = bytes.into_iter().map(|b| format!("{b:02x}")).collect();
    writeln!(out, "{name} = {hex}").unwrap();
}
fn words(x: impl IntoIterator<Item = i64>) -> Vec<u8> {
    x.into_iter().flat_map(i64::to_le_bytes).collect()
}
fn wide(x: &[i128]) -> Vec<u8> {
    x.iter().flat_map(|v| v.to_le_bytes()).collect()
}
fn elements(x: &[Fp]) -> Vec<u8> {
    words(x.iter().map(|v| v.to_u64() as i64))
}
fn strings(x: &[Vec<u8>]) -> Vec<u8> {
    x.iter().flat_map(|s| [&(s.len() as u32).to_le_bytes()[..], s].concat()).collect()
}
fn refs(x: &[Vec<u8>]) -> Vec<&[u8]> {
    x.iter().map(|s| &s[..]).collect()
}
fn two(x: usize) -> [u8; 2] {
    (x as u16).to_le_bytes()
}
fn seed(name: &str, run: u8, i: usize, b: usize) -> [u8; 32] {
    Draw::new("record/seed", &[name.as_bytes(), &[run, i as u8, b as u8]]).key()
}
fn digest(label: &str, parts: &[&[u8]]) -> [u8; 64] {
    let mut out = [0; 64];
    Draw::new(label, parts).fill(&mut out);
    out
}
fn before(x: &Pre) -> Vec<u8> {
    let small = x.a.iter().chain(&x.kappa).map(|&v| v as i64).chain([x.index as i64, x.index_top as i64]);
    [words(small), elements(&[x.e]), elements(&x.mu)].concat()
}
fn input(s: &Statement) -> Vec<u8> {
    let small = s.challenge.iter().map(|&v| v as i64).chain(s.rotation.iter().map(|&v| v as i64));
    let ends = s.low.iter().chain(s.high).map(|&v| v as i64);
    let numbers = [s.attempt, s.shifts[0] as u64, s.shifts[1] as u64, s.b_scaled, s.multiplier].map(|v| v as i64);
    let field = [&s.link_challenge[..], &[s.sent], &s.links, &[s.half_b2], s.opened].concat();
    [s.party, s.content, s.block_context, s.block, &words(small.chain(ends).chain(numbers)), &elements(&field)].concat()
}

/// The signers, and the record of each and of the coordinator.
struct Run {
    signers: Vec<Signer>,
    parties: Vec<String>,
    coordinator: String,
}

impl Run {
    /// One call on party i: its kind, the request, the seed or the approved message, and the result.
    fn call(&mut self, i: usize, kind: u8, msg: &[u8], more: &[u8]) -> Result<Vec<u8>, Abort> {
        let (s, seed) = (&mut self.signers[i], <&[u8; 32]>::try_from(more).unwrap_or(&[0; 32]));
        let r = match kind {
            1 => s.pool_start(msg, seed),
            2 => s.pool_echo(msg),
            3 => s.pool_toss(msg),
            4 => s.pool_link(msg),
            5 => s.pool_check(msg, seed),
            6 => s.pool_settle(msg),
            7 => s.pool_ready(msg).map(|()| Vec::new()),
            8 => s.commit(msg, seed),
            9 => s.reveal(msg, more),
            10 => s.score(msg, seed),
            11 => s.prove(msg),
            12 => s.answer(msg),
            _ => s.retire(msg[0] as usize).map(|()| Vec::new()),
        };
        let result = match &r {
            Ok(reply) => [&[0][..], reply].concat(),
            Err(Abort::Malformed) => vec![1],
            Err(Abort::Coordinator) => vec![2],
            Err(Abort::Party(j)) => vec![3, *j as u8],
            Err(Abort::Nobody) => vec![4],
            Err(Abort::Key) => vec![5],
        };
        let out = &mut self.parties[i];
        line(out, "kind", [kind]);
        line(out, "request", msg.to_vec());
        line(out, "more", more.to_vec());
        line(out, "result", result);
        r
    }
    fn refused(&mut self, i: usize, kind: u8, msg: &[u8], more: &[u8], why: Abort) {
        assert_eq!(self.call(i, kind, msg, more), Err(why), "party {i}, kind {kind}");
    }
    fn all(&mut self, kind: u8, msg: &[u8], more: impl Fn(usize) -> Vec<u8>) -> Vec<Vec<u8>> {
        (0..self.signers.len()).map(|i| self.call(i, kind, msg, &more(i)).expect("an honest step")).collect()
    }
    /// An answer of the prover, under a digest of its arguments.
    fn table(&mut self, i: usize, arguments: &[&[u8]], value: Vec<u8>) {
        line(&mut self.parties[i], "asked", Draw::new("record/asked", arguments).key());
        line(&mut self.parties[i], "answer", value);
    }
}

fn group_lines(g: &Group) -> String {
    let (mut out, r, p) = (String::new(), g.row(), g.proof());
    let sizes = [r.t, r.n, r.signers, r.chain, r.cell_bits as usize, r.per_block, g.per_block()].map(|v| v as i64);
    let sizes = sizes.into_iter().chain([r.number as i64, r.dev0, r.bar]);
    let format = (r.format == Format::MlDsa87) as i64;
    line(&mut out, "row", words([format, r.widths[0], r.widths[1], r.dev1, r.dev2, r.b, r.level].into_iter().chain(sizes)));
    line(&mut out, "level", [p.lambda as usize, p.hash_bytes, p.salt_bytes, p.lp, p.rho, p.queries, p.eta].map(|x| x as u8));
    line(&mut out, "rho", g.public().rho);
    line(&mut out, "t1", words(g.public().t1.iter().flatten().map(|&v| v as i64)));
    line(&mut out, "t0", words(g.public().t0.iter().flatten().copied()));
    line(&mut out, "pk", g.public().pk.clone());
    line(&mut out, "group", session::group_digest(g));
    if let Some(name) = g.name() {
        line(&mut out, "file", common::REDUCED.to_vec());
        line(&mut out, "name", name);
    }
    out
}

fn key_lines(g: &Group, k: &Key) -> String {
    let (mut out, t) = (String::new(), &k.tested);
    let (v, (kappa, gamma)) = (t.variances, glaze::key::design(g.row(), g.derived(), &t.rest).unwrap());
    assert_eq!(kappa, t.kappa);
    let numbers = [k.id as i64, k.scale, t.rest.scale, v[0].0, v[0].1, v[1].0, v[1].1, t.bound.0, t.bound.1, t.l as i64, t.wide.0, t.wide.1];
    line(&mut out, "numbers", words(numbers));
    line(&mut out, "share", words(k.share.iter().flatten().copied()));
    line(&mut out, "rest", words(t.rest.x.iter().flatten().copied()));
    line(&mut out, "kappa", words(t.kappa));
    line(&mut out, "inverse", wide(&t.inverse));
    line(&mut out, "phi", wide(&t.phi));
    line(&mut out, "pairs", k.pairs.concat());
    line(&mut out, "gamma", wide(&gamma));
    out
}

const BLOCKS: usize = 3;

/// A pool of three blocks. The first signs, the second meets changed replies, and the third false requests. It gives none
/// if the first block gives no signature.
fn record(g: &Arc<Group>, keys: Vec<Key>, run: u8) -> Option<Vec<String>> {
    let (t, kb, p) = (g.row().signers, g.per_block(), *g.proof());
    let head = group_lines(g);
    let parties = keys.iter().map(|k| head.clone() + &key_lines(g, k)).collect();
    let signers = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
    let mut r = Run { signers, parties, coordinator: head };
    let (set, id): (Vec<usize>, _) = ((0..t).collect(), seed("pool id", run, 0, 0));
    let mut dealt = common::deal_coins(&seed("coins", run, 0, 0), g, BLOCKS * kb);
    common::into_window(&mut dealt);
    line(&mut r.coordinator, "pool", id);
    let start = [&id[..], &two(t), &set.iter().flat_map(|&i| two(i)).collect::<Vec<_>>(), &two(BLOCKS)].concat();
    // What each party fixes in Pool1, drawn again here for the table of the prover.
    let (mut fixed, mut block_seeds, mut pres, mut leaves, mut commits) = (vec![], vec![], vec![], vec![], vec![]);
    for i in 0..t {
        let shares = dealt.shares[i].iter().flat_map(|c| [&[c.e][..], &c.mu, &c.key, &c.macs.concat()].concat());
        line(&mut r.parties[i], "pool", id);
        line(&mut r.parties[i], "far", words([dealt.chain as i64, dealt.far as i64]));
        line(&mut r.parties[i], "coins", elements(&shares.collect::<Vec<_>>()));
        let started = session::hedge(r.signers[i].key(), step::START, &start, &seed("pool", run, i, 0)).key();
        let mut d = Draw::new("glaze/pool", &[&started, &id, &two(i)]);
        let own: Vec<_> = (0..BLOCKS * kb).map(|_| latent::fix(&mut d)).collect();
        let seeds: Vec<_> = (0..BLOCKS).map(|_| d.key()).collect();
        let kappa: [i32; 128] = core::array::from_fn(|j| r.signers[i].key().tested.kappa[j] as i32);
        let context = |b| [&id[..], &two(i), &two(b)].concat();
        let digests: Vec<_> = (0..BLOCKS).map(|b| glaze_proof::block_commit(&p, &context(b), &seeds[b], &kappa).unwrap()).collect();
        for b in 0..BLOCKS {
            r.table(i, &[&context(b), &seeds[b], &words(kappa.map(i64::from))], digests[b].to_vec());
        }
        let (mut xs, mut values) = (vec![], vec![]);
        for (k, f) in own.iter().enumerate() {
            let c = &dealt.shares[i][k];
            let a = core::array::from_fn(|j| f.a[j] as i32);
            let x = Pre { a, kappa, index: f.j as u8, index_top: f.j2 as u8, e: c.e, mu: c.mu };
            let v = glaze_proof::leaf(&p, &context(k / kb), &seeds[k / kb], &x).unwrap();
            r.table(i, &[&context(k / kb), &seeds[k / kb], &before(&x)], elements(&v));
            xs.push(x);
            values.push(v);
        }
        fixed.push(own);
        block_seeds.push(seeds);
        pres.push(xs);
        leaves.push(values);
        commits.push(digests);
    }
    let none = |_| Vec::new();
    r.refused(0, 1, &start, &seed("pool", run, 0, 0), Abort::Coordinator);
    for i in 0..t {
        line(&mut r.parties[i], "kind", [0]);
        r.signers[i].take_coins(dealt.coins(id, &set, i));
    }
    r.refused(1, 1, &start[1..], &seed("pool", run, 1, 0), Abort::Malformed);
    let first = r.all(1, &start, |i| seed("pool", run, i, 0).to_vec());
    r.refused(0, 3, &[0; 32], &[], Abort::Coordinator);
    let secrets = r.all(2, &first.concat(), none);
    let mut wrong = secrets.concat();
    wrong[40] ^= 1;
    r.refused(0, 3, &wrong, &[], Abort::Party(1));
    r.refused(1, 3, &wrong, &[], Abort::Coordinator);
    let shares = r.all(3, &secrets.concat(), none);
    let links = session::sum_links(BLOCKS * kb, &refs(&shares)).unwrap();
    line(&mut r.coordinator, "shares", strings(&shares));
    line(&mut r.coordinator, "links", links.clone());
    let checks = r.all(4, &links, none);
    let promises = r.all(5, &checks.concat(), |i| seed("check", run, i, 0).to_vec());
    let openings = r.all(6, &promises.concat(), none);
    r.refused(2, 8, &[&id[..], &two(0)].concat(), &seed("commit", run, 2, 0), Abort::Coordinator);
    r.all(7, &openings.concat(), none);
    let mut parts: Vec<&[u8]> = vec![&g.public().tr];
    let name = g.name();
    parts.extend(name.iter().map(|x| &x[..]));
    parts.push(&id);
    let names: Vec<_> = set.iter().map(|&i| two(i)).collect();
    for i in 0..t {
        parts.extend([&names[i][..], &first[i][..64], &first[i][64..128], &secrets[i]]);
    }
    let toss = digest("glaze/toss", &parts);
    let mut d = Draw::new("glaze/link", &[&toss]);
    let lambda: [Fp; 4] = core::array::from_fn(|_| Fp::new(d.below(params::P)));
    let message = b"a message";
    for b in 0..BLOCKS {
        let (name, k) = ([&id[..], &two(b)].concat(), b % kb);
        let committed = r.all(8, &name, |i| seed("commit", run, i, b).to_vec());
        let padded: Vec<_> = committed.iter().map(|c| c[64..].to_vec()).collect();
        let sums = session::sum_cells(g, &refs(&padded)).unwrap();
        let cms: Vec<_> = committed.iter().flat_map(|c| c[..64].to_vec()).collect();
        let reveal = [&name[..], &(message.len() as u32).to_le_bytes(), message, &cms, &sums].concat();
        r.refused(3, 9, &reveal, b"A message", Abort::Coordinator);
        let pads = r.all(9, &reveal, |_| message.to_vec());
        let scores = r.all(10, &[&name[..], &pads.concat()].concat(), |i| seed("score", run, i, b).to_vec());
        let listed: Vec<u8> = scores.iter().flat_map(|s| s[6 * k..6 * k + 6].to_vec()).collect();
        let sent: Vec<Fp> = listed.chunks(6).map(|s| Fp::new(s.iter().rev().fold(0, |x, &y| 256 * x + y as u64))).collect();
        let seeds: Vec<[u8; 32]> = pads.iter().map(|x| x[..].try_into().unwrap()).collect();
        let opened = session::open_sums(g, &id, &set, b, &sums, &seeds).unwrap();
        let pick = steer::steer(g.steering(), &fips::mu(g.public(), message), &opened[k], t)?;
        assert!(session::in_window(g, &sent));
        let out = &mut r.coordinator;
        line(out, "padded", strings(&padded));
        line(out, "sums", sums);
        line(out, "pads", pads.concat());
        line(out, "cells", words(opened.iter().flatten().flatten().map(|&v| v as i64)));
        line(out, "message", message.to_vec());
        let w1 = pick.w1.iter().flatten().map(|&v| v as i64);
        line(out, "pick", [words([pick.offset.0 as i64, pick.offset.1 as i64].into_iter().chain(w1).chain(pick.c)), pick.c_tilde.to_vec()].concat());
        line(out, "sent", elements(&sent));
        let prove = [&name[..], &two(k), &listed].concat();
        if b == 2 {
            let mut false_score = prove.clone();
            false_score[36] ^= 1;
            r.refused(0, 11, &false_score, &seed("prove", run, 0, b), Abort::Coordinator);
            r.refused(0, 11, &prove, &seed("prove", run, 0, b), Abort::Coordinator);
            false_score[40] ^= 0x40;
            false_score[41] ^= 4;
            r.refused(1, 11, &false_score, &seed("prove", run, 1, b), Abort::Coordinator);
            r.call(2, 13, &[b as u8], &[]).unwrap();
            r.refused(2, 11, &prove, &seed("prove", run, 2, b), Abort::Coordinator);
            break;
        }
        let mut proofs = vec![];
        for i in 0..t {
            // The radius and the statement, drawn again here for the table of the prover.
            let (gk, s) = (b * kb + k, seed("prove", run, i, b));
            let hedged = |step, request: &[u8], fresh: &[u8; 32]| session::hedge(r.signers[i].key(), step, request, fresh).key();
            let (committed, proved) = (hedged(step::COMMIT, &name, &seed("commit", run, i, b)), hedged(step::PROVE, &prove[..36], &[0; 32]));
            let mut d = Draw::new("glaze/commit", &[&committed, &id, &two(i), &two(b)]);
            d.key();
            let (mut rho, mut shifts) = (0, [0; 2]);
            for j in b * kb..=gk {
                let mut e = Draw::new("glaze/toss-out", &[&toss, &(i as u64).to_le_bytes(), &(j as u64).to_le_bytes()]);
                shifts = [e.below(32) as u8, e.below(32) as u8];
                let turn = latent::Toss { shift: shifts[0] as usize, shift2: shifts[1] as usize };
                let x = latent::draw(&mut d, &fixed[i][j], &turn, &Rotation::expand(&toss, i, j));
                nonce::build(&mut d, g.samplers(), g.public(), &r.signers[i].key().tested, &x.g[..256]);
                rho = x.rho;
            }
            let radius = ((rho + (1 << 53)) >> 54) as u32;
            let mut content = vec![&id[..], &toss, &name[32..]];
            content.extend(names.iter().map(|x| &x[..]));
            let mu = fips::mu(g.public(), message);
            content.push(&mu);
            content.extend(cms.chunks(64));
            content.push(&reveal[38 + message.len() + cms.len()..]);
            let x = &pres[i][gk];
            let st = Statement {
                party: &two(i),
                content: &digest("glaze/content", &content),
                attempt: gk as u64,
                challenge: &pick.c.map(|v| v as i8),
                rotation: &Rotation::expand(&toss, i, gk).rounded(),
                shifts,
                low: &tables::LOW,
                high: &tables::HIGH,
                link_challenge: lambda,
                sent: sent[i],
                links: core::array::from_fn(|j| x.mu[j] + lambda[j] * x.e),
                b_scaled: g.derived().b as u64,
                half_b2: Fp::from_i64(g.derived().half_b2_units),
                multiplier: g.derived().m0 as u64,
                block_context: &[&id[..], &two(i), &two(b)].concat(),
                block: &commits[i][b],
                opened: &leaves[i][gk],
            };
            let proof = glaze_proof::prove(&p, &st, x, radius, &block_seeds[i][b], &proved).unwrap();
            r.table(i, &[&input(&st), &before(x), &radius.to_le_bytes(), &block_seeds[i][b], &proved], proof.clone());
            let reply = r.call(i, 11, &prove, &s).unwrap();
            assert!(reply.ends_with(&proof));
            proofs.push(reply);
        }
        let answer = |proofs: &[Vec<u8>], i: usize| [name.clone(), strings(&[&proofs[..i], &proofs[i + 1..]].concat())].concat();
        if b == 0 {
            let responses: Vec<_> = (0..t).map(|i| r.call(i, 12, &answer(&proofs, i), &[]).unwrap()).collect();
            r.refused(0, 12, &answer(&proofs, 0), &[], Abort::Coordinator);
            let signature = session::combine(g, &pick, &refs(&responses))?;
            harness::stock::assert_verifies(&g.public().pk, &[], message, &signature);
            line(&mut r.coordinator, "responses", strings(&responses));
            line(&mut r.coordinator, "signature", signature);
        } else {
            let changed = |at: usize| {
                let mut other = proofs.clone();
                let n = other[0].len();
                other[0][at % n] ^= 1;
                other
            };
            r.refused(0, 11, &prove, &seed("prove", run, 0, b), Abort::Coordinator);
            r.refused(1, 12, &answer(&changed(proofs[0].len() - 1), 1), &[], Abort::Party(0));
            r.refused(1, 12, &answer(&proofs, 1), &[], Abort::Coordinator);
            r.refused(2, 12, &answer(&changed(3), 2), &[], Abort::Nobody);
            r.refused(3, 12, &answer(&changed(6400), 3), &[], Abort::Party(0));
            r.refused(4, 12, &answer(&proofs, 4)[..500], &[], Abort::Malformed);
        }
    }
    for out in r.parties.iter_mut() {
        line(out, "kind", [255]);
    }
    r.parties.push(r.coordinator);
    Some(r.parties)
}

#[test]
fn record_runs() {
    let folder = std::env::var("GLAZE_RECORD").unwrap();
    let short = |row: Row| Row { per_block: 2, ..row };
    let rows = [short(params::row(5, 7).unwrap()), short(params::ROWS_87[0])];
    for row in rows {
        let deal = |s: u8| match row.format {
            Format::MlDsa65 => common::big_key(row, s, 4).ok(),
            Format::MlDsa87 => glaze::dealer::any::deal_for(row, Params::level228(), &[s; 32]).ok(),
        };
        let files = (40..80).find_map(|s| deal(s).and_then(|(g, keys)| record(&g, keys, s))).expect("a run that signs");
        for (i, text) in files.iter().enumerate() {
            std::fs::write(format!("{folder}/{}-{i}.txt", row.format.name()), text).unwrap();
        }
    }
    // Row 1 of the centred specification, with a kept pass for the file.
    let centred = |s: u8| {
        let key = common::Listed::deal(&[1], s, 4).ok()?.under_reduced();
        let mut g = key.group(1, Some((common::REDUCED, key.assumed(1, common::REDUCED)))).ok()?;
        *g.parts().per_block = 2;
        record(&Arc::new(g), key.keys(1), s)
    };
    for (i, text) in (0..40).find_map(centred).expect("a run that signs").iter().enumerate() {
        std::fs::write(format!("{folder}/centred-{i}.txt"), text).unwrap();
    }
}
