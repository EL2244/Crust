//! The lengths of all messages of the lattice engine, of pools and blocks, and of proofs, pinned in
//! vectors/requests.txt. calc/security/resets-glaze-requests.py holds them against Tables 1 and 2 of
//! proofs/resets-glaze-requests.md. WRITE_VECTORS=1 writes the file anew.
//!
//! Sessions of the engine run on the first parties of a key at 8 of 8, with other chains and counts of attempts.
//! Pools and blocks run on dealt coins, moved so that each attempt passes.
#![cfg(feature = "engine")]

use attacks_glaze::honest;
use attacks_glaze::plain::{self, World, each};
use glaze::params::{ROWS_65_GROUPS, ROWS_87, Row};
use glaze_engine::{Pool, Request};
use glaze_proof::Params;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use moulin_mpc::session::Step;
use std::sync::Arc;

type Lines = Vec<(String, String)>;

fn list(lengths: impl Iterator<Item = usize>) -> String {
    lengths.map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

/// One session among m parties. A line holds the bytes that each sends, the common part of the reply and each private part.
fn engine(m: usize, chain: usize, per_block: usize, blocks: usize) -> Lines {
    let World { group, mut stores, seeds, .. } = World::dealt(8, Seeds::Fixed("attacks-glaze/requests"));
    let mut group = Arc::into_inner(group).expect("one owner");
    let parts = group.parts();
    (parts.row.t, parts.row.n, parts.row.signers, parts.row.chain, *parts.per_block) =
        (m, m, m, chain, per_block);
    stores.truncate(m);
    for key in stores.iter_mut() {
        key.set.truncate(m);
        key.pairs.truncate(m);
    }
    let request = Request::new(&group, &(0..m).collect::<Vec<_>>(), blocks);
    let mut crs = Crs::new();
    request.expand(&mut crs).expect("the pool fits the caps");
    let (mut coordinator, task) = Pool::<Lattice>::coordinator(&request).expect("a task");
    let start =
        |i: usize| Pool::<Lattice>::party(&crs, &stores[i], &request, &task, &seeds.get("engine", i, 0));
    let (mut parties, mut sent): (Vec<_>, Vec<_>) = (0..m).map(|i| start(i).expect("a start")).unzip();
    let (name, mut lines) = (format!("engine {m} {chain} {}", request.attempts()), Lines::new());
    loop {
        sent.iter().enumerate().for_each(|(i, x)| coordinator.take(i, x).expect("a message"));
        let turn = coordinator.close(&crs).expect("a round");
        let (common, private) = (turn.replies.common(0).len(), (0..m).map(|i| turn.replies.private(i).len()));
        let value = format!("{} {common} {}", list(sent.iter().map(Vec::len)), list(private));
        lines.push((format!("{name} round {}", lines.len()), value));
        let (crs, replies) = (&crs, &turn.replies);
        let steps: Vec<_> = std::thread::scope(|scope| {
            let step = |(i, p): (usize, _)| {
                scope.spawn(move || moulin_mpc::session::Party::round(p, crs, &replies.to(i)))
            };
            let runs: Vec<_> = parties.iter_mut().enumerate().map(step).collect();
            runs.into_iter().map(|run| run.join().expect("a step ends").expect("a step passes")).collect()
        });
        if let Some(id) = turn.done {
            assert!(steps.iter().all(|s| matches!(s, Step::Done(coins) if coins.pool() == id)));
            return lines;
        }
        let message = |s| if let Step::Send(x) = s { x } else { panic!("a message is due") };
        sent = steps.into_iter().map(message).collect();
    }
}

/// The counts n for which the 16 bits before the last n digests of a proof hold n, with 0 or 4 bits of padding.
fn nodes(proof: &[u8], digest: usize) -> String {
    let bit = |i: usize| usize::from(proof[i / 8] >> (i % 8) & 1);
    let before = |end: usize| (0..16).map(|i| bit(end - 16 + i) << i).sum::<usize>();
    list((100..300).filter(|n| [0, 4].iter().any(|pad| before(8 * (proof.len() - n * digest) - pad) == *n)))
}

/// A pool and all its blocks. A line holds the bytes of the request to place 0 and of each reply.
fn pool(format: &str, row: Row, proof: Params, blocks: usize) -> Lines {
    let seeds = Seeds::Fixed("attacks-glaze/requests");
    let deal = |s: u8| match row.n > row.t {
        true => honest::big_key(row, s, 4).ok(),
        false => glaze::dealer::any::deal_for(row, proof, &seeds.get("deal", 0, s.into())).ok(),
    };
    let (group, stores) = (1..9).find_map(deal).expect("a key passes its check");
    assert_eq!(*group.proof(), proof);
    let w = World { group, stores, set: (0..row.signers).collect(), seeds };
    let (id, mut coins) = w.coins(0, blocks);
    honest::into_window(&mut coins);
    let mut s = w.processes(&id, &coins);
    let name = format!("step {format} {} {} {} {blocks}", proof.lambda, row.signers, w.group.per_block());
    let line = |step: &str, request: usize, replies: &[Vec<u8>]| {
        (format!("{name} {step}"), format!("{request} {}", list(replies.iter().map(Vec::len))))
    };
    let p = w.pool(&mut s, &id, blocks, |_| 0).expect("a pool");
    let mut lines = vec![
        line("pool1", p.start.len(), &p.first),
        line("pool2", p.first.concat().len(), &p.secrets),
        line("pool3", p.secrets.concat().len(), &p.shares),
        line("pool4", p.links.len(), &p.checks),
        line("pool5", p.checks.concat().len(), &p.commits),
        line("pool6", p.commits.concat().len(), &p.openings),
        line("pool7", p.openings.concat().len(), &vec![Vec::new(); row.signers]),
    ];
    for b in 0..blocks {
        let block = w.scored(&mut s, &id, b, b"a message", |_| b as u64, |_| b as u64).expect("a block");
        let request = w.first_call(&block).expect("an attempt passes").2;
        let proofs = each(&mut s, |_, x| x.prove(&request)).expect("proofs");
        let responses =
            each(&mut s, |i, x| x.answer(&plain::answer(&request[..34], &proofs, i))).expect("responses");
        lines.push(line("commit", plain::head(&id, b).len(), &block.commits));
        lines.push(line("reveal", block.reveal.len(), &block.pads));
        lines.push(line("score", block.request.len(), &block.scores));
        lines.push(line("prove", request.len(), &proofs));
        let at = 6370 + proof.salt_bytes + 128 * glaze::tree::depth(blocks + blocks * w.group.per_block());
        for reply in &proofs {
            let named = u32::from_le_bytes(reply[at..at + 4].try_into().expect("4 bytes"));
            let (length, count) = (reply.len() - at - 4, nodes(&reply[at + 4..], proof.hash_bytes));
            lines.push((format!("proof {}", proof.lambda), format!("{named} {length} {count}")));
        }
        lines.push(line("answer", plain::answer(&request[..34], &proofs, 0).len(), &responses));
    }
    lines
}

#[test]
fn lengths() {
    let head = "Lengths in bytes. engine: signers, chain, attempts. step: format, level, signers, attempts a block, \
                blocks. proof: level = named length, true length, nodes.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/requests.txt"), head);
    let (low, high, eight) =
        (Params::level192(), Params::level228(), glaze::params::row(8, 8).expect("a row"));
    let mut lines = Lines::new();
    for (m, chain, per_block, blocks) in
        [(2, 9, 3, 2), (3, 13, 12, 1), (5, 22, 7, 3), (3, 22, 8, 100), (8, 13, 12, 6)]
    {
        lines.extend(engine(m, chain, per_block, blocks));
    }
    lines.extend(pool("65", Row { per_block: 2, ..eight }, low, 3));
    lines.extend(pool("65", eight, low, 1));
    lines.extend(pool("65", Row { per_block: 2, ..eight }, high, 2));
    lines.extend(pool("65w", ROWS_65_GROUPS[2], low, 2));
    lines.extend(pool("87", ROWS_87[0], low, 3));
    lines.extend(pool("87", ROWS_87[0], high, 4));
    lines.iter().for_each(|(name, value)| v.text(name, value));
    v.finish();
}
