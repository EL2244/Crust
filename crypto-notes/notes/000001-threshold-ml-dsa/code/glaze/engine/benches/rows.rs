//! Rows of the engine's session for a pool: bytes, rounds and time, with the expansion of the reference string at each
//! party. Glaze's own steps of the pool stand in its rows and not here. The stock verifiers
//! check one signature on the first pool. Keys are dealt.
//!
//! A full run measures two pools, of one and of two full layouts (every group of ciphertexts as full as the blocks
//! allow), so that an attempt's bytes and time are the difference over the added attempts, and the fixed part is what
//! the first pool costs beyond its attempts, both on the totals of the busiest party. Quick runs one small pool.
//!
//!     cargo bench -p glaze-engine --bench rows [-- quick | T-of-N ...]
//!
//! The word row=FORMAT:T:N:SIGNERS (such as row=87:13:19:13) measures instead the pool of a row of glaze's params, on a
//! key dealt to its signers with the row's chain and blocks; the engine's work depends on the signers, the chain and
//! the attempts, not on the key. With as=NUMBER it takes chain and blocks from a centred row. The cells of 13, 17, 18,
//! 19 and 25 signers run the stored rows of this kind, and only when named.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use glaze::dealer;
use glaze::session::{Group, Key, Signer};
use harness::meter::{Meter, Phase, Tally};
use harness::seed::Seeds;
use harness::{Row, Setting, bench};
use moulin_mpc::engine::Lattice;
use moulin_mpc::layout::SLOTS;
use std::sync::Arc;

const DESIGN: &str = "glaze-engine";

/// A key that stands in for a named row's key, since the pool's cost does not depend on it. In such a row a rest is
/// a part of a share, so each signer holds a whole piece and tests half of it. One absent party gives the scale 2.
fn stand_in(row: glaze::params::Row, seed: &[u8; 32]) -> Option<(Arc<Group>, Vec<Key>)> {
    let (proof, wide) = (glaze_proof::Params::level192(), glaze::params::Row { b: 2 * row.b, ..row });
    let (group, keys) = dealer::any::deal_for(wide, proof, seed).ok()?;
    let row = glaze::params::Row { n: row.n + 1, ..row };
    let (derived, mut keys, mut group) = (glaze::params::derive(&row), keys, Arc::into_inner(group)?);
    for k in &mut keys {
        let half = glaze::key::Rest { x: k.share.clone(), scale: 2 };
        k.tested = glaze::key::test(&row, &derived, half).ok()?;
        (k.share, k.scale) = (k.share.iter().map(|p| p.map(|x| 2 * x)).collect(), 2);
        k.pairs.push([0; 32]);
    }
    let parts = group.parts();
    (*parts.row, *parts.derived) = (row, derived);
    Some((Arc::new(group), keys))
}

/// The session of the lattice engine for one pool of the given blocks. With sign, glaze's rounds of the pool and one
/// signature follow, which are not counted.
fn pool(
    row: Option<glaze::params::Row>,
    t: usize,
    blocks: usize,
    seeds: Seeds,
    sign: bool,
) -> (Tally, usize) {
    let (group, keys) = match row {
        None => common::deal(t, seeds).expect("a key"),
        Some(r) => (0..8).find_map(|s| stand_in(r, &seeds.get("deal", 0, s))).expect("a key"),
    };
    let request = common::request(&group, blocks);
    // An honest session ends early by chance, and the rows are those of one that reaches its end.
    let session = |number| {
        let mut meter = Meter::new(t).with_long_steps();
        meter.begin(Phase::Offline);
        let crs = common::expanded(&mut meter, &request).expect("within the caps");
        let made = common::coins::<Lattice>(&mut meter, &crs, &keys, &request, seeds, number);
        Some((made.ok()?, meter))
    };
    let ((id, coins), mut meter) = (0..3).find_map(session).expect("the engine's coins");
    let tally = meter.of(Phase::Offline).clone();
    if sign {
        let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
        let set = request.set().to_vec();
        for (place, c) in coins.into_iter().enumerate() {
            signers[set[place]].take_coins(c);
        }
        let pre = common::glaze_run::pool_rounds(&mut meter, &mut signers, &set, id, blocks, seeds, 0)
            .expect("the MAC check");
        let (mut next, msg) = (0, b"a message".to_vec());
        let sig =
            common::glaze_run::sign(&mut meter, &group, &mut signers, &set, &pre, &mut next, &msg, seeds, 0)
                .expect("signed");
        meter.signed_stock(&group.public().pk, &[], &msg, &sig);
    }
    (tally, request.attempts())
}

/// The greatest of a count over the parties.
fn busiest(each: &[f64]) -> f64 {
    each.iter().copied().fold(0.0, f64::max)
}

/// A row of glaze's params, made T of T on its signers: format, T, N and signers, with the key's widths of Rime-87 on
/// ML-DSA-87 and of Glaze on ML-DSA-65, and cells of 11 bits. It takes chain and blocks from a centred row, if one is
/// named.
fn on_signers(parts: [usize; 4], like: Option<u8>) -> glaze::params::Row {
    use glaze::params;
    let (format, widths) = match parts[0] {
        87 => (params::Format::MlDsa87, params::WIDTHS_RIME_87),
        _ => (params::Format::MlDsa65, params::WIDTHS_65),
    };
    let row =
        params::find(format, parts[1], parts[2], parts[3], widths, 11).expect("a row of glaze's params");
    let like = like.map(|x| glaze::list::row(x).expect("a centred row"));
    let (chain, per_block) = like.map_or((row.chain, row.per_block), |r| (r.chain, r.per_block));
    params::Row { t: row.signers, n: row.signers, chain, per_block, ..row }
}

/// The stored rows on such params, which run when their cell is named.
const STORED: [([usize; 4], Option<u8>); 9] = [
    ([87, 13, 19, 13], None),
    ([87, 13, 19, 13], Some(25)),
    ([87, 17, 25, 17], None),
    ([87, 17, 25, 17], Some(26)),
    ([65, 17, 25, 18], None),
    ([87, 13, 19, 19], None),
    ([65, 17, 25, 25], None),
    ([65, 17, 25, 25], Some(16)),
    ([87, 17, 25, 25], None),
];

/// The pools to measure: the row of the words row= and as=, or the named cells.
fn runs() -> Vec<(usize, usize, Option<glaze::params::Row>)> {
    let word = |name: &str| std::env::args().find_map(|a| a.strip_prefix(name).map(String::from));
    if let Some(text) = word("row=") {
        let parts: Vec<usize> = text.split(':').map(|x| x.parse().expect("numbers")).collect();
        let like = word("as=").map(|x| x.parse().expect("a row's number"));
        let row = on_signers(parts.try_into().expect("four numbers"), like);
        return vec![(row.t, row.n, Some(row))];
    }
    let plain = bench::cells(&[(8, 8), (12, 12), (16, 16), (20, 20)]).into_iter().map(|(t, n)| (t, n, None));
    let named = |s: usize| std::env::args().any(|a| a == format!("{s}-of-{s}"));
    let more = STORED.iter().filter(|r| named(r.0[3])).map(|r| (r.0[3], r.0[3], Some(on_signers(r.0, r.1))));
    plain.chain(more).collect()
}

fn main() {
    let quick = bench::quick();
    for (t, n, named) in runs() {
        let row = named.or(glaze::params::row(t, n)).expect("a row");
        let (per_block, chain) = (row.per_block, row.chain);
        let seeds = Seeds::Run(0);
        let setting = |attempts| {
            let plain = Setting::new(t, n, t - 1).with("attempts", attempts).with("chain", chain);
            let format = if row.format == glaze::params::Format::MlDsa87 { 87 } else { 65 };
            if named.is_some() { plain.with("format", format).with("block", per_block) } else { plain }
        };
        if quick {
            // Six blocks, so that a quick run signs whatever the fixed seeds draw.
            let (tally, attempts) = pool(named, t, 6, seeds, true);
            let setting = setting(attempts);
            let sent: Vec<f64> = tally.sent.iter().map(|&x| x as f64).collect();
            let got: Vec<f64> = tally.received.iter().map(|&x| x as f64).collect();
            Row::exact(DESIGN, &setting, "bytes-pool", busiest(&sent) as usize, "B").print();
            Row::exact(DESIGN, &setting, "in-bytes-pool", busiest(&got) as usize, "B").print();
            Row::exact(DESIGN, &setting, "rounds-pool", tally.rounds as usize, "count").print();
            continue;
        }
        // One full layout: the most blocks whose attempts fill no more than its groups.
        let blocks = SLOTS / per_block;
        let (one, a1) = pool(named, t, blocks, seeds, true);
        let (two, a2) = pool(named, t, 2 * blocks, seeds, false);
        let (x, y) = (&one, &two);
        let setting = setting(a1);
        let added = (a2 - a1) as u64;
        let mut rows = Vec::new();
        for (what, first, second) in [("bytes", &x.sent, &y.sent), ("in-bytes", &x.received, &y.received)] {
            let [whole, both] = [first, second].map(|x| x.iter().copied().max().unwrap_or(0) as f64);
            let fixed = whole - (both - whole) * a1 as f64 / added as f64;
            rows.push(Row::mean(DESIGN, &setting, &format!("{what}-attempt"), "B", &[(both - whole, added)]));
            rows.push(Row::exact(DESIGN, &setting, &format!("{what}-pool-fixed"), fixed as usize, "B"));
            rows.push(Row::exact(DESIGN, &setting, &format!("{what}-pool"), whole as usize, "B"));
        }
        let more = (busiest(&y.cpu) - busiest(&x.cpu)).max(0.0);
        rows.push(Row::median(DESIGN, &setting, "cpu-party-attempt", &[(more, added)]));
        rows.push(Row::median(DESIGN, &setting, "cpu-party-pool", &[(busiest(&x.cpu), 1)]));
        rows.push(Row::median(DESIGN, &setting, "wall-pool", &[(x.wall, 1)]));
        rows.push(Row::exact(DESIGN, &setting, "rounds-pool", x.rounds as usize, "count"));
        for row in rows {
            row.print();
        }
    }
}
