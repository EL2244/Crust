//! vectors DIR
//! Writes what lean/Compare.lean recomputes with the Lean model, beside the files of
//! `payments DIR payments=16 epochs=3 offset=600 filler=60`.
use ledger::bundle::*;
use ledger::device::*;
use ledger::net::Net;
use ledger::signer::Scheme;
use ledger::state::State;
use ledger::synthetic::*;
use ledger::wire;
use ledger::word::*;

fn record(out: &mut Vec<u8>, x: &[u8]) {
    out.extend((x.len() as u64).to_le_bytes());
    out.extend(x);
}

/// The verdict on a block's shielded bytes, without header, proofs and transparent pool.
fn verdict(net: &Net, s: &State, x: &[u8]) -> String {
    let Some(b) = wire::parse_block(net, x) else { return "parse".into() };
    if b.bodies().any(|y| s.anchor(y.1).is_none()) {
        return "anchor".into();
    }
    if !b.sorted(net) {
        return "sorted".into();
    }
    let mut s = s.clone();
    s.apply(net, &b).map_or_else(|c| format!("{c:?}"), |_| format!("{} {}", hex(&s.tip().word), hex(&b.digest(net))))
}

fn main() {
    let dir = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    let write = |name: &str, x: &[u8]| std::fs::write(dir.join(name), x).unwrap();
    let words = |l: &[W]| limbs_to_bytes(l.as_flattened());
    let net = &Net::standard();
    let shape = Shape { seed: 1, payments: 16, epochs: 3, offset: 600, filler: 60, oldest: false, wide: false, repeat: false };
    let mut blocks = vec![];
    let (chain, paid) = payments(net, &shape, |b, c| {
        blocks.extend(words(&[c.state.tip().word, b.digest(net)]));
        record(&mut blocks, &wire::block(net, b));
    });
    write("chain", &blocks);

    // Each plan: avk, vr, fresh word, change key, (feemax, fee, anchor), two inputs and two outputs.
    let mut plans = vec![];
    for y in &paid {
        let q = &y.payment;
        plans.extend([y.account.avk, y.account.vr, y.fresh, q.change_pk, [q.feemax, y.version.body.fee, y.version.anchor.len, 0]]);
        plans.extend(q.inputs.iter().flat_map(|i| [i.1.pk, i.1.psi, i.1.rcm, num2(i.1.v, i.0)]));
        plans.extend(q.outputs.iter().flat_map(|o| [o.0, num(o.1), o.2]));
    }
    write("plans", &words(&plans));

    // Lifts to the tip: the lower length, then the path.
    let tip = chain.len();
    let lift = |low: u64| {
        let l = chain.lift(net, low, tip).unwrap();
        std::iter::once(num(low)).chain(l.path.into_iter().flat_map(|s| [num(s.0 as u64), s.1]))
    };
    write("lifts", &words(&[tip - 1, tip - 87, tip - 88, tip - 4000].into_iter().flat_map(lift).collect::<Vec<W>>()));

    // Devices: seed', card key, root, lz, tag, avk, vr; a single account, then three members of a shared one.
    let (single, shared) = (Owner::single(net, num(1)), Owner::shared(net, &[num(1), num(2), num(3)], 2, num(7)));
    let mut cards = vec![];
    for o in [&single, &shared] {
        for (seed, (c, tag)) in o.seeds.iter().zip(&o.cards) {
            cards.extend([Device::new(net, seed).account_seed(), c.key, c.root, c.lz, *tag, o.account.avk, o.account.vr]);
        }
    }
    write("cards", &words(&cards));

    // A signature: seed, message, key, and the transmitted bytes.
    let (seed, message) = ([1, 2, 3, 4], [5, 6, 7, 8]);
    let key = Scheme::new(&net.chain_id).keygen(&seed);
    write("signature", &[words(&[seed, message, key.vk]), key.sign(&message).unwrap().to_bytes()].concat());

    // Altered blocks on the tip's state, with verdicts.
    let body = |i: usize| paid[i].version.body.clone();
    let stamp = |l: &[usize], anchors: &[u64]| Stamp { bodies: l.iter().map(|i| body(*i)).collect(), anchors: anchors.to_vec(), evidence: vec![1, 2, 3] };
    let mint = Mint { id: num(5), kappa: num(6), v: 7 };
    let mut wide = body(4);
    (wide.head.expiry, wide.head.id, wide.head.transparent, wide.head.memo) = (tip + 5, num(9), num(10), vec![num(11); 9]);
    let bases = [
        Block { stamps: vec![stamp(&[0, 1], &[tip, tip]), stamp(&[2], &[tip])], mints: vec![mint] },
        Block { stamps: vec![stamp(&[0, 1], &[tip, tip - 1])], mints: vec![] },
        Block { stamps: vec![Stamp { bodies: vec![wide], anchors: vec![tip], evidence: vec![] }], mints: vec![] },
        Block { stamps: vec![stamp(&[3, 3], &[tip, tip])], mints: vec![] },
        Block { stamps: vec![stamp(&[3], &[tip]), stamp(&[0], &[tip])], mints: vec![] },
    ];
    let (mut coins, mut altered) = (Coins::new(2, 0), vec![]);
    for b in &bases {
        let x = wire::block(net, b);
        let mut cases = vec![x.clone(), x[..x.len() - 1].to_vec(), [&x[..], &[0]].concat()];
        for i in 0..x.len() {
            let mut y = x.clone();
            y[i] ^= 1 << coins.below(8);
            cases.push(y);
        }
        for y in cases {
            record(&mut altered, &y);
            record(&mut altered, verdict(net, &chain.state, &y).as_bytes());
        }
    }
    write("altered", &altered);
}
