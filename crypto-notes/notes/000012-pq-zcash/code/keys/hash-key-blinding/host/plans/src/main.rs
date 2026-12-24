//! plans DIR [payments=1024] [seed=1] [outputs=1] [signers=2] [shared=16] [bind=FORMAT]
//! Payments on a synthetic chain, from accounts whose members hold keys y = F(a). Writes the inputs of the spend proofs as the
//! tower's program "payments" does, the block's list with s_j in place of the signature item, and the file "plans" for the host.
//! With bind, the format constant in hex, each group commits to a binding key. All seeds and secrets come from the number seed.
use ledger::archive::Archive;
use ledger::blake3::compress;
use ledger::bundle::*;
use ledger::device::Quorum;
use ledger::history::par_map;
use ledger::keccak::permute;
use ledger::net::{tag, Net};
use ledger::statement::*;
use ledger::synthetic::{filler, Coins};
use ledger::tower::Claim;
use ledger::vars::Vars;
use ledger::wallet::*;
use ledger::word::*;
use ledger::tree;

const KEY: u8 = 201;
const BLIND: u8 = 202;
const MESSAGE: u64 = 204;
const BINDER: u8 = 206;
const HOST: u8 = 207;

fn absorb(a: &mut [u64; 25], data: &[u8]) {
    for block in data.chunks(136) {
        for (i, lane) in block.chunks(8).enumerate() {
            a[i] ^= u64::from_le_bytes(lane.try_into().unwrap());
        }
        permute(a, 24);
    }
}

/// 64 bytes of KMAC256 with the customization string "pq eo".
fn kmac(key: &W, data: &[u8]) -> [W; 2] {
    let pad = |mut x: Vec<u8>| {
        x.resize(x.len().div_ceil(136) * 136, 0);
        x
    };
    let mut last = pad([data, &[2, 0, 2, 4]].concat());
    *last.last_mut().unwrap() ^= 0x80;
    let mut a = [0; 25];
    absorb(&mut a, &pad([&[1, 136, 1, 32][..], b"KMAC", &[1, 40], b"pq eo"].concat()));
    absorb(&mut a, &pad([&[1, 136, 2, 1, 0][..], &to_bytes(key)].concat()));
    absorb(&mut a, &last);
    [[a[0], a[1], a[2], a[3]], [a[4], a[5], a[6], a[7]]]
}

/// The name of a key: chain, kind (single, shared, throwaway), algorithm and label.
fn identity(net: &Net, kind: u64, label: W) -> Vec<u64> {
    [&net.chain_id[..], &[kind, 2], &label].concat()
}

fn key_of(net: &Net, seed: &W, kind: u64, label: W) -> W {
    net.h(KEY, &kmac(seed, &limbs_to_bytes(&[&[0][..], &identity(net, kind, label)].concat())))
}

/// v_0 and s of a group, with mu = 0.
fn start(net: &Net, x: &SPub) -> (W, W) {
    let v = compress(&compress(&net.tag_cv(BLIND), &x.a, &ZERO, 0, 64, 0), &num(x.j), &x.prev, 0, 64, 0);
    let mut a = [0; 25];
    let label = [u64::from_le_bytes(*b"pq-hash\0"), 0, MESSAGE, net.p.network];
    a[..16].copy_from_slice([label, net.chain_id, v, x.txid].as_flattened());
    a[16] = 0x8000000000000006;
    permute(&mut a, 24);
    (v, [a[0], a[1], a[2], a[3]])
}

struct Owner {
    seeds: Vec<W>,
    label: W,
    quorum: Quorum,
    account: Account,
}

fn owner(net: &Net, coins: &mut Coins, t: u64, n: usize) -> Owner {
    let (label, vr) = (coins.word(), coins.word());
    let seeds: Vec<W> = (0..n).map(|_| coins.word()).collect();
    let members = seeds.iter().map(|s| (coins.word(), key_of(net, s, (n > 1) as u64, label))).collect();
    let quorum = Quorum { t, members, hv: net.h(tag::HV, &[vr]) };
    Owner { account: Account { avk: quorum.avk(net), vr }, seeds, label, quorum }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |k: &str, default: u64| args.iter().find_map(|a| a.strip_prefix(k)?.strip_prefix('=')?.parse().ok()).unwrap_or(default);
    let net = &Net::standard();
    let (n, seed, outputs, signers, shared) = (arg("payments", 1024) as usize, arg("seed", 1), arg("outputs", 1), arg("signers", 2), arg("shared", 16) as usize);
    let bind: Option<W> = args.iter().find_map(|a| a.strip_prefix("bind=")).map(|h| std::array::from_fn(|i| u64::from_str_radix(&h[16 * i..16 * i + 16], 16).unwrap().swap_bytes()));
    let (e_len, other) = (net.epoch_len(), 3000u64);
    let tip = 25 * e_len + 4000;
    let first_held = (0..=tip).rev().take_while(|l| net.exp(net.ep(*l)) >= tip).last().unwrap().max(1);

    // One account in "shared" needs "signers" of signers + 1 members.
    let payers = par_map(n, 2, |i| {
        let mut coins = Coins::new(seed, 1 + i as u64);
        let owner = if i % shared == shared - 1 { owner(net, &mut coins, signers, signers as usize + 1) } else { owner(net, &mut coins, 1, 1) };
        let anchor = first_held + coins.below(tip + 1 - first_held);
        let mut note = |j| {
            let (born, id, rcm, v) = (coins.below(anchor), coins.word(), coins.word(), 100_000 + coins.below(1 << 30));
            let pk = owner.account.address(net, j).pk(net);
            (born, Mint { id, kappa: net.kappa(rcm, pk), v }, Note { pk, psi: Mint::psi(net, id), rcm, v })
        };
        let notes = [note(0), note(1)];
        (owner, anchor, notes)
    });
    let mut births: Vec<(u64, Mint)> = payers.iter().flat_map(|p| p.2.iter().map(|n| (n.0, n.1))).collect();
    births.sort_by_key(|b| std::cmp::Reverse(b.0));
    let (mut chain, mut coins) = (Archive::new(net), Coins::new(seed, 0));
    for h in 0..tip {
        let mut block = Block::default();
        if h % e_len == e_len / 2 {
            block.stamps = filler(net, &mut coins, &chain, other);
        }
        while births.last().is_some_and(|b| b.0 == h) {
            block.mints.push(births.pop().unwrap().1);
        }
        chain.push(net, &block).expect("a valid block");
    }

    let mut paid = par_map(n, 2, |i| {
        let (owner, anchor, notes) = &payers[i];
        let mut coins = Coins::new(seed, (1 << 32) + i as u64);
        let (total, feemax) = (notes[0].2.v + notes[1].2.v, 20_000);
        let sent = 1 + coins.below((total - feemax) / outputs - 1);
        let own = owner.account.address(net, 2).pk(net);
        let mut out: Vec<_> = (0..outputs).map(|_| (coins.word(), sent, coins.word())).collect();
        out.push((own, total - feemax - sent * outputs, coins.word()));
        let q = Payment { inputs: vec![(0, notes[0].2), (1, notes[1].2)], outputs: out, feemax, change_pk: own, ..Payment::default() };
        let mut plan = plan(net, &owner.account, &|mk| chain.unspent(net, mk), net.ep(*anchor), &q, coins.word(), &|_| ZERO).unwrap();
        let theta = plan.one_time_seed;
        let mut inner = vec![ZERO; plan.request.groups.len()];
        if let Some(format) = bind {
            // zeta_j commits to the group's binding key
            let word = |usage, j| net.h(HOST, &[theta, num2(usage, j as u64), format]);
            inner = (0..inner.len()).map(|j| word(9, j)).collect();
            plan.rebind(net, |j, _| net.h(BINDER, &[inner[j], key_of(net, &word(5, j), 2, ZERO)]));
        }
        let rows = owner.quorum.rows(net, &[0]);
        let advice = FromArchive(net, &chain, *anchor);
        let version = plan.version(net, &owner.account, chain.anchor(*anchor).unwrap(), &advice, &rows, 5_000 + coins.below(feemax - 5_000)).unwrap();
        let txid = version.body.head.txid(net);
        let q = &owner.quorum;
        let mut w = vec![inner.len() as u64, q.t, q.members.len() as u64];
        w.extend([theta, txid, q.avk(net), q.root(net), q.hv].as_flattened());
        w.extend(identity(net, (q.members.len() > 1) as u64, owner.label));
        for (k, m) in q.members.iter().enumerate() {
            w.extend([owner.seeds[k], m.0, m.1].as_flattened());
            tree::path(net, tag::MEMBER, net.p.d, &q.leaves(net), k).iter().for_each(|s| w.extend([&[s.0 as u64][..], &s.1].concat()));
        }
        for (j, g) in plan.request.groups.iter().enumerate() {
            w.extend([version.body.head.descriptors[j], g.zeta, inner[j], version.witnesses[j].1.rest].as_flattened());
            w.extend(g.betas.as_flattened());
        }
        (txid, version, w)
    });
    paid.sort_by(|a, b| cmp(&a.0, &b.0));

    let dir = std::path::Path::new(&args[1]);
    std::fs::create_dir_all(dir).unwrap();
    let write = |name: &str, l: Vec<u64>| std::fs::write(dir.join(name), limbs_to_bytes(&l)).unwrap();
    let groups: Vec<_> = paid.iter().flat_map(|(txid, y, _)| y.witnesses.iter().enumerate().map(move |(j, w)| (y.body.v_pub(net, y.anchor.word, j), &w.0, y.body.head.s_pub(*txid, j)))).collect();
    write("plans", paid.iter().flat_map(|y| y.2.clone()).collect());
    write("v.vars", groups.iter().flat_map(|g| Vars::of_v(&g.0, g.1).limbs()).collect());
    write("reads.rows", groups.iter().flat_map(|g| g.1.history.reads.iter().flat_map(|r| Vars::of_row(r).limbs())).collect());
    let mut first = 0;
    write("reads.index", groups.iter().flat_map(|g| {
        first += g.1.history.reads.len() as u64;
        [first - g.1.history.reads.len() as u64, g.1.history.reads.len() as u64]
    }).collect());
    write("items", groups.iter().flat_map(|g| [g.0.item(net), start(net, &g.2).1, g.0.digest(net), g.0.anchor].concat()).collect());
    let stamp = Stamp { bodies: paid.iter().map(|y| y.1.body.clone()).collect(), anchors: vec![chain.len(); n], evidence: vec![] };
    let claim = Claim::new(net, &chain.state, &stamp).unwrap();
    let place: WordMap<u64> = claim.table.iter().copied().zip(0..).collect();
    write("list", claim.groups.iter().zip(&groups).flat_map(|(c, g)| [c[0], start(net, &g.2).1].concat()).collect());
    write("table", claim.table.concat());
    write("index", groups.iter().map(|g| place[&g.0.anchor]).collect());
    let block = Block { stamps: vec![stamp], mints: vec![] };
    println!("payments {n}, groups {}, reads {first}; the block under the rules on the state: {:?}", groups.len(), chain.push(net, &block).map(|_| "taken"));
}
