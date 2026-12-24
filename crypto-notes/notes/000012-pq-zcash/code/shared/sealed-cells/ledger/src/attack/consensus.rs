//! Attacks on rules C0 to C5, finality and range seals.
use super::*;
use crate::{block::*, flows::pruned, wire::put_size};

fn header<K: Kem + 'static>(name: E, check: E, edit: fn(&mut Header)) -> Attack<K> {
    attack(name, &[check], move |x| {
        let t = x.honest(x.a, 5);
        let mut b = x.w.template(&[(&t, 0)])?;
        edit(&mut b.header);
        one(x.w.chain.apply(&b))
    })
}
fn coinbase<K: Kem + 'static>(name: E, check: E, edit: fn(&mut Fx<K>, &mut Tx)) -> Attack<K> {
    attack(name, &[check], move |x| {
        let to = x.w.address(x.a, 0);
        let mut cb = x.w.coinbase(&[], &[(to, K1)], &[]);
        edit(x, &mut cb);
        let b = x.w.block(cb, &[], vec![]);
        one(x.w.chain.apply(&b))
    })
}
/// The attacker's own payment, edited, balanced, signed and proved again.
fn form<K: Kem + 'static>(name: E, checks: &[E], edit: impl Fn(&mut Fx<K>, &mut Forge) + Sync + 'static) -> Attack<K> {
    attack(name, checks, move |x| { let mut f = x.own(1); edit(x, &mut f); x.balance(&mut f); x.mine(&mut f) })
}
/// A transaction with no cells that spends the attacker's coin.
fn plain<K: Kem + 'static>(name: E, checks: &[E], edit: fn(&mut Fx<K>, &mut Tx)) -> Attack<K> {
    attack(name, checks, move |x| {
        let c = x.coin_a;
        let mut t = Tx { version: VERSION, branch: BRANCH, ..Default::default() };
        (t.x.ins, t.x.outs) = (vec![XIn { kind: SINGLE_KEY, outpoint: c.outpoint }], vec![c.prev]);
        edit(x, &mut t);
        let prev: Vec<XOut> = t.x.ins.iter().map(|i| x.w.chain.coin(&i.outpoint).copied().unwrap_or(XOut { amount: 1 << 40, ..Default::default() })).collect();
        let m = t.outline().sighash(&prev);
        t.xauth = (0..prev.len()).map(|i| (ALL, xsig::sign(&x.w.people[x.a].device.leak_x(0, c.path), &t.x_message(&m, i, ALL)))).collect();
        x.w.mine(&[(&Bundle { tx: t, objects: vec![] }, 0)])
    })
}
/// A block of two honest payments whose evidence is edited.
fn evidence<K: Kem + 'static>(name: E, checks: &[E], stamps: [u8; 2], edit: fn(&mut Fx<K>, &mut Block, &[Bundle; 2])) -> Attack<K> {
    attack(name, checks, move |x| {
        let t = [x.honest(x.a, 5), x.honest(x.v, 5)];
        let mut b = x.w.template(&[(&t[0], stamps[0]), (&t[1], stamps[1])])?;
        edit(x, &mut b, &t);
        x.w.chain.seal_header(&mut b);
        one(x.w.chain.apply(&b))
    })
}
fn other_rules<K: Kem>(x: &mut Fx<K>, edit: impl Fn(&mut Branch) -> Option<Branch>) {
    let s = x.w.setup.clone();
    let mut b = s.branch::<K>();
    let second = edit(&mut b);
    *x = Fx::on(World::with(&s, s.rules([Some(b), second].into_iter().flatten().collect()), 78));
}
fn range<K: Kem>(x: &mut Fx<K>) -> (u64, Vec<u8>) {
    let t = x.honest(x.a, 5);
    let seal = x.w.seal(&[&t]).unwrap();
    x.w.mine(&[(&t, 0)]).unwrap();
    let last = x.w.chain.tip() | 63;
    x.w.wait_until(last + FINAL + 1);
    (last, seal)
}

pub fn list<K: Kem + 'static>(s: &Setup) -> Vec<Attack<K>> {
    let mut v = vec![
        header("a block on another parent", "C0.previous", |h| h.prev = Z),
        header("a header with another branch", "C0.branch", |h| h.branch += 1),
        header("a wrong count of transactions", "C0.count", |h| h.count += 1),
        header("txids not committed", "C0.txids", |h| h.txids = Z),
        header("tokens not committed", "C0.wtxids", |h| h.wtxids = Z),
        header("seals not committed", "C0.evidence", |h| h.evidence = Z),
        header("bare objects not committed", "C0.bare", |h| h.bare = Z),
        header("a false root of the note tree", "C0.root", |h| h.root = Z),
        header("a false stream digest", "C0.stream", |h| h.cs = Z),
        header("a false pool value", "C0.pool", |h| h.pool += 1),
        header("a false nullifier root", "C0.nullifiers", |h| h.nr = Z),
        coinbase("coinbase of another version", "C1.cb.version", |_, t| t.version = 2),
        coinbase("coinbase of another branch", "C1.cb.branch", |_, t| t.branch += 1),
        coinbase("coinbase that repeats a txid", "C1.cb.height", |_, t| t.x.expiry -= 1),
        coinbase("coinbase with an input", "C1.cb.form", |x, t| { t.x.ins.push(XIn { kind: 0, outpoint: x.coin_v.outpoint }); t.xauth.push((ALL, Z)) }),
        coinbase("seventeen mints", "C1.cb.mints", |_, t| { t.mints = vec![t.mints[0].clone(); 17]; t.x.outs[0].amount -= 16 * K1 }),
        coinbase("a mint of value zero", "C1.cb.mint.zero", |_, t| { t.mints[0].vm = 0; t.x.outs[0].amount += K1 }),
        coinbase("more than the issuance", "C1.cb.total", |_, t| t.mints[0].vm += 1),
        coinbase("less than the issuance", "C1.cb.total", |_, t| t.x.outs[0].amount -= 1),
        coinbase("too many transparent bytes", "C1.block.transparent", |_, t| t.x.outs.resize(X_BYTES / 41 + 1, XOut::default())),
        attack("a mint of 2^51", &["C1.cb.mint.max"], |x| {
            let s = x.w.setup.clone();
            let mut rules = s.rules(vec![s.branch::<K>()]);
            rules.issuance = MAX_VALUE;
            let mut w = World::<K>::with(&s, rules, 3);
            let to = w.address(MINER, 0);
            let cb = w.coinbase(&[], &[(to, MAX_VALUE)], &[]);
            let b = w.block(cb, &[], vec![]);
            one(w.chain.apply(&b))
        }),
        attack("coinbase outputs of 2^51", &["C1.cb.amount"], |x| {
            let s = x.w.setup.clone();
            World::<K>::with(&s, Rules { issuance: MAX_VALUE, ..s.rules(vec![s.branch::<K>()]) }, 3).mine(&[])
        }),
        attack("a count in a longer encoding", &["C1.canonical"], |x| {
            let t = x.honest(x.a, 5);
            let mut b = x.w.template(&[(&t, 0)])?;
            let mut long = vec![];
            put_size(&mut long, 253);
            long[1] = 0;
            b.txs[1].splice(16..17, long);
            one(x.w.chain.apply(&b))
        }),
        attack("trailing bytes", &["C1.canonical"], |x| {
            let t = x.honest(x.a, 5);
            let mut b = x.w.template(&[(&t, 0)])?;
            b.txs[1].push(0);
            one(x.w.chain.apply(&b))
        }),
        attack("one transaction twice in a block", &["C0.txids.distinct", "C4.new.block"], |x| { let t = x.honest(x.a, 5); x.w.mine(&[(&t, 0), (&t, 0)]) }),
        attack("a replay in a later block", &["C4.new.chain"], |x| { let t = x.honest(x.a, 5); x.w.mine(&[(&t, 0)])?; x.w.mine(&[(&t, 0)]) }),
        attack("one note in two transactions of a block", &["C4.new.block"], |x| {
            let (mut f, mut g) = (x.own(1), x.own(1));
            let (b, c) = (x.prove(&mut f)?, x.prove(&mut g)?);
            x.w.mine(&[(&b, 0), (&c, 0)])
        }),
        attack("one note in two blocks", &["C4.new.chain"], |x| { let (mut f, mut g) = (x.own(1), x.own(1)); x.mine(&mut f)?; x.mine(&mut g) }),
        form("one note in both actions", &["C4.new.block"], |x, f| f.cells[0].input = [0, 0].map(|i| x.input(x.a, 0, i, f.anchor))),
        attack("the zero nullifier", &["spend.nf", "C4.nonzero"], |x| {
            let mut f = x.own(1);
            let (su, w) = (x.su(), &mut f.cells[0]);
            w.fact.nf[1] = Z;
            w.fact.cm[1] = commitment_x(su, w.output[1].v, &Z, &w.output[1].rcm, &w.output[1].pk);
            (f.tx.cells[0].nf, f.tx.cells[0].cm) = (w.fact.nf, w.fact.cm);
            x.mine(&mut f)
        }),
        form("another version", &["C1.version"], |_, f| f.tx.version = 2),
        form("another branch", &["C1.branch"], |_, f| f.tx.branch += 1),
        form("fee exponent 6", &["C1.exponent"], |_, f| f.tx.e = 6),
        form("a lock time", &["C1.lock"], |_, f| f.tx.x.lock = 1),
        form("weight above 80", &["C1.weight", "C1.bare.allowance"], |_, f| f.tx.x.outs = vec![XOut::default(); 80]),
        form("a long script counted as one", &["C1.weight", "C1.bare.allowance"], |_, f| f.tx.x.outs = vec![XOut { kind: 1, script: [255; 4], amount: 0 }; 11]),
        form("a height off the grid", &["C1.grid"], |x, f| x.move_to(f, f.anchor - 1)),
        form("mined before h + 11", &["C2.early"], |x, f| x.move_to(f, f.anchor + 8)),
        attack("mined after h + 64", &["C2.late"], |x| { let t = x.honest(x.a, 5); x.w.wait_until(t.tx.x.expiry as u64); x.w.mine(&[(&t, 0)]) }),
        form("a height below 8,192", &["C2.pins"], |x, f| {
            (f.tx.x.ins, f.coins) = (vec![XIn { kind: 0, outpoint: x.coin_a.outpoint }], vec![x.coin_a]);
            for i in &mut f.cells[0].input { i.meta = Meta::output(0); i.v = 0; }
            f.session.places = vec![[None; 2]];
            x.move_to(f, GENESIS - 8);
        }),
        attack("an anchor on the earlier branch", &["C2.branch"], |x| {
            other_rules(x, |b| Some(Branch { id: BRANCH + 1, start: GENESIS + 128, ..b.clone() }));
            x.w.wait_until(GENESIS + 90);
            let mut f = x.own(1);
            x.w.wait_until(GENESIS + 128);
            f.tx.branch = BRANCH + 1;
            x.mine(&mut f)
        }),
        attack("a fee of 2^49", &["C1.fee"], |x| {
            let mut f = x.own(1);
            other_rules(x, |b| { b.be = 3 << 45; None });
            let s = x.w.setup.clone();
            let mut rules = s.rules(x.w.rules.branches.clone());
            rules.issuance = 5 << 48;
            *x = Fx::on(World::with(&s, rules, 79));
            x.coin_a = x.w.fund_coin(x.a, 0, 5 << 48);
            (f.tx.x.ins, f.coins) = (vec![XIn { kind: 0, outpoint: x.coin_a.outpoint }], vec![x.coin_a]);
            shield_only(x, &mut f);
            x.mine(&mut f)
        }),
        attack("a public balance of 2^51", &["X.total", "C1.public"], |x| {
            let mut f = x.own(1);
            let s = x.w.setup.clone();
            let mut rules = s.rules(x.w.rules.branches.clone());
            rules.issuance = 1 << 50;
            *x = Fx::on(World::with(&s, rules, 79));
            f.coins = vec![x.w.fund_coin(x.a, 0, 1 << 50), x.w.fund_coin(x.a, 1, 1 << 50)];
            f.tx.x.ins = f.coins.iter().map(|c| XIn { kind: 0, outpoint: c.outpoint }).collect();
            shield_only(x, &mut f);
            x.mine(&mut f)
        }),
        attack("33 cells", &["C1.cells", "C3.bare.authority"], |x| {
            let (mut f, t) = (x.own(1), x.honest(x.v, 5));
            let mut extra = f.cells[0].clone();
            for i in &mut extra.input { (i.v, i.meta) = (0, Meta::output(0)); }
            for o in &mut extra.output { o.v = 0; }
            for n in 1..33 { for j in 0..2 { extra.input[j].rho = [n, j as u64, 1, 1]; } f.cells.push(extra.clone()); }
            x.balance(&mut f);
            let mut objects = f.cells.iter().map(|w| x.w.prover().value(w, &Z)).collect::<R<Vec<_>>>()?;
            objects.push(t.objects[1].clone());
            let cb = x.w.coinbase(&[f.tx.clone()], &[], &[]);
            let b = x.w.block(cb, &[(&Bundle { tx: f.tx, objects }, 0)], vec![]);
            one(x.w.chain.apply(&b))
        }),
        attack("a token of rung 3", &["C4.token.j", "C4.token.opens"], |x| { let mut t = x.honest(x.v, 5); t.tx.token.j = 3; x.w.mine(&[(&t, 0)]) }),
        attack("a stranger's token on a victim's payment", &["C4.token.opens"], |x| {
            let mut t = x.honest(x.v, 5);
            t.tx.token = Token { j: 2, seed: [1; 4], sib: [2; 4] };
            x.w.mine(&[(&t, 0)])
        }),
        attack("gate 1 shown as gate 2", &["C4.token.opens"], |x| {
            let mut f = x.own(1);
            let mut t = x.prove(&mut f)?;
            t.tx.token = Token { j: 2, ..f.session.token(x.su(), 1) };
            x.w.mine(&[(&t, 0)])
        }),
        attack("a token on a waived gate", &["C4.token.opens"], |x| {
            let mut f = x.own(1);
            x.balance(&mut f);
            let mut t = x.prove(&mut f)?;
            let g = f.session.gate_seeds;
            t.tx.token = Token { j: 1, seed: g[0], sib: gate(x.su(), 0, &g[1]) };
            x.w.mine(&[(&t, 0)])
        }),
        attack("unshielding more than the pool holds", &["member", "C5.pool", "C0.pool"], |x| {
            let mut f = x.own(1);
            (f.cells[0].input[0].v, f.cells[0].input[0].meta) = (1 << 50, Meta::output(0));
            f.tx.x.outs = vec![XOut { amount: 1 << 49, ..x.coin_a.prev }];
            x.balance(&mut f);
            x.mine(&mut f)
        }),
        plain("a mint outside the coinbase", &["C1.mints.coinbase"], |x, t| { let to = x.w.address(x.a, 0); t.mints = x.w.coinbase(&[], &[(to, K1)], &[]).mints }),
        plain("an empty transaction", &["C1.nonempty"], |_, t| t.x = X::default()),
        plain("a coin that does not exist", &["X.prevout", "X.signature"], |_, t| t.x.ins[0].outpoint = [5; 4]),
        plain("one coin twice in a transaction", &["X.twice", "X.block.twice"], |_, t| { t.x.ins.push(t.x.ins[0]); t.x.outs[0].amount *= 2 }),
        plain("an input that lies about its kind", &["X.kind"], |_, t| t.x.ins[0].kind = 1),
        plain("outputs above inputs", &["X.covered"], |_, t| t.x.outs[0].amount += 1),
        plain("an output of 2^51", &["X.amount", "X.total", "X.covered", "C1.cb.total", "C1.cb.amount"], |_, t| t.x.outs[0].amount = MAX_VALUE),
        plain("a victim's coin", &["X.signature"], |x, t| t.x.ins[0].outpoint = x.coin_v.outpoint),
        plain("before the lock time", &["X.lock"], |_, t| t.x.lock = 1 << 20),
        plain("after the expiry", &["X.expiry"], |_, t| t.x.expiry = 5),
        form("shielding a victim's coin", &["X.signature"], |x, f| (f.tx.x.ins, f.coins) = (vec![XIn { kind: 0, outpoint: x.coin_v.outpoint }], vec![x.coin_v])),
        attack("one coin in two transactions of a block", &["X.block.twice"], |x| {
            let r = Request { accounts: vec![0], coins: vec![x.coin_a], ..Default::default() };
            let (mut f, mut g) = (x.forge(x.a, &r), x.forge(x.a, &r));
            let (b, c) = (x.prove(&mut f)?, x.prove(&mut g)?);
            x.w.mine(&[(&b, 0), (&c, 0)])
        }),
        attack("a signature type other than ALL beside cells", &["X.all"], |x| {
            let r = Request { accounts: vec![0], coins: vec![x.coin_a], ..Default::default() };
            let mut f = x.forge(x.a, &r);
            let mut t = x.prove(&mut f)?;
            let m = t.tx.x_message(&x.subject(&f).m[0], 0, 2);
            t.tx.xauth[0] = (2, xsig::sign(&x.w.people[x.a].device.leak_x(0, x.coin_a.path), &m));
            x.w.mine(&[(&t, 0)])
        }),
        attack("a transparent signature moved to another pinned block", &["X.signature"], |x| {
            let r = Request { accounts: vec![0], coins: vec![x.coin_a], ..Default::default() };
            let mut f = x.forge(x.a, &r);
            let old = x.prove(&mut f)?.tx.xauth;
            let tip = x.w.chain.tip();
            x.w.empty(40);
            x.move_to(&mut f, default_height(tip + 40));
            let t = x.prove(&mut f)?;
            while x.w.chain.tip() >= f.anchor - 32 { x.w.chain.undo().unwrap(); }
            x.w.wait_until(tip + 40);
            let h = f.anchor;
            x.move_to(&mut f, h);
            let mut u = x.prove(&mut f)?;
            u.tx.xauth = t.tx.xauth;
            wins(old != u.tx.xauth)?;
            x.w.mine(&[(&u, 0)])
        }),
        attack("a block above its weight", &["C1.block.weight"], |x| {
            other_rules(x, |b| { b.bw = if b.form == Form::OneLayer { 336 } else { 80 }; None });
            let (mut f, mut g) = (x.own(30), x.own(10));
            g.cells.iter_mut().flat_map(|w| &mut w.input).filter(|i| i.value() > 0).for_each(|i| *i = x.input(x.a, 0, 1, g.anchor));
            x.balance(&mut g);
            let (b, c) = (x.prove(&mut f)?, x.prove(&mut g)?);
            let form = x.w.setup.form;
            without_more(&["C1.bare.allowance"], form == Form::Bare, || x.w.mine(&[(&b, 0), (&c, (form != Form::Bare) as u8)]))
        }),
        attack("bare proofs above the allowance", &["C1.bare.allowance"], |x| {
            let (mut f, mut g) = (x.own(30), x.own(10));
            g.cells.iter_mut().flat_map(|w| &mut w.input).filter(|i| i.value() > 0).for_each(|i| *i = x.input(x.a, 0, 1, g.anchor));
            x.balance(&mut g);
            let (b, c) = (x.prove(&mut f)?, x.prove(&mut g)?);
            x.w.mine(&[(&b, 0), (&c, 0)])
        }),
        attack("a replay shown to a pruned node", &["pruned.invalid"], |x| {
            let t = x.honest(x.a, 5);
            x.w.mine(&[(&t, 0)])?;
            let b = x.w.template(&[(&t, 0)])?;
            one(pruned(&x.w.chain).apply_with(&b, Some(&x.w.chain.witness(&b))))
        }),
        attack("a replay with the witness of an empty trie", &["pruned.junk"], |x| {
            let (t, before) = (x.honest(x.a, 5), x.w.chain.clone());
            x.w.mine(&[(&t, 0)])?;
            let b = x.w.template(&[(&t, 0)])?;
            one(pruned(&x.w.chain).apply_with(&b, Some(&before.witness(&b))))
        }),
        attack("undoing a final block", &["final"], |x| { x.w.empty(130); for _ in 0..129 { one(x.w.chain.undo())?; } Ok(()) }),
        evidence("a missing stamp byte", &["C3.stamp.count"], [0, 0], |_, b, _| { b.stamps.pop(); b.bare.truncate(2) }),
        evidence("a stamp with no seal", &["C3.seal.index"], [0, 0], |_, b, _| { b.stamps[1] = 1; b.bare.truncate(2) }),
        evidence("another cell's value proof", &["C3.bare.value"], [0, 0], |_, b, _| b.bare.swap(0, 2)),
        evidence("another transaction's authority proof", &["C3.bare.authority"], [0, 0], |_, b, _| b.bare.swap(1, 3)),
        evidence("a flipped bit in a value proof", &["C3.bare.value"], [0, 0], |_, b, _| b.bare[0][9] ^= 1),
        evidence("a flipped bit in an authority proof", &["C3.bare.authority"], [0, 0], |_, b, _| { let n = b.bare[1].len(); b.bare[1][n - 70_000] ^= 1; b.bare[1].push(0) }),
        evidence("a bare object too many", &["C3.bare.extra"], [0, 0], |_, b, _| b.bare.push(vec![0; 100])),
        evidence("a missing authority proof", &["C3.bare.authority"], [0, 0], |_, b, _| { b.bare.pop(); }),
    ];
    if s.proofs.ideal() {
        v.push(attack("more cells than the tree allows", &["C1.block.cells"], |x| {
            let mut w = World::<K>::new(&crate::setups::ideal_at(x.w.setup.design, x.w.setup.form, x.w.setup.r, 5), 4);
            let a = w.person();
            w.fund(a, 0, &[K1]);
            w.ripen();
            let pays = (0..9).map(|_| w.payment(MINER, 0, 1)).collect();
            let t = w.pay(a, &Request { accounts: vec![0], pays, ..Default::default() }, &[a])?;
            w.mine(&[(&t, 0)])
        }));
    }
    if s.form == Form::Bare {
        v.push(evidence("a seal in form 0", &["C3.form", "C1.seals", "C3.seal"], [0, 0], |_, b, _| { b.stamps[1] = 1; b.bare.truncate(2); b.seals.push(vec![0; 41]) }));
        v.push(attack("a range seal in form 0", &["range.form", "range.seal"], |x| {
            let t = x.honest(x.a, 5);
            x.w.mine(&[(&t, 0)])?;
            let last = x.w.chain.tip() | 63;
            x.w.wait_until(last + FINAL);
            one(x.w.chain.check_range_seal(last, &x.w.chain.hash(last).unwrap(), &[0; 41]))
        }));
        return v;
    }
    v.extend([
        evidence("seals out of order", &["C3.seal.order"], [1, 2], |_, b, _| { b.stamps.swap(0, 1); b.seals.swap(0, 1) }),
        evidence("an empty seal", &["C3.seal.empty"], [1, 0], |_, b, _| b.seals.push(vec![0; 41])),
        evidence("seals exchanged", &["C3.seal"], [1, 2], |_, b, _| b.seals.swap(0, 1)),
        evidence("a seal that leaves a member out", &["C3.seal"], [1, 0], |_, b, _| { b.stamps[1] = 1; b.bare.clear() }),
        evidence("a seal with a member too many", &["C3.seal"], [1, 1], |_, b, t| { b.stamps[1] = 0; b.bare = t[1].objects.clone() }),
        evidence("a seal in another order", &["C3.seal"], [1, 1], |x, b, t| {
            let mut l: Vec<_> = t.iter().map(|b| (x.w.facts(&b.tx), b.objects.clone())).collect();
            l.sort_by_key(|e| std::cmp::Reverse(bytes(&e.0.txid)));
            b.seals[0] = x.w.prover().seal(&l).unwrap();
        }),
        evidence("junk for a seal", &["C3.seal"], [1, 1], |_, b, _| b.seals[0] = vec![64; 41]),
        attack("three seals", &["C1.seals"], |x| {
            let r = x.request(Q, &[5]);
            let t = [x.honest(x.a, 5), x.honest(x.v, 5), without(&[], || x.w.pay(x.v, &r, &[x.v, x.m]).unwrap())];
            x.w.mine(&[(&t[0], 1), (&t[1], 2), (&t[2], 3)])
        }),
        attack("a range seal under another name", &["range.name"], |x| { let (l, s) = range(x); one(x.w.chain.check_range_seal(l, &Z, &s)) }),
        attack("a range seal off the grid", &["range.aligned"], |x| { let (l, s) = range(x); one(x.w.chain.check_range_seal(l + 1, &x.w.chain.hash(l + 1).unwrap(), &s)) }),
        attack("a range seal before finality", &["range.deep"], |x| {
            let (l, s) = range(x);
            for _ in 0..2 { x.w.chain.undo().unwrap(); }
            one(x.w.chain.check_range_seal(l, &x.w.chain.hash(l).unwrap(), &s))
        }),
        attack("a range seal for a range with nothing bare", &["range.empty"], |x| { let (l, s) = range(x); x.w.empty(64); one(x.w.chain.check_range_seal(l + 64, &x.w.chain.hash(l + 64).unwrap(), &s)) }),
        attack("a range seal of other facts", &["range.seal"], |x| {
            let t = x.honest(x.v, 5);
            let other = x.w.seal(&[&t])?;
            let l = range(x).0;
            one(x.w.chain.check_range_seal(l, &x.w.chain.hash(l).unwrap(), &other))
        }),
    ]);
    if s.form == Form::OneLayer {
        v.push(attack("a zero entry in a seal's list", &["seal.zero"], |x| {
            let p = x.w.prover();
            let seal = p.seal_roots(&[Z], &[Z]).ok_or(vec!["seal.prover"])?;
            wins(p.check_lists(&[Z], &[Z], &seal))
        }));
    }
    if s.design == Design::Sealed {
        v.push(attack("a party's part as the whole authority proof", &["object.rank"], |x| {
            let mut f = x.own(1);
            let mut t = x.prove(&mut f)?;
            let sub = x.subject(&f);
            t.objects[1] = x.w.prover().authority(&sub, &[x.masked(&f, &sub)], Kind::Part, &Z)?;
            x.w.mine(&[(&t, 0)])
        }));
        v.push(attack("a J object in place of Au", &["object.id", "object.rank"], |x| {
            let mut f = x.own(2);
            let mut t = x.prove(&mut f)?;
            let (sub, p) = (x.subject(&f), x.w.prover());
            let mut parts = vec![];
            for mask in [1, 2] {
                f.mask = Some(mask);
                parts.push(p.r.decode(&p.authority(&sub, &[x.masked(&f, &sub)], Kind::Part, &Z)?, &sub.root(mask)).unwrap());
            }
            t.objects[2] = p.join_step(&sub, [(1, &parts[0]), (2, &parts[1])])?;
            x.w.mine(&[(&t, 0)])
        }));
    }
    v
}
/// Replaces the forged cell's accounts by the attacker's in this world, with dummies for inputs.
fn shield_only<K: Kem>(x: &mut Fx<K>, f: &mut Forge) {
    x.w.empty(20);
    let a = x.w.people[x.a].host.accounts[0].account.clone();
    for i in &mut f.cells[0].input { (i.v, i.meta, i.pol) = (0, Meta::output(0), a.policy.pol); }
    f.signers = vec![Signer { policy: a.policy, path: a.za.path, by: vec![(0, x.a)] }];
    f.session.places = vec![[None; 2]];
    x.move_to(f, default_height(x.w.chain.tip()));
    f.cells[0].output[1].v = 1 << 49;
    x.balance(f);
}
/// Runs f with these checks deleted as well, if the condition holds.
fn without_more<T>(names: &[E], when: bool, f: impl FnOnce() -> T) -> T {
    let mut off: Vec<E> = base::seen().into_iter().filter(|n| !base::on(n)).collect();
    if when { off.extend(names); }
    without(&off, f)
}
