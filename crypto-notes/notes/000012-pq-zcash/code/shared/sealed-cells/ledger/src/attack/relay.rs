//! Attacks on the mempool.
use super::*;
use crate::mempool::Mempool;

fn offer<K: Kem>(x: &Fx<K>, m: &mut Mempool, b: &Bundle) -> R<()> { one(m.offer(&x.w.chain, &x.w.chain.hash(b.tx.height() as u64).unwrap(), b.clone())) }
fn pooled<K: Kem + 'static>(name: E, checks: &[E], f: impl Fn(&mut Fx<K>, &mut Mempool) -> R<()> + Sync + 'static) -> Attack<K> {
    attack(name, checks, move |x| f(x, &mut Mempool::new(1000, 1)))
}
/// The attacker's payment is evicted by the victim's.
fn evicted<K: Kem>(x: &mut Fx<K>, m: &mut Mempool) -> R<Bundle> {
    m.cap = 2 + x.w.setup.wa;
    let (a, v) = (x.honest(x.a, 5), x.honest(x.v, 5));
    offer(x, m, &a)?;
    offer(x, m, &v)?;
    Ok(a)
}

pub fn list<K: Kem + 'static>(_: &Setup) -> Vec<Attack<K>> {
    vec![
        pooled("an offer that names another block", &["R1.anchor"], |x, m| { let t = x.honest(x.a, 5); one(m.offer(&x.w.chain, &Z, t)) }),
        pooled("an offer in its last blocks", &["R1.late"], |x, m| { let t = x.honest(x.a, 5); x.w.wait_until(t.tx.x.expiry as u64 - 3); offer(x, m, &t) }),
        pooled("an input of another kind", &["R1.policy"], |x, m| {
            let prev = XOut { kind: 1, ..x.coin_a.prev };
            let coin = Coin { outpoint: outpoint(&x.w.mint(&[], &[prev]), 0), prev, path: (0, 0) };
            let mut f = x.forge(x.a, &Request { accounts: vec![0], coins: vec![coin], ..Default::default() });
            let t = x.prove(&mut f)?;
            offer(x, m, &t)
        }),
        pooled("a rival on a held nullifier", &["R1.conflict"], |x, m| {
            let (mut f, mut g) = (x.own(1), x.own(1));
            let (a, b) = (x.prove(&mut f)?, x.prove(&mut g)?);
            offer(x, m, &a)?;
            offer(x, m, &b)
        }),
        pooled("a spent nullifier", &["bundle.new"], |x, m| { let t = x.honest(x.a, 5); x.w.mine(&[(&t, 0)])?; offer(x, m, &t) }),
        pooled("a false value proof", &["bundle.value"], |x, m| { let mut t = x.honest(x.a, 5); t.objects[0][9] ^= 1; offer(x, m, &t) }),
        pooled("a false authority proof", &["bundle.authority"], |x, m| { let mut t = x.honest(x.a, 5); t.objects[1] = x.honest(x.v, 5).objects.remove(1); offer(x, m, &t) }),
        pooled("straight back after an eviction", &["R2.bar.txid"], |x, m| { let a = evicted(x, m)?; offer(x, m, &a) }),
        pooled("back under another txid", &["R2.bar.keys"], |x, m| { evicted(x, m)?; let mut f = x.own(1); let t = x.prove(&mut f)?; offer(x, m, &t) }),
        pooled("a rival after a token for the evicted", &["R2.bar.keys"], |x, m| {
            m.cap = 2 + x.w.setup.wa;
            let (mut f, mut g) = (x.own(1), x.own(1));
            let (a, b, v) = (x.prove(&mut f)?, x.prove(&mut g)?, x.honest(x.v, 5));
            offer(x, m, &a)?;
            offer(x, m, &v)?;
            one(m.token(&x.w.chain, &a.tx.txid(), f.session.token(x.su(), 1)))?;
            offer(x, m, &b)
        }),
        pooled("a token that comes with an offer is lost", &["R4.offer"], |x, m| {
            let mut f = x.own(1);
            let mut t = x.prove(&mut f)?;
            offer(x, m, &t)?;
            t.tx.token = f.session.token(x.su(), 1);
            let _ = offer(x, m, &t);
            wins(m.pending[0].bundle.tx.token.j == 0)
        }),
        pooled("a transaction stays whose block h is gone", &["R3.anchor"], |x, m| {
            let t = x.honest(x.a, 5);
            offer(x, m, &t)?;
            let tip = x.w.chain.tip();
            while x.w.chain.tip() >= t.tx.height() as u64 { x.w.chain.undo().unwrap(); }
            x.w.wait_until(tip);
            m.new_tip(&x.w.chain);
            wins(m.has(&t.tx.txid()))
        }),
        pooled("a mined transaction stays", &["R3.leave"], |x, m| { let t = x.honest(x.a, 5); offer(x, m, &t)?; x.w.mine(&[(&t, 0)])?; m.new_tip(&x.w.chain); wins(m.has(&t.tx.txid())) }),
        pooled("a false token", &["R4.opens"], |x, m| { let t = x.honest(x.v, 5); offer(x, m, &t)?; one(m.token(&x.w.chain, &t.tx.txid(), Token { j: 2, ..Default::default() })) }),
        pooled("a lower token replaces a higher", &["R4.higher"], |x, m| {
            let mut f = x.own(1);
            let t = x.prove(&mut f)?;
            offer(x, m, &t)?;
            one(m.token(&x.w.chain, &t.tx.txid(), f.session.token(x.su(), 2)))?;
            one(m.token(&x.w.chain, &t.tx.txid(), f.session.token(x.su(), 1)))
        }),
    ]
}
