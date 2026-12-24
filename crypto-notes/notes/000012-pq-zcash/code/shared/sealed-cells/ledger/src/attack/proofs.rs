//! Theft and counterfeiting by false witnesses, carried through to a block.
use super::*;

fn forged<K: Kem + 'static>(name: E, checks: &[E], c: usize, edit: impl Fn(&mut Fx<K>, &mut Forge) + Sync + 'static) -> Attack<K> {
    attack(name, checks, move |x| { let mut f = x.own(c); edit(x, &mut f); x.mine(&mut f) })
}
/// A spend from the 2-of-3 account, signed by the given people at the given people's seats.
fn quorum<K: Kem + 'static>(name: E, checks: &[E], by: fn(&Fx<K>) -> Vec<(usize, usize)>) -> Attack<K> {
    attack(name, checks, move |x| {
        let r = x.request(Q, &[K1 / 2]);
        let mut f = x.forge(x.a, &r);
        f.signers[0].by = by(x);
        x.mine(&mut f)
    })
}
/// The action of cell 0 that holds a dummy.
fn idle(f: &Forge) -> usize { (f.cells[0].input[1].value() == 0) as usize }

pub fn list<K: Kem + 'static>(s: &Setup) -> Vec<Attack<K>> {
    let flat = s.design.flat();
    let pick = |a: &'static [E], b: &'static [E]| if flat { b } else { a };
    let mut v = vec![
        forged("a note that is not in the tree", &["member"], 1, |x, f| { let j = idle(f); f.cells[0].input[j].v = K1; x.balance(f) }),
        forged("a note worth more than it was made for", &["member"], 1, |x, f| { let j = 1 - idle(f); f.cells[0].input[j].meta.amt += 1; x.balance(f) }),
        forged("a mint read as a proved output", &["member"], 1, |x, f| { let j = 1 - idle(f); (f.cells[0].input[j].v, f.cells[0].input[j].meta) = (K1, Meta::output(0)); x.balance(f) }),
        forged("a note newer than the anchor", &["member"], 1, |x, f| {
            x.w.fund(x.a, 0, &[K1]);
            x.w.sync(x.a);
            let j = idle(f);
            f.cells[0].input[j] = x.input(x.a, 0, 2, x.w.chain.tip());
            x.balance(f)
        }),
        forged("outputs above inputs", &["end.sum"], 1, |x, f| { f.cells[0].output[1].v += 1; x.refit(f) }),
        forged("no fee", &["end.sum"], 1, |x, f| { f.cells[0].output[0].v += x.fee(1, 0); x.refit(f) }),
        forged("an output that wraps around", &["out.v"], 1, |x, f| { f.cells[0].output[0].v += K1; f.cells[0].output[1].v = f.cells[0].output[1].v.wrapping_sub(K1); x.refit(f) }),
        forged("a second nullifier for one note", &["spend.nf"], 1, |x, f| {
            let (su, j, w) = (x.su(), 1 - idle(f), &mut f.cells[0]);
            w.fact.nf[j] = [9; 4];
            w.fact.cm[j] = commitment_x(su, w.output[j].v, &[9; 4], &w.output[j].rcm, &w.output[j].pk);
            (f.tx.cells[0].nf, f.tx.cells[0].cm) = (w.fact.nf, w.fact.cm);
        }),
        forged("burning a victim's note", &["spend.nf"], 1, |x, f| {
            let (su, j, nf) = (x.su(), idle(f), x.input(x.v, 0, 0, f.anchor).nf(x.su()));
            let w = &mut f.cells[0];
            w.fact.nf[j] = nf;
            w.fact.cm[j] = commitment_x(su, w.output[j].v, &nf, &w.output[j].rcm, &w.output[j].pk);
            (f.tx.cells[0].nf, f.tx.cells[0].cm) = (w.fact.nf, w.fact.cm);
        }),
        forged("an output commitment with no opening", &["out.cm"], 1, |x, f| {
            let w = &mut f.cells[0];
            w.fact.cm[1] = commitment_x(x.su(), 1 << 50, &w.fact.nf[1], &w.output[1].rcm, &w.output[1].pk);
            f.tx.cells[0].cm = w.fact.cm;
        }),
        forged("an output with another rho", &["out.rho"], 1, |x, f| {
            let w = &mut f.cells[0];
            w.free = [w.fact.nf[0], [3; 4]];
            w.fact.cm[1] = commitment_x(x.su(), w.output[1].v, &[3; 4], &w.output[1].rcm, &w.output[1].pk);
            f.tx.cells[0].cm = w.fact.cm;
        }),
        forged("a link that opens to more on the way in", &["in.link"], 2, |x, f| {
            f.cells[1].e[0] += K1;
            let (su, w) = (x.su(), &mut f.cells[1]);
            w.output[0].v += K1;
            w.fact.cm[0] = commitment_x(su, w.output[0].v, &w.fact.nf[0], &w.output[0].rcm, &w.output[0].pk);
            f.tx.cells[1].cm = w.fact.cm;
        }),
        forged("a link that is made for more on the way out", &["end.link"], 2, |x, f| {
            f.cells[1].e[0] += K1;
            f.cells[1].output[0].v += K1;
            f.cells[1].seal_fact(x.su());
            f.cells[0].fact.lk_next = f.cells[1].fact.lk;
            (f.tx.cells[1].cm, f.tx.cells[1].lk) = (f.cells[1].fact.cm, f.cells[1].fact.lk);
        }),
        attack("a gate above the change", &["gate.le2"], |x| {
            let mut f = x.own(1);
            let moved = f.cells[0].output[0].v - f.cells[0].e[0];
            f.cells[0].output[0].v -= moved;
            f.cells[0].output[1].v += moved;
            x.refit(&mut f);
            let mut t = x.prove(&mut f)?;
            t.tx.token = f.session.token(x.su(), 2);
            x.w.mine(&[(&t, 0)])
        }),
        attack("gates that the proof does not open", &["in.gates"], |x| {
            let mut f = x.own(1);
            let lk = f.tx.cells[0].lk;
            f.cells[0].output[1].v += f.cells[0].output[0].v;
            (f.cells[0].output[0].v, f.cells[0].e) = (0, [0; 2]);
            x.refit(&mut f);
            (f.cells[0].fact.lk, f.tx.cells[0].lk) = (lk, lk);
            let mut t = x.prove(&mut f)?;
            t.tx.token = f.session.token(x.su(), 2);
            x.w.mine(&[(&t, 0)])
        }),
        forged("a victim's note under a commitment to the thief's policy", &["rk.open"], 1, |x, f| {
            let j = idle(f);
            let own = f.cells[0].input[j].pol;
            f.cells[0].input[j] = x.input(x.v, 0, 0, f.anchor);
            x.balance(f);
            let rk = policy_commitment(x.su(), &own, &own, &f.cells[0].rk_mask);
            (f.cells[0].fact.rk, f.tx.cells[0].rk) = (rk, rk);
            f.opened = Some([own; 2]);
        }),
        forged("a victim's note, opened by the authority proof to another policy", pick(&["close.rk"], &["cl.rk"]), 1, |x, f| {
            let j = idle(f);
            f.cells[0].input[j] = x.input(x.v, 0, 0, f.anchor);
            x.balance(f)
        }),
        attack("a victim's note under the thief's signature", &["sig.check"], |x| { let r = x.request(0, &[K1 / 2]); let mut f = x.forge(x.v, &r); f.signers[0].by = vec![(0, x.a)]; x.mine(&mut f) }),
        attack("an approval moved to another payee", &["sig.check"], |x| {
            let r = x.request(0, &[K1 / 2]);
            let mut f = x.forge(x.v, &r);
            let s = x.subject(&f);
            let m = x.masked(&f, &s);
            f.cells[0].output[1].pk = [4; 4];
            x.refit(&mut f);
            replay(x, &f, m)
        }),
        attack("an approval with another ciphertext", &["sig.check"], |x| edited(x, |t| t.cells[0].ct[0] ^= 1)),
        attack("an approval with another memo", &["sig.check"], |x| edited(x, |t| t.cells[0].mem[0] ^= 1)),
        attack("an approval with another record", &["sig.check"], |x| edited(x, |t| t.cells[0].out[0] ^= 1)),
        attack("an approval with another masked value", &["sig.check"], |x| edited(x, |t| t.cells[0].hdr[1] ^= 1)),
        attack("an approval moved to a later height", &["sig.check"], |x| {
            let r = x.request(0, &[K1 / 2]);
            let mut f = x.forge(x.v, &r);
            let s = x.subject(&f);
            let m = x.masked(&f, &s);
            x.w.empty(64);
            x.move_to(&mut f, default_height(x.w.chain.tip()));
            replay(x, &f, m)
        }),
        attack("an approval after its pinned block is replaced", &["sig.check"], |x| {
            x.w.empty(40);
            let r = x.request(0, &[K1 / 2]);
            let mut f = x.forge(x.v, &r);
            let s = x.subject(&f);
            let (m, tip) = (x.masked(&f, &s), x.w.chain.tip());
            while x.w.chain.tip() >= f.anchor - 32 { x.w.chain.undo().unwrap(); }
            x.w.wait_until(tip);
            let h = f.anchor;
            x.move_to(&mut f, h);
            replay(x, &f, m)
        }),
        attack("an approval of class 0 used as class 1", &["sig.check"], |x| {
            let r = x.request(0, &[K1 / 2]);
            let f = x.forge(x.v, &r);
            let s = x.subject(&f);
            let m = x.masked(&f, &s);
            replay(x, &f, Masked { class: 1, ..m })
        }),
        attack("an attestation used as an approval", &["sig.check"], |x| {
            let r = x.request(0, &[K1 / 2]);
            let mut f = x.forge(x.v, &r);
            f.signers[0].by = vec![(0, x.a)];
            let s = x.subject(&f);
            let mut m = x.masked(&f, &s);
            let a = crate::request::Subject::Addr(s.m[0]).digest(BRANCH, &Z, &s.rk[0], b"");
            m.quorums[0].signed[0].1 = x.sign(x.v, &f.signers[0].path, &message(&a, 1));
            replay(x, &f, m)
        }),
        quorum("one signature for a quorum of two", pick(&["close.need"], &["a.need"]), |x| vec![(x.seat(x.a), x.a)]),
        quorum("one member counted twice", pick(&["signer.order"], &["a.order"]), |x| vec![(x.seat(x.a), x.a); 2]),
        quorum("a member's seat under another member's signature", &["sig.check"], |x| {
            let mut v = vec![(x.seat(x.a), x.a), (x.seat(x.v), x.a)];
            v.sort();
            v
        }),
        attack("a stranger's key in a victim's seat", pick(&["signer.path"], &["sig.leaf"]), |x| {
            let r = x.request(0, &[K1 / 2]);
            let mut f = x.forge(x.v, &r);
            f.signers[0].policy.members = x.w.people[x.a].host.accounts[0].account.policy.members.clone();
            f.signers[0].by = vec![(0, x.a)];
            x.mine(&mut f)
        }),
        attack("a lower threshold for the same keys", pick(&["close.rk"], &["cl.rk"]), |x| {
            let r = x.request(Q, &[K1 / 2]);
            let mut f = x.forge(x.a, &r);
            f.signers[0].policy.t = 1;
            f.signers[0].by = vec![(x.seat(x.a), x.a)];
            x.mine(&mut f)
        }),
        attack("an authority proof for part of the cells", &["C3.bare.authority"], |x| {
            let mut f = x.own(2);
            f.cells[1].input[0] = x.input(x.v, 0, 0, f.anchor);
            f.cells[0].input[0] = x.input(x.a, 0, 0, f.anchor);
            for c in &mut f.cells { c.input[1].meta = Meta::output(0); c.input[1].v = 0; c.input[1].rho[0] ^= 1; }
            x.balance(&mut f);
            f.mask = Some(1);
            x.mine(&mut f)
        }),
        attack("a false proof under a seal", &["seal.input"], |x| {
            let t = x.honest(x.a, 5);
            let mut u = x.honest(x.v, 5);
            u.objects[1] = t.objects[1].clone();
            x.w.mine(&[(&u, 1)])
        }),
    ];
    if s.form == Form::Bare { v.pop(); }
    if !flat {
        v.push(attack("a party's approval of one cell stretched over two", &["sig.check"], |x| {
            let r = x.request(0, &[K1 / 2, K1 / 2]);
            let mut f = x.forge(x.v, &r);
            let s = x.subject(&f);
            f.mask = Some(1);
            let one_cell = x.masked(&f, &s);
            (f.mask, f.signers) = (None, vec![]);
            let m = Masked { quorums: one_cell.quorums, ..x.masked(&f, &s) };
            replay(x, &f, m)
        }));
        v.push(attack("two parts over one cell, and none over the other", &["join.disjoint", "C3.bare.authority"], |x| {
            let mut f = x.own(2);
            let mut t = x.prove(&mut f)?;
            let (s, p) = (x.subject(&f), x.w.prover());
            f.mask = Some(1);
            let part = p.authority(&s, &[x.masked(&f, &s)], Kind::Part, &Z)?;
            t.objects[2] = p.join(&s, &[(1, part.clone()), (1, part)], &Z)?;
            x.w.mine(&[(&t, 0)])
        }));
    }
    v
}
/// Proves the forged transaction with signatures taken from elsewhere.
fn replay<K: Kem>(x: &mut Fx<K>, f: &Forge, m: Masked) -> R<()> {
    let p = x.w.prover();
    let mut objects = f.cells.iter().map(|w| p.value(w, &Z)).collect::<R<Vec<_>>>()?;
    objects.push(p.authority(&x.subject(f), &[m], Kind::Authority, &Z)?);
    x.mine_forged(&Bundle { tx: f.tx.clone(), objects })
}
fn edited<K: Kem>(x: &mut Fx<K>, edit: fn(&mut Tx)) -> R<()> {
    let r = x.request(0, &[K1 / 2]);
    let mut f = x.forge(x.v, &r);
    let s = x.subject(&f);
    let m = x.masked(&f, &s);
    edit(&mut f.tx);
    replay(x, &f, m)
}
