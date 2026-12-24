//! A malicious payer or prover against the scan and against disclosures.
use super::*;
use crate::{device::AttestOpening, flows::disclose, notes::*, request::{self, Spend}};

/// A payment to the victim whose envelope the attacker edits. Wins if the victim's view passes the test.
fn paid<K: Kem + 'static>(name: E, checks: &[E], e: fn(&mut Fx<K>, &mut Forge, &Address), won: fn(&crate::scan::Owned) -> bool) -> Attack<K> {
    attack(name, checks, move |x| {
        let r = Request { accounts: vec![0], pays: vec![x.w.payment(x.v, 0, 5)], ..Default::default() };
        let mut f = x.forge(x.a, &r);
        e(x, &mut f, &r.pays[0].to);
        x.mine(&mut f)?;
        x.w.sync(x.v);
        let tip = x.w.chain.tip();
        wins(x.w.people[x.v].host.view.notes.iter().any(|n| n.height == tip && won(n)))
    })
}
/// The note key of the forged payment.
fn key<K: Kem>(x: &Fx<K>, f: &Forge, to: &Address) -> (Dg, Dg, kem::Seed) {
    let (c, ovk) = (&f.tx.cells[0], x.w.people[x.a].host.accounts[0].account.fvk.ovk);
    let ad = action_label(&c.nf[1], &c.rk, 1);
    let seed = payer_seed::<K>(x.su(), &ovk, &ad, &to.short(), &Z);
    (K::note_key(&K::note_seed(&seed, &ad), &ad, &to.d, &to.pk), ad, seed)
}
/// The attacker proves a statement about its own mined payment or address, and presents it for another.
fn payer<K: Kem>(x: &mut Fx<K>, p: usize) -> (request::Subject, crate::scan::Owned, Cell) {
    let t = x.honest(p, 5);
    x.w.mine(&[(&t, 0)]).unwrap();
    let (cell, n) = (t.tx.cells[0].clone(), first_note(x, p));
    let a = (cell.nf[1] == n.nf) as usize;
    (request::Subject::Payer { txid: t.tx.txid(), a: a as u64, nf: n.nf, cm: cell.cm[a], cell: cell.digests() }, n, cell)
}
fn first_note<K: Kem>(x: &Fx<K>, p: usize) -> crate::scan::Owned { x.w.people[p].host.view.notes.iter().find(|n| n.account == 0).unwrap().clone() }
fn spend(n: &crate::scan::Owned) -> Spend { Spend { r: 0, v: n.note.v, rho: n.note.rho, rcm: n.note.rcm, bl: n.bl, meta: n.meta } }
const NU: Dg = [7; 4];
const TEXT: &[u8] = b"for Carol";
/// Discloses with the device's tests deleted, as a holder of its own seed can.
fn freely<K: Kem>(x: &mut Fx<K>, s: &request::Subject, what: Shadowed, o: AttestOpening) -> R<Disclosure> {
    let off: Vec<E> = base::seen().into_iter().filter(|n| !base::on(n)).chain(["attest.nullifier", "attest.cell", "attest.address"]).collect();
    without(&off, || disclose(&mut x.w, x.a, s, what, o))
}

pub fn list<K: Kem + 'static>(_: &Setup) -> Vec<Attack<K>> {
    let mut v = vec![
        paid("credit for more than the note holds", &["open.cm"], |_, f, _| f.tx.cells[0].hdr[1] ^= 1 << 40, |n| n.value() > 5),
        paid("a memo that the payer did not seal", &["memo.tag"], |_, f, _| f.tx.cells[0].mem[16] ^= 1, |n| n.memo.is_some()),
        attack("credit for a note of 2^51", &["out.v", "open.bits"], |x| {
            let r = Request { accounts: vec![0], pays: vec![x.w.payment(x.v, 0, 5)], ..Default::default() };
            let mut f = x.forge(x.a, &r);
            let (k, su) = (key(x, &f, &r.pays[0].to).0, x.su());
            let (n, _, hdr) = make(su, &k, &r.pays[0].to.pk, MAX_VALUE, &f.tx.cells[0].nf[1]);
            f.cells[0].output[1] = value::Output { v: n.v, rcm: su.ex("cm", &n.rcm), pk: n.pk };
            f.tx.cells[0].hdr[1] = hdr;
            x.balance(&mut f);
            x.mine(&mut f)?;
            wins(x.w.balance(x.v, 0) >= MAX_VALUE)
        }),
        attack("change worth less than its deduction", &["C4.token.opens", "open.amt"], |x| {
            let r = Request { waive_reserve: true, ..x.request(0, &[2 * K1 - x.fee(1, 0)]) };
            let mut t = without(&[], || x.w.pay(x.v, &r, &[x.v]).unwrap());
            t.tx.token.j = 1;
            x.w.mine(&[(&t, 0)])?;
            wins(x.w.balance(x.v, 0) > 0)
        }),
        attack("credit under a version that is not payable", &["in.payable"], |x| {
            let a = without(&[], || x.w.single(x.v, 2, 0));
            x.w.fund(x.v, a, &[K1]);
            wins(x.w.balance(x.v, a) > 0)
        }),
        attack("a proof of delivery for another ciphertext", &["delivered.ct"], |x| {
            let to = x.w.address(x.v, 0);
            let r = Request { accounts: vec![0], pays: vec![Payment { to: to.clone(), v: 5, text: vec![], record: true }], ..Default::default() };
            let f = x.forge(x.a, &r);
            let ((_, ad, seed), c) = (key(x, &f, &to), &f.tx.cells[0]);
            let p = Place { ad, rho: c.nf[1], cm: c.cm[1], hdr: Some(c.hdr[1]), meta: Meta::output(0) };
            let tv = x.w.rules.tv(1);
            wins(delivered::<K>(x.su(), |_| tv, &to.fingerprint::<K>(x.su(), &tv.unwrap()), &to, &seed, &K::fill(&Z), &p).is_some())
        }),
        attack("a proof of delivery under the payer's own KEM key", &["delivered.shown"], |x| {
            let (shown, tv) = (x.w.address(x.v, 0), x.w.rules.tv(1).unwrap());
            let mut to = Address { pk: shown.pk, ..x.w.address(x.a, 0) };
            to.check = bytes(&to.fingerprint::<K>(x.su(), &tv))[..16].try_into().unwrap();
            let r = Request { accounts: vec![0], pays: vec![Payment { to: to.clone(), v: 5, text: vec![], record: true }], ..Default::default() };
            let f = x.forge(x.a, &r);
            let ((_, ad, seed), c) = (key(x, &f, &to), &f.tx.cells[0]);
            let p = Place { ad, rho: c.nf[1], cm: c.cm[1], hdr: Some(c.hdr[1]), meta: Meta::output(0) };
            wins(delivered::<K>(x.su(), |_| Some(tv), &shown.fingerprint::<K>(x.su(), &tv), &to, &seed, &c.ct, &p).is_some())
        }),
        attack("a payer proof for an action that is not in the transaction", &["payer.action"], |x| {
            let (mut s, n, c) = payer(x, x.a);
            if let request::Subject::Payer { cm, .. } = &mut s { *cm = [1; 4] }
            let d = freely(x, &s, Shadowed::Note(n.clone()), AttestOpening::Payer(spend(&n), c))?;
            one(check_disclosure::<K>(&x.w.chain, &s, &NU, TEXT, None, &d))
        }),
        attack("a payer proof for a victim's payment", &["payer.nullifier"], |x| {
            let ((s, _, c), n) = (payer(x, x.v), first_note(x, x.a));
            let d = freely(x, &s, Shadowed::Note(n.clone()), AttestOpening::Payer(spend(&n), c))?;
            one(check_disclosure::<K>(&x.w.chain, &s, &NU, TEXT, None, &d))
        }),
        attack("an address proof for a victim's fingerprint", &["addr.fingerprint"], |x| {
            let (own, s) = (x.w.address(x.a, 0), request::Subject::Addr([1; 4]));
            let d = freely(x, &s, Shadowed::Address(own.d), AttestOpening::Addr(own.d))?;
            one(check_disclosure::<K>(&x.w.chain, &s, &NU, TEXT, Some(&own), &d))
        }),
        attack("an address proof on the prover's own tree", &["addr.root"], |x| {
            let (own, to) = (x.w.address(x.a, 0), x.w.address(x.v, 0));
            let s = request::Subject::Addr(to.fingerprint::<K>(x.su(), &x.w.rules.tv(1).unwrap()));
            let d = freely(x, &s, Shadowed::Address(own.d), AttestOpening::Addr(own.d))?;
            one(check_disclosure::<K>(&x.w.chain, &s, &NU, TEXT, Some(&to), &d))
        }),
        attack("an address proof that spends nothing", &["addr.out"], |x| {
            let to = x.w.address(x.v, 0);
            let s = request::Subject::Addr(to.fingerprint::<K>(x.su(), &x.w.rules.tv(1).unwrap()));
            let root = imaginary(x.su(), x.w.chain.next(), &to.pk, &s, &NU, TEXT).2;
            let d = freely(x, &s, Shadowed::Nothing(root), AttestOpening::Addr([0; 16]))?;
            one(check_disclosure::<K>(&x.w.chain, &s, &NU, TEXT, Some(&to), &d))
        }),
        attack("a disclosure with a false value proof", &["shadow.value"], |x| disclosed(x, |d| d.value[9] ^= 1)),
        attack("a disclosure with no attestation", &["shadow.authority"], |x| disclosed(x, |d| d.authority.truncate(9))),
    ];
    if K::NAME == "toy" {
        v.push(paid("credit at a ciphertext made for another label", &["dk.zero", "in.dec"], |x, f, to| {
            let other = K::enc(&to.d, &to.sg, &to.ek, &key(x, f, to).2, &Z);
            f.tx.cells[0].ct[..K::CT - 16].copy_from_slice(kem::bulk(&other));
        }, |_| true));
    }
    if K::REENCRYPTS {
        v.push(attack("a server's answer for another ciphertext", &["credit.bulk"], |x| {
            let r = Request { accounts: vec![0], pays: vec![x.w.payment(x.v, 0, 5)], ..Default::default() };
            let f = x.forge(x.a, &r);
            let ((_, ad, seed), c) = (key(x, &f, &r.pays[0].to), &f.tx.cells[0]);
            let p = Place { ad, rho: c.nf[1], cm: c.cm[1], hdr: Some(c.hdr[1]), meta: Meta::output(0) };
            wins(credit(&x.w.people[x.v].host.accounts[0].ivk, &seed, kem::dx(&c.ct), &Z, &p).is_some())
        }));
    }
    v
}
fn disclosed<K: Kem>(x: &mut Fx<K>, e: fn(&mut Disclosure)) -> R<()> {
    let own = x.w.address(x.a, 0);
    let s = request::Subject::Addr(own.fingerprint::<K>(x.su(), &x.w.rules.tv(1).unwrap()));
    let mut d = disclose(&mut x.w, x.a, &s, Shadowed::Address(own.d), AttestOpening::Addr(own.d))?;
    e(&mut d);
    one(check_disclosure::<K>(&x.w.chain, &s, &NU, TEXT, Some(&own), &d))
}
