// Rules A1 to A6.
fn approve<K: Kem + 'static>(s: &Setup) -> Vec<Attack<K>> {
    let mut v = vec![
        field("an unknown branch", &["A1.branch", "A1.entry", "A3.struck"], |_, s| s.plan.approve.branch = 1),
        shielding("no entry for the version", &["A1.entry"], |x, _| x.w.people[x.v].device.table.entries.clear()),
        shielding("a struck set", &["A1.struck"], |x, _| x.w.people[x.v].device.table.struck.push(1)),
        field("a class above the account's", &["A1.class"], |_, s| s.plan.approve.class = 1),
        opened("fee exponent 6", &["A1.exponent"], |_, s| { s.plan.approve.e = 6; s.plan.approve.gates = Default::default() }),
        field("an expiry off the grid", &["A1.grid"], |_, s| s.plan.approve.x.expiry += 1),
        field("a lock time", &["A1.lock"], |_, s| s.plan.approve.x.lock = 1),
        opened("weight above 80", &["A1.weight"], |_, s| { let a = &mut s.plan.approve; a.x.outs = vec![XOut::default(); 80]; a.named += 80; a.gates = Default::default() }),
        field("no cells", &["A1.cells", "A1.mask", "A2.every.ref"], |_, s| { s.plan.approve.cells.clear(); s.plan.approve.named = 0; s.plan.approve.mask = 0 }),
        attack("a cell hidden behind its digests", &["A1.whole"], |x| {
            let r = x.request(0, &[5, 5]);
            let mut s = x.build(x.v, &r);
            let i = whole(&mut s, 1).1.iter().any(|o| o.meta.amt > 0) as usize;
            let d = whole(&mut s, 1 - i).0.digests();
            s.plan.approve.cells[1 - i] = Part::Digests(d);
            s.plan.approve.named = 1;
            let taken = K1 - 5 - x.fee(2, 0);
            if i == 0 { *change(&mut s) = taken } else { whole(&mut s, 1).2[0] = Create::Own { v: taken } }
            refit(x, &mut s);
            x.press(x.v, &mut s)
        }),
        attack("five accounts", &["A1.refs.count"], |x| { let mut s = several(x, 5, 1, 5); x.press(x.v, &mut s) }),
        attack("several accounts, one above index 7", &["A1.refs.index"], |x| { let mut s = several(x, 2, 1, 9); x.press(x.v, &mut s) }),
        attack("accounts of two versions", &["A1.refs.version"], |x| {
            let s = x.w.setup.clone();
            *x = Fx::on(World::with(&s, s.rules(vec![Branch { payable: vec![1, 2], ..s.branch::<K>() }]), 5));
            let mut s = several(x, 2, 2, 0);
            x.press(x.v, &mut s)
        }),
        attack("a shared account beside a single one", &["A1.refs.single"], |x| {
            let r = Request { accounts: vec![0, Q], ..x.request(0, &[K1, K1, K1 / 2]) };
            let mut s = x.build(x.v, &r);
            x.press(x.v, &mut s)
        }),
        attack("one account named twice", &["A1.refs.distinct"], |x| {
            let r = x.request(0, &[K1]);
            let mut s = x.build(x.v, &r);
            s.plan.approve.refs.push(s.plan.approve.refs[0].clone());
            whole(&mut s, 0).1[1].r = 1;
            s.signed.push(vec![]);
            x.press(x.v, &mut s)
        }),
        asked("an input opened as a smaller note", &["A2.nullifier"], |_, s| *change(s) -= K1 / 4, |_, s| { let j = real(s); whole(s, 0).1[j].meta.amt -= K1 / 4 }),
        opened("an input of 2^51", &["A2.range"], |_, s| { let j = real(s); whole(s, 0).1[j].meta.amt = MAX_VALUE; *change(s) += MAX_VALUE / 2; if let Create::Pay { v, .. } = &mut whole(s, 0).2[1] { *v += MAX_VALUE / 2 - K1 } }),
        opened("an input of mode 2", &["A2.mode"], |_, s| { let j = real(s); let o = &mut whole(s, 0).1[j]; (o.v, o.meta) = (K1, Meta { mode: 2, ..Meta::output(0) }) }),
        opened("a dummy of the host's choice", &["A2.dummy"], |_, s| { let j = 1 - real(s); whole(s, 0).1[j].rho = [1; 4] }),
        attack("a signature for an account that the cells do not show", &["A2.every.ref"], |x| {
            let r = x.request(0, &[5]);
            let mut s = x.build(x.v, &r);
            s.plan.approve.refs.push(Ref::Single(KeyPath::single(1, 1)));
            s.signed.push(vec![]);
            x.press(x.v, &mut s)
        }),
        opened("change of 2^51", &["A3.range"], |_, s| *change(s) = MAX_VALUE),
        attack("a payment at output 0", &["A3.position"], |x| {
            let r = x.request(0, &[5, 5]);
            let mut s = x.build(x.v, &r);
            whole(&mut s, 1).2.swap(0, 1);
            refit(x, &mut s);
            x.press(x.v, &mut s)
        }),
        field("a payee of another KEM's branch", &["A3.kem"], |x, _| {
            let d = &mut x.w.people[x.v].device;
            let mut b = d.table.rules.branches.clone();
            b[0].dk[0] ^= 1;
            d.table.rules = x.w.setup.rules(b).into();
        }),
        opened("an address of another network", &["address.net", "address.check"], |_, s| payee(s).net ^= 1),
        opened("an address of another KEM", &["address.kem", "address.check"], |_, s| payee(s).byte ^= 1),
        opened("an address of a version that is not payable", &["address.version", "address.check"], |_, s| payee(s).ver = 2),
        opened("an address with a wrong checksum", &["address.check"], |_, s| payee(s).check[0] ^= 1),
        field("a payment to another key than shown", &["A3.pay.cm"], |_, s| whole(s, 0).0.cm[1] = [1; 4]),
        field("a payment that the payee cannot value", &["A3.pay.hdr"], |_, s| whole(s, 0).0.hdr[1] ^= 1),
        field("a payment that the payee cannot find", &["A3.pay.ct"], |_, s| whole(s, 0).0.ct[0] ^= 1),
        field("a false record", &["A3.pay.out"], |_, s| whole(s, 0).0.out[0] ^= 1),
        field("another memo than shown", &["A3.pay.mem"], |_, s| whole(s, 0).0.mem[0] ^= 1),
        field("change to another key", &["A3.own.cm"], |_, s| whole(s, 0).0.cm[0] = [1; 4]),
        field("change that a scan cannot find", &["A3.own.hdr"], |_, s| whole(s, 0).0.hdr[0] ^= 1),
        attack("change to an account that spends nothing", &["A3.home"], |x| {
            let mut s = several(x, 1, 1, 1);
            s.plan.approve.refs.push(Ref::Single(KeyPath::single(1, 0)));
            s.signed.push(vec![]);
            s.plan.approve.home = 1;
            let j = 1 - real(&mut s);
            let (n, bl) = dummy(x.su(), &x.w.people[x.v].host.accounts[0].account.fvk, &whole(&mut s, 0).0.rk, j);
            whole(&mut s, 0).1[j] = Spend { r: 1, rho: n.rho, rcm: n.rcm, bl, ..Default::default() };
            refit(x, &mut s);
            x.press(x.v, &mut s)
        }),
        opened("gates on a payment", &["A3.position", "A4.own"], |_, s| whole(s, 0).2.swap(0, 1)),
        field("other gates than shown", &["A4.gates"], |_, s| whole(s, 0).0.lk = [1; 4]),
        opened("a gate between the rungs", &["A4.rungs"], |_, s| s.plan.approve.gates[1].0 += 1),
        opened("a gate above the change", &["A4.cap"], |_, s| { let c = *change(s); *change(s) = 0; if let Create::Pay { v, .. } = &mut whole(s, 0).2[1] { *v += c } }),
        opened("a transparent output with no address", &["A4.address"], |_, s| {
            let a = &mut s.plan.approve;
            (a.x.outs, a.named, a.gates) = (vec![XOut { kind: 1, ..Default::default() }], 2, Default::default());
        }),
        shielding("a coin signed under a slow class", &["A1.class", "A4.inputs.class"], |_, s| s.plan.approve.class = 1),
        shielding("a coin with a script of another kind", &["A4.inputs.kind"], |_, s| s.plan.approve.prev[0].kind = 1),
        shielding("a coin of another seed", &["A4.inputs.key"], |x, s| s.plan.approve.prev[0] = x.coin_a.prev),
        attack("a coin into a shared account", &["A4.inputs.home", "A4.inputs.key"], |x| {
            let r = Request { accounts: vec![Q], coins: vec![x.coin_v], ..Default::default() };
            let mut s = x.build(x.v, &r);
            x.press(x.v, &mut s)
        }),
        attack("a coin beside another account's first action", &["A4.inputs.first"], |x| {
            let other = without(&[], || x.w.single(x.v, 1, 1));
            x.w.fund(x.v, other, &[3 * K1]);
            x.w.ripen();
            let r = Request { accounts: vec![0, other], coins: vec![x.coin_v], ..x.request(0, &[3 * K1 + K1 / 2]) };
            let mut s = x.build(x.v, &r);
            let (n, bl) = dummy(x.su(), &x.w.people[x.v].host.accounts[0].account.fvk, &whole(&mut s, 0).0.rk, 1);
            let o = whole(&mut s, 0).1;
            (o[0], o[1]) = (o[1].clone(), Spend { r: 0, rho: n.rho, rcm: n.rcm, bl, ..Default::default() });
            refit(x, &mut s);
            x.press(x.v, &mut s)
        }),
        opened("change lowered by one", &["A5.rest"], |_, s| *change(s) -= 1),
        field("fewer lines than announced", &["A6.lines"], |_, s| s.plan.approve.named += 1),
        attack("a fault in one run of the signer", &["A6.twice"], |x| faulty(x, false)),
    ];
    if s.design.flat() {
        v.push(opened("a stuck random source", &["draw.repeat"], |x, s| { x.w.people[x.v].device.stuck = true; x.press(x.v, &mut s.clone()).unwrap() }));
        v.push(attack("a fault in both runs of the signer", &["A6.verify"], |x| faulty(x, true)));
    } else {
        v.push(field("a mask beyond the cells", &["A1.mask"], |_, s| s.plan.approve.mask = 3));
        v.push(opened("a payee whose version is struck", &["A3.struck"], |x, s| {
            let to = without(&[], || { let a = x.w.single(x.m, 2, 0); x.w.address(x.m, a) });
            *payee(s) = to;
            let t = &mut x.w.people[x.v].device.table;
            t.rules = x.w.setup.rules(vec![Branch { payable: vec![1, 2], ..t.rules.branches[0].clone() }]).into();
            (t.entries[1].2, t.struck) = (2, vec![2]);
        }));
    }
    v
}
/// A signer whose second run, or every run, is disturbed. With one run, the disturbed signature still verifies.
struct Faulty(std::sync::Arc<dyn scheme::Scheme>, bool, std::sync::atomic::AtomicU64);
impl scheme::Scheme for Faulty {
    fn kd(&self, k: &Root) -> Dg { self.0.kd(k) }
    fn sign(&self, k: &Root, msg: &Dg, s: &scheme::Session) -> Option<Signature> {
        let mut x = self.0.sign(k, msg, s)?;
        if self.1 || self.2.fetch_add(1, std::sync::atomic::Ordering::Relaxed) == 1 { x[0] ^= 2; }
        Some(x)
    }
    fn verify(&self, kd: &Dg, msg: &Dg, reply: &[u64]) -> bool { self.0.verify(kd, msg, reply) }
}
fn faulty<K: Kem>(x: &mut Fx<K>, both: bool) -> R<()> {
    x.w.people[x.v].device.scheme = std::sync::Arc::new(Faulty(x.w.setup.scheme.clone(), both, 0.into()));
    let r = x.request(0, &[5]);
    let mut s = x.build(x.v, &r);
    x.press(x.v, &mut s)
}
