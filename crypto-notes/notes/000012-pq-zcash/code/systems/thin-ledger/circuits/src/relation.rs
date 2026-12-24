//! The inner relation (B.6): pay, work and fund circuits.
use crate::{gadget::*, hash::*, path::*, rules::*, swap, *};
use auth::{hypertree::MAIN, Hint, Sig, TY_DIRECT};
use prover::circuit::*;

pub const WORK: u64 = 0;
pub const PAY: u64 = 1;
pub const FUND: u64 = 2;
#[derive(Clone, Copy, Debug)]
pub enum Proof {
    Pay { outputs: usize },
    Fund { outputs: usize },
    Work { steps: usize },
}

#[derive(Clone, Default)]
pub struct AccountWit {
    pub root: Dg,
    pub ak: [Dg; 2],
    pub first: u64,
    pub asset: u64,
    /// nk, interval, path
    pub keys: Vec<(Dg, u64, base::Path)>,
}
#[derive(Clone, Copy, Default, PartialEq)]
pub enum Kind {
    #[default]
    Note,
    Fact,
    Port,
    Carrier,
    Leg,
}
#[derive(Clone, Default)]
pub struct OutWit {
    pub kind: Kind,
    /// rcm and pk, or r
    pub open: Vec<u64>,
    pub value: u64,
    pub carrier: Dg,
    pub carrier_epoch: u64,
    pub sigma_index: Vec<u64>,
    pub path: base::Path,
    pub earlier: bool,
}
#[derive(Clone, Default)]
pub struct Wit {
    pub x: Vec<u64>,
    pub roots: [Dg; 2],
    /// branch, beta_e, beta_(e-1), e, unit
    pub epoch: Vec<u64>,
    pub account: AccountWit,
    pub init: [u64; 3],
    pub long: Vec<LongWit>,
    pub runs: [RunWit; 2],
    pub r: Dg,
    pub child: Option<u64>,
    pub advance: bool,
    pub use_back: bool,
    pub new_hold: bool,
    pub keys: [usize; 2],
    /// d, rcm, v, asset
    pub received: Vec<u64>,
    pub outs: Vec<OutWit>,
    pub salt: Dg,
    pub cap: u64,
    pub expiry: u64,
    pub sigs: Vec<Sig>,
    pub swap: swap::Wit,
    pub simulate: Option<(Dg, [u64; 8])>,
}

fn account(x: &mut Gx, w: &AccountWit, n: usize) -> (Account, Vec<Kv>) {
    let (ak, pol) = x.chain(POL, &free(8), &w.ak.concat());
    let (o, a) = x.chain(ACCT, &[free(4), some(&[&pol]), free(2)].concat(), &cat(&[&w.root, &[w.first, w.asset]]));
    let keys = (0..n)
        .map(|i| {
            let (nk, _, path) = w.keys.get(i).cloned().unwrap_or_default();
            let (nk, leaf) = x.chain(NK, &free(4), &nk);
            let (digits, root) = x.climb(KEYTREE, &leaf, &path, KEYS);
            x.eq("key.root", &root, &o[..4]);
            let mut terms = digits
                .iter()
                .enumerate()
                .map(|(j, d)| d.0.scale(16 * 3u64.pow(j as u32)).xor(&d.1.scale(32 * 3u64.pow(j as u32))));
            let first = terms.next().unwrap();
            let interval = terms.fold(first, |s, t| x.add(&s, &t, &zero()));
            [&x.chain_of(KAPPA, &[&nk, &a])[..], &[interval]].concat()
        })
        .collect();
    (Account { a, first: o[8].clone(), asset: o[9].clone(), keys }, ak)
}
/// What the outputs need from the rest of the circuit.
struct Env<'a> {
    roots: &'a Roots,
    fact: Option<&'a Dv>,
    port: &'a [Kv],
    bd: &'a [Kv],
    asset: &'a Kv,
}
/// Checks the outputs and the carrier rule; returns their total value and their words of the effect.
fn outputs(x: &mut Gx, p: &Params, env: &Env, z: &[Kv], w: &Wit, leg: Option<&swap::Made>) -> (Kv, Vec<Kv>) {
    let (mut total, mut effect, z4) = (zero(), vec![], zeros(4));
    for (o, z) in z.chunks(4).enumerate() {
        let ow = w.outs.get(o).cloned().unwrap_or_default();
        let leg = leg.filter(|_| o == 0);
        let kinds = [Kind::Fact, Kind::Port, Kind::Carrier, Kind::Leg];
        let n = if env.fact.is_none() { 0 } else { 3 + leg.is_some() as usize };
        let mut g = x.choice(kinds.iter().position(|k| *k == ow.kind), n);
        g.resize(4, zero());
        let is_note = x.not(&sum(&[&g[0], &g[1], &g[2], &g[3]]));
        let mut uses = vec![Use { gate: &is_note, tweak: x.k(link(CM, 0, false)), wires: [some(&[&z4]), free(8)].concat() }];
        if let Some(f) = env.fact {
            uses.push(Use { gate: &g[0], tweak: x.k(link(ST, 0, true)), wires: [some(&[&z4]), free(4), some(&[f])].concat() });
            uses.push(Use { gate: &g[2], tweak: x.k(link(CAR, 0, true)), wires: some(&[&z4, env.bd]) });
        }
        if let Some(l) = leg {
            x.eq("leg.gate", &g[3..], &[l.gate.clone()]);
            uses.push(Use { gate: &g[3], tweak: x.k(app(CO, 0)).xor(&l.side), wires: some(&[&z4, &l.deal, &l.q]) });
        }
        let first = x.shared("out.open", &uses, &ow.open).1;
        let t = x.k(link(CM, 1, true));
        let (i, cm) = x.call(&t, &[some(&[&first]), free(1), some(&[&[env.asset.clone()]])].concat(), &[ow.value]);
        let opened = x.sel(&is_note, &first, &cm);
        let not_port = x.not(&g[1]);
        x.eq_if("out.value", &not_port, z, &opened);
        x.eq_if("out.port", &g[1], z, env.port);
        x.nonzero_if("port.nonzero", &g[1], env.port);
        x.below("out.range", &i[4], 51);
        let mut v = x.mul(&is_note, &i[4]);
        if let Some(l) = leg {
            v = v.xor(&l.gives);
        }
        total = x.add(&total, &v, &zero());
        x.count("outputs");
        // carrier rule; a leg that uses Last shows its partner's word with the same calls
        let used = x.hinted("carrier", ow.carrier != Z);
        let (zc, ec, used) = (x.words(&ow.carrier), x.word(ow.carrier_epoch), x.bit(used));
        let unused = x.not(&used);
        x.zero_if("carrier.off", &unused, &[&zc[..], &[ec.clone()]].concat());
        let (target, on) = match leg {
            Some(l) => {
                x.implies("last.alone", &l.last, &unused);
                (x.sel(&l.last, &zc, &l.partner), used.xor(&l.last))
            }
            None => (zc.clone(), used.clone()),
        };
        let t = x.k(app(WORD, 0));
        let (i, word) = x.call(&t, &[free(4), some(&[&target, &[zero()]]), free(1)].concat(), &ow.sigma_index);
        x.nonzero_if("word.nonzero", &on, &word);
        let r = read(
            x,
            p,
            Start { debit: &zero(), credit: &on, g: &zero(), absent: None },
            &word,
            &zero(),
            &ow.path,
            None,
            env.roots,
        );
        x.eq_if("word.key", &on, &i[..4], &r.sigma);
        let earlier = x.bit(ow.earlier);
        let seen = x.mul(&used, &r.epoch);
        let upto = x.add(&seen, &zero(), &earlier);
        x.eq_if("carrier.epoch", &used, &[upto], &[ec.clone()]);
        x.below("carrier.range", &ec, 16);
        if let Some(l) = leg {
            x.le_if("last.deadline", &l.last, &r.position, &l.deadline);
        }
        let shown = x.not(&g[0].xor(&g[1]));
        effect.extend(x.sel(&shown, &z4, z));
        effect.extend(zc);
        effect.push(sum(&[&ec, &g[0].xor(&g[1]).scale(1 << 16), &g[2].scale(2 << 16), &g[3].scale(3 << 16)]));
        x.count("carrier rule");
    }
    (total, effect)
}

/// Builds the circuit; returns the number of calls for each of its parts.
pub fn relation(c: &mut Cx, p: &Params, shape: Proof, w: &Wit) -> Vec<(&'static str, usize)> {
    let mut gx = Gx::new(c);
    let x = &mut gx;
    let (mode, omega) = match shape {
        Proof::Pay { outputs } => (PAY, outputs),
        Proof::Fund { outputs } => (FUND, outputs),
        Proof::Work { .. } => (WORK, 1),
    };
    let mut words = w.x.clone();
    words.resize(48 + 8 * (omega / 2), 0);
    let (mut s, mut digest) = (vec![], dv(&zeros(4)));
    for (i, b) in words.chunks(8).enumerate() {
        let t = x.k(if i < 6 { link(STMT, i, false) } else { more((omega + 11 - 2 * i) as u64) });
        let (input, out) = x.call(&t, &[some(&[&digest]), free(8)].concat(), b);
        s.extend_from_slice(&input[4..]);
        digest = out;
    }
    // word 0 holds class, mode, omega, five flags (first, last, fund, ext, bk) and the anchor's height
    let height = x.and(&s[0], !0 << 32);
    let head = x.k(mode << 8 | if mode == WORK { 0 } else { (omega as u64) << 16 });
    let flags = x.bits(&shr(&sum(&[&s[0], &height, &head]), 24), 5);
    let height = shr(&height, 32);
    let (public, back, rec, tag, state, port, group, shown, bd, received) =
        (&s[1], &s[2], &s[3], &s[12..16], &s[16..20], dv(&s[20..]), &s[24..28], &s[28..32], &s[32..36], &s[40..44]);
    let z = [&s[36..40], &s[48..48 + 4 * (omega - 1)]].concat();
    x.eq("statement.zero", &[&s[44..48], &s[48 + 4 * (omega - 1)..]].concat(), &zeros(12));
    let (o, an) = x.chain(AN, &[free(8), some(&[&[height.clone()]])].concat(), &w.roots.concat());
    x.eq("anchor", &an, &s[8..12]);
    let roots = Roots { forest: dv(&o), dir: dv(&o[4..]) };
    let (ep, epd) = x.chain(EP, &free(14), &w.epoch);
    x.eq("epoch", &epd, &s[4..8]);
    let (branch, beta, beta_before, e, unit) = (&ep[..4], &ep[4..8], &ep[8..12], &ep[12], &ep[13]);
    let one = x.k(1);
    x.count("statement, anchor and epoch");
    let (salt, cap, expiry, last_epoch) =
        (x.words(&w.salt), x.word(w.cap), x.word(w.expiry), x.bit(w.epoch.get(12) == Some(&w.expiry)));
    if mode != WORK {
        let limit = e.scale(1 << 12).xor(&x.k(64));
        let late = x.sub(&height, &limit).1;
        x.eq("flag.back", &[x.not(&late)], &flags[4..]);
        x.eq("flag.fund", &[x.k((mode == FUND) as u64)], &flags[2..3]);
        let early = x.not(&last_epoch);
        let upto = x.add(e, &zero(), &early);
        x.eq("expiry", &[upto], &[expiry.clone()]);
    }
    match shape {
        Proof::Work { steps } => {
            let (acct, _) = account(x, &w.account, 7);
            x.count("account and keys");
            let mut f = Fact::init(x, p, w.init[0], w.init[1], w.init[2]);
            for i in 0..=steps {
                long(x, p, &acct, &roots, &port, &mut f, &w.long.get(i).cloned().unwrap_or_default(), true, None);
            }
            x.count("steps");
            let h = f.digest(x, &acct.a);
            let st = x.chain(ST, &[free(4), some(&[&h])].concat(), &w.r).1;
            x.eq("state", &st, state);
            x.eq("statement.zero", &[&flags[..], &s[1..4], tag, &s[24..44]].concat(), &zeros(32));
            x.count("new fact");
        }
        Proof::Fund { .. } => {
            let (total, effect) = outputs(x, p, &Env { roots: &roots, fact: None, port: &port, bd, asset: &zero() }, &z, w, None);
            let balance = x.c.alu(&total, public, &zero()).0;
            x.eq("balance", &[balance], &[zero()]);
            let eff = x.chain_of(EFF, &[&[head, zero(), cap.clone(), expiry], &salt, bd, &effect]);
            x.eq("effect", &eff, shown);
            x.eq("statement.zero", &[&[cap, rec.clone(), back.clone()], tag, state, &port, received].concat(), &zeros(19));
            x.count("effect and message");
        }
        Proof::Pay { .. } => {
            let (acct, ak) = account(x, &w.account, 2);
            x.count("account and keys");
            let mut f = Fact::init(x, p, w.init[0], w.init[1], w.init[2]);
            for i in 0..4 {
                let lw = w.long.get(i).cloned().unwrap_or_default();
                if p.swap && i == 3 {
                    swap::claim(x, p, &acct, &roots, &port, &mut f, &lw, &w.swap);
                } else {
                    long(x, p, &acct, &roots, &port, &mut f, &lw, false, None);
                    x.count("four long steps");
                }
                if i % 2 == 0 {
                    short_run(x, p, &acct, &roots, &mut f, &w.runs[i / 2]);
                    x.count("two runs of short steps");
                }
            }
            x.below("genesis", &acct.first, 15);
            x.eq("genesis", &[f.from.clone()], &[acct.first.scale(1 << 48)]);
            // the slot, its tag and its record
            let (is_child, use_back, advance, new_hold) =
                (x.bit(w.child.is_some()), x.bit(w.use_back), x.bit(w.advance), x.bit(w.new_hold));
            let main = x.not(&is_child);
            let n = x.sel1(&is_child, &f.n, &f.hn);
            let c = x.word(base::hint("child", &[w.child.unwrap_or(0)])[0]);
            let code = x.add(&c, &zero(), &is_child);
            x.zero_if("child.off", &main, &[c.clone(), advance.clone()]);
            x.zero_if("child.plain", &is_child, &[use_back.clone(), new_hold.clone(), f.he.xor(e)]);
            x.le_if("child.range", &is_child, &code, &f.k);
            x.eq_if("child.next", &advance, &[c], &[f.done.clone()]);
            let reached = x.add(&f.e, &zero(), &use_back);
            x.eq_if("main.slot", &main, &[reached], &[e.clone()]);
            x.implies("back.flag", &use_back, &flags[4]);
            let kappa = key_for(x, &acct, &one, e, w.keys[0]);
            let mk = x.hash(app(MK, 0), &[&kappa, beta, &[e.clone()]]);
            let own = x.hash(app(TAG, 0), &[&mk, &[e.clone(), n.clone(), code.clone()]]);
            x.eq("tag", &own, tag);
            let nu = x.and(&bd[0], 0xffff_ffff);
            let pad = x.hash(app(PAD, 0), &[&mk, &[e.clone(), n.clone(), code.clone(), nu]]);
            let entry = decode_entry(x, p, rec, &pad[0], unit);
            x.eq("record.format", &[entry.filed.clone()], &[zero()]);
            let kappa = key_for(x, &acct, &use_back, &f.e, w.keys[1]);
            let mk = x.hash(app(MK, 0), &[&kappa, beta_before, &[f.e.clone()]]);
            let before = x.hash(app(TAG, 0), &[&mk, &[f.e.clone(), f.n.clone()]]);
            let prefix = x.and(&before[3], p.back);
            x.eq_if("back.prefix", &use_back, &[prefix], &[back.clone()]);
            x.count("tag, pad and back");
            // a note received from the previous part of the unit
            let got = x.bit(w.received.len() > 0);
            let none = x.not(&got);
            let r = [&w.received[..], &[0; 10]].concat();
            let pk = x.chain(PK, &[free(4), some(&[&acct.a])].concat(), &r).1;
            let (i, cm) = x.chain(CM, &[free(4), some(&[&pk]), free(1), some(&[&[zero()]])].concat(), &r[4..]);
            x.eq_if("received", &got, &cm, received);
            x.zero_if("received", &none, received);
            let v_in = x.mul(&got, &i[8]);
            x.count("received note");
            let made = p.swap.then(|| swap::make(x, &acct, branch, beta, e, tag, &entry, &w.swap));
            if p.swap {
                x.zero_if("second.asset", &entry.bit, &[public.clone(), is_child.clone()]);
                x.nonzero_if("second.asset", &entry.bit, &[acct.asset.clone(), zero(), zero(), zero()]);
            } else {
                x.eq("second.asset", &[entry.bit.clone()], &[zero()]);
            }
            // the account can afford the spend
            x.zero_if("child.plain", &is_child, &[entry.k.clone()]);
            x.le_if("child.budget", &is_child, &entry.cost[0], &f.budget);
            let charge = x.add(&entry.cost[0], &entry.reserved, &zero());
            let charge = x.mul(&main, &charge);
            let due = x.add(&f.debit[0], &charge, &zero());
            let mut have = x.add(&f.credit[0], &v_in, &zero());
            if let Some(m) = &made {
                have = x.add(&have, &m.proceeds[0], &zero());
                f.debit[1] = x.add(&f.debit[1], &entry.cost[1], &zero());
                let have = x.add(&f.credit[1], &m.proceeds[1], &zero());
                x.le_if("afford.second", &one, &f.debit[1], &have);
            }
            x.le_if("afford", &one, &due, &have);
            let left = x.sub(&f.budget, &entry.cost[0]).0;
            let refund = x.mul(&advance, &left);
            let (d, ok) = x.sub(&due, &refund);
            x.eq("underflow", &[ok], &[one.clone()]);
            f.debit[0] = d;
            f.done = x.add(&f.done, &zero(), &advance);
            f.set_hold(x, &new_hold, &[e.clone(), n.clone(), entry.k.clone(), entry.budget.clone(), zero()]);
            f.e = x.sel1(&main, &f.e, e);
            f.n = x.add(&f.n, &zero(), &main);
            let h = f.digest(x, &acct.a);
            let st = x.chain(ST, &[free(4), some(&[&h])].concat(), &w.r).1;
            x.eq("state", &st, state);
            x.count("new fact");
            let asset = x.mul(&entry.bit, &acct.asset);
            let (total, effect) =
                outputs(x, p, &Env { roots: &roots, fact: Some(&h), port: &port, bd, asset: &asset }, &z, w, made.as_ref());
            x.below("public.range", public, 51);
            let total = x.add(&total, public, &zero());
            x.le_if("balance", &one, &total, &entry.amount);
            x.le_if("fee.cap", &one, &entry.fee, &cap);
            let eff = x.chain_of(EFF, &[&[head, entry.plain.clone(), cap, expiry], &salt, bd, &effect]);
            let grouped = x.hinted("grouped", group.iter().any(|g| g.v() != 0));
            let grouped = x.bit(grouped);
            let alone = x.not(&grouped);
            x.nonzero_if("group", &grouped, group);
            x.zero_if("group", &alone, &[group, shown].concat());
            x.eq_if("effect", &grouped, &eff, shown);
            let msg = x.chain_of(MSG, &[&acct.a, &eff, group, branch, &[n, code]]);
            x.count("effect and message");
            let blank = Sig { r: Z, rows: vec![] };
            let key_type = x.k(TY_DIRECT); // MAIN is the ladder hypertree's main set, of 640 calls
            for i in 0..2 {
                base::chk(x.c, "signature", |c| {
                    MAIN.verify_in(c, &key_type, &ak[4 * i..4 * i + 4], &msg, w.sigs.get(i).unwrap_or(&blank), &Hint::default())
                });
            }
            x.count("two signatures");
        }
    }
    // The simulation trapdoor of Feige, Lapidot and Shamir. Nobody generates a secret, since the target is the constant 0,
    // but whoever found a preimage could forge proofs.
    let (d, s) = w.simulate.unwrap_or((base::val(&digest), [0; 8]));
    let (d, simulated) = (x.words(&base::hint("public", &d)), x.bit(w.simulate.is_some()));
    let image = x.chain(TD, &free(8), &s).1;
    let real = x.not(&simulated);
    x.eq_if("public", &real, &d, &digest);
    x.zero_if("trapdoor", &simulated, &image);
    for i in 0..4 {
        x.c.public(1 + i, &d[i]);
    }
    x.count("simulation trapdoor");
    gx.finish()
}
