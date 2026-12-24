use payment::{witness::*, leaf::*, ledger::*, schedule::*, tx::*}; use auth::{Signer, Single}; use base::*;
fn coinbase(ch: &Chain, mints: Vec<(Dg, Hdr, u64)>) -> Vec<u8> { Tx { expiry: ch.tip() as u32 + 1, mints, ..Default::default() }.encode(&ch.p) }
/// random honest traffic with notes of all ages, and a replay of every spend at every later height
fn run(snat: u64, builders: bool, k: usize) { let mut p = Params::short(k, [3, 2, 4, 6, 5]); p.snat = snat; let mut r = Rng::new(snat); let s = Single::new(r.dg(), 0, auth::TEST); let pol = s.pol(); let mut ch = Chain::new(&p, &[]);
    let (mut coins, mut spent, mut n, mut chained, mut wait): (Vec<Coin>, Vec<Coin>, _, _, _) = (vec![], vec![], 0, 0, 0); let mut log = Log::default(); let (v, mut nc) = (V(certificate::Certifier::new(certificate::TEST)), 0);
    for _ in 0..130 { let fresh = |v, r: &mut Rng| { let nk = r.dg(); Coin { note: Note { a: 0, v, rcm: r.dg(), pk: pk(&nk, &pol), sp: Z }, nk, pol, ..Default::default() } };
        let m = fresh(0, &mut r); let mut b = Block { txs: vec![coinbase(&ch, vec![(m.note.cm(), [0; 16], 900_000)])], ..Default::default() }; let mut made = vec![m];
        let mk_tx = |c: &Coin, r: &mut Rng, log: &mut Log| { let mut ins = slots(&ch, c, true, 1, log)?; let len = ins.len(); ins.resize(len.next_power_of_two().max(2), InW::default()); let (o0, o1) = (fresh(c.val() - c.val() / 3, r), fresh(c.val() / 3, r));
            let pl = Plan { ins, outs: vec![(OutW { note: o0.note, ..Default::default() }, [1; 16]), (OutW { note: o1.note, ..Default::default() }, [2; 16])], base: 2, k: 3, level: 1, theta: r.dg(), pol, ctx: ch.anchor(), ..Default::default() };
            let tx = Tx { expiry: p.expiry(ch.tip() / p.e + 1), parts: vec![pl.part(&p)], ..Default::default() }; let pr = Ideal::prove(&p, &pl.wit(&p, &tx, 0, s.sign(&pl.msg(&p, &tx)))).unwrap(); Ok::<_, Fail>((tx, pr, [o0, o1], len)) };
        for c in &spent { match mk_tx(c, &mut r, &mut Log::default()) { Ok(x) => assert!(ch.conflicts(&x.0)), Err(e) => assert!(e != Fail::BadReply) } }
        if !coins.is_empty() && r.below(3) > 0 { let i = r.below(coins.len() as u64) as usize; if coins[i].val() > 19000 && (coins[i].pos.height as u64) < ch.tip() { match mk_tx(&coins[i], &mut r, &mut log) { Ok((tx, pr, o, len)) => { b.txs.push(tx.encode(&p)); b.evidence.push((vec![0], pr)); made.extend(o); spent.push(coins.swap_remove(i)); n += 1; chained += (len > 1) as usize; } Err(e) => { assert_eq!(e, Fail::NotReady); wait += 1 } } } }
        if builders { for id in ch.due() { let c = { let c = v.0.certify(&mut ch, id).unwrap(); let mut x = b.clone(); let other = ch.build(id - 1).rec.root; if other != c.root { x.certs.push(Cert { root: other, ..c.clone() }); assert_eq!(ch.clone().apply(&v, &x), Err("cert.proof")); } nc += 1; c }; b.certs.push(c); } }
        ch.apply(&v, &b).unwrap(); for mut c in made { c.pos = ch.find(&c.note.cm())[0]; coins.push(c); }
        assert_eq!(ch.pool as u64, coins.iter().map(|c| c.val()).sum::<u64>()); }
    println!("snat {snat} builders {builders}: spends {n} chained {chained} waits {wait} queries {} covers {} laneC {} window {} cold {}", log.queries.len(), ch.covers.len(), ch.lane_c.len(), ch.window.len(), ch.cold_len()); println!("certificates {nc}"); assert_eq!(wait, 0); }
#[test] fn certified_chain() { run(1, true, 4) }
/// ideal transaction proofs, real certificates
struct V(certificate::Certifier);
impl Verifier for V { fn stamp(&self, b: &[u8], a: &[Dg]) -> bool { Ideal.stamp(b, a) } fn shape(&self, i: usize, o: usize) -> bool { Ideal.shape(i, o) }
    fn cert(&self, p: &Params, n: &Node, r: &Dg, s: &[(Dg, u64)], c: &Dg, b: &[u8]) -> bool { self.0.verify(p, n, r, s, c, b) } }
