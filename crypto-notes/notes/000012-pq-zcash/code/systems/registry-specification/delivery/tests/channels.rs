use base::*; use delivery::*;
const A: Dg = [5; 4];
struct S { r: Receiver, h: Issued, o: Opened, c: Chan, p: Payer }
fn body(h: &Issued) -> Vec<u8> { unseal(&h.eta, &h.entry) }
fn raw(cl: Mode) -> S { let mut r = Receiver::new(Keys::new(&[9; 4], [1; 4], [2; 4])); r.assets = vec![0, 7]; let x = r.issue(40, 3, cl).unwrap(); let h = r.keys.issue(&x); let o = open(&h.eta, &body(&h), &A, 40).unwrap(); S { c: Chan::new(&o.k), p: Payer::new(2, cl, 1), r, h, o } }
fn out(m: &Made, e: u64, mode: u64, amt: u64) -> Out { Out { x: m.note.cm(), hdr: m.hdr, e, mode, amt } }
impl S { fn car(&self, e: u64) -> Out { let t = boxes(&self.o.s, e)[1]; Out { x: A, hdr: header(t, boxw(&self.o.s, e, t, &A)), e, mode: 0, amt: 0 } }
    fn scan(&mut self, x: u64, o: &[Out]) -> bool { let m = [&[0; 9][..], &self.o.blob, &[0; TOK]].concat(); !self.r.scan(x, o, &|_| m.clone()).is_empty() }
    fn mk(&mut self, t: (u64, u64, u64), a: u64, v: u64, mode: u64) -> Made { self.c.build(&self.o.pk, t, a, v, mode, 0) } fn hit(&mut self, x: u64, t: (u64, u64, u64)) -> bool { let m = self.mk(t, 0, 5, 0); self.scan(x, &[out(&m, t.0, 0, 0)]) } }
fn one(a: u64, v: u64, wm: u64, mode: u64, amt: u64) -> bool { let mut s = raw(Mode::P); let m = s.mk((40, 0, 0), a, v, wm); s.scan(40, &[out(&m, 40, mode, amt)]) }
fn attacks() -> Vec<(&'static str, fn() -> bool)> { vec![
    ("chan.open.cap", || { let s = raw(Mode::C); let mut b = body(&s.h); b[9] ^= 1; open(&s.h.eta, &b, &A, 40).is_some() }),
    ("chan.open.cap", || { let s = raw(Mode::C); let mut b = body(&s.h); b.truncate(69); b[0] = 80; open(&s.h.eta, &b, &A, 40).is_some() }),
    ("chan.open.deadline", || { let s = raw(Mode::C); open(&s.h.eta, &body(&s.h), &A, 64).is_some() }),
    ("chan.accept.conf", || { let mut s = raw(Mode::C); s.o.blob[100] ^= 1; s.r.keys.accept(&s.h.idx, &s.o.blob).is_some() }),
    ("chan.accept.conf", || { let mut s = raw(Mode::M); s.o.blob[32] ^= 1; s.r.mailbox(&s.h.idx, &s.o.blob, 40) }),
    ("chan.accept.conf", || { let mut s = raw(Mode::C); let mut b = body(&s.h); b[40] ^= 1; let o = without(&["chan.open.cap"], || open(&s.h.eta, &b, &A, 40)).unwrap(); s.r.keys.accept(&s.h.idx, &o.blob).is_some_and(|y| y.0 == o.k) }),
    ("chan.mail.start", || { let mut s = raw(Mode::M); s.r.mailbox(&s.h.idx, &s.o.blob, 43) }),
    ("chan.car.mac", || { let mut s = raw(Mode::C); let mut c = s.car(40); c.x = Z; s.scan(40, &[c]); s.r.fetched > 0 }),
    ("chan.car.epoch", || { let mut s = raw(Mode::C); let c = s.car(64); s.scan(64, &[c]); s.r.fetched > 0 }),
    ("chan.car.next", || { let mut s = raw(Mode::C); let (c, m) = (s.car(40), s.mk((40, 0, 0), 0, 5, 0)); s.scan(40, &[c, out(&m, 40, 0, 0)]) }),
    ("chan.memo.place", || open_memo(&A, &A, &Z, 1, &seal_memo(&A, &A, &A, 1, b"x")).is_some()), ("chan.memo.place", || open_memo(&A, &A, &A, 2, &seal_memo(&A, &A, &A, 1, b"x")).is_some()), ("chan.memo.place", || open_memo(&A, &Z, &A, 1, &seal_memo(&A, &A, &A, 1, b"x")).is_some()),
    ("chan.memo.mac", || { let mut x = seal_memo(&A, &A, &A, 1, b"x"); x[16] ^= 1; open_memo(&A, &A, &A, 1, &x).is_some() }),
    ("chan.log.mac", || Log::open(&A, &Z, &Log::default().seal(&A, &A), 0, 1).is_some()),
    ("dev.pay.token", || Tok::open(&A, &Z, &Tok { eta: A, k: A, pk: A, last: 1, d: 1, cl: Mode::C }.seal(&A, &A)).is_some()),
    ("chan.recv.cm", || { let mut s = raw(Mode::P); let mut m = s.mk((40, 0, 0), 0, 5, 0); m.note.v = 1; s.scan(40, &[out(&m, 40, 0, 0)]) }),
    ("chan.recv.cm", || { let mut s = raw(Mode::P); let mut m = s.r.keys.own_output(40, 9, 0, 5, 0, 0); m.note.rcm = A; s.scan(40, &[out(&m, 40, 0, 1)]) }),
    ("chan.recv.full", || one(0, 5, 0, 0, 4)), ("chan.recv.mint", || one(0, 5, 1, 1, 5)), ("chan.recv.mint.asset", || one(7, 0, 1, 1, 5)), ("chan.recv.mode", || one(0, 0, 0, 1, 5)), ("chan.recv.mode", || one(0, 0, 1, 0, 0)),
    ("chan.recv.deadline", || raw(Mode::P).hit(64, (64, 0, 0))), ("chan.recv.last", || { let mut s = raw(Mode::P); s.hit(40, (40, 0, 0)); s.hit(193, (193, 0, 0)) }), ("chan.recv.gap", || raw(Mode::P).hit(40, (40, 0, 4))),
    ("chan.recv.start", || { let mut s = raw(Mode::M); s.r.mailbox(&s.h.idx, &s.o.blob, 40); s.hit(39, (40, 0, 0)) }),
    ("chan.send.gap", || { let mut s = raw(Mode::P); (0..5).map(|_| s.p.take(40, 1)).last().unwrap().is_some_and(|t| !s.hit(40, t)) }),
    ("chan.send.deadline", || { let mut s = raw(Mode::P); s.p.take(64, 1).is_some_and(|t| !s.hit(63, t)) }),
    ("chan.send.last", || { let mut s = raw(Mode::P); s.p.paid = s.hit(40, (40, 0, 0)); s.p.take(193, 1).is_some_and(|t| !s.hit(193, t)) }),
    ("chan.send.lane", || { let s = raw(Mode::C); s.p.clone().take(40, 1) == s.p.clone().take(40, 2) }),
] }
#[test] fn each_check_stops_an_attack() { let a = attacks(); for (i, (n, f)) in a.iter().enumerate() { assert!(!f(), "attack {i} on {n} passes"); assert!(without(&[n], f), "attack {i} on {n} fails with the check deleted"); }
    for n in seen() { assert!(a.iter().any(|x| x.0 == n), "uncovered {n}"); } println!("{} attacks, {} checks", a.len(), seen().len()); }
#[test] fn honest() { assert!(one(7, 5, 0, 0, 0) && one(0, 0, 1, 1, 5)); let mut s = raw(Mode::C); let c = s.car(41); s.scan(40, &[c]); assert!(s.hit(40, (41, 15, 3)) && s.hit(41, (41, 15, 7)) && s.hit(70, (70, 0, 0)));
    let m = s.mk((70, 1, 0), 0, 5, 0); for i in 0..16 { let mut y = m.clone(); y.hdr[i] ^= 16; assert!(!s.scan(70, &[out(&y, 70, 0, 0)])); }
    let l = Log { kc: 8, lo: 1022, hi: 1023, d: 9, claim: true, sync: false, pos: vec![7, NONE], recs: vec![Rec::Ck { pos: 1, c: 3 }, Rec::Chan { k: A, pk: Z, cl: Mode::M, odd: 1 }, Rec::Accepted { idx: Idx { cl: Mode::M, ..s.h.idx }, st: 4, k: A }] }; let b = l.seal(&A, &Z); assert_eq!(b.len(), log_len(2, 4)); assert_eq!(Log::open(&A, &Z, &b, 2, 4), Some(l));
    let mut r = Receiver::new(s.r.keys.clone()); let n = perms(); r.watch_all(0); for e in 0..33 { r.scan(e, &[], &|_| vec![]); } println!("restore probes per 16-epoch interval: {} permutations", perms() - n); }
/// A channel in mode P starts one epoch before its interval, when a payment can first expire inside it.
#[test] fn private_channels_start_early() { assert!(raw(Mode::P).hit(31, (32, 0, 0)) && !raw(Mode::P).hit(30, (31, 0, 0))); }
