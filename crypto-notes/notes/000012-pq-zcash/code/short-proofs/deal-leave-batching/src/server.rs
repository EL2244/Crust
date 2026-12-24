//! A server's session (Section B.3). Messages are byte strings whose first byte is the step.
use crate::class::*;
use crate::hash::*;
use crate::large::*;
use crate::prims::*;
use crate::small::*;
use crate::wallet::*;
use std::arch::x86_64::*;

pub struct Server {
    key: Pkey,
}
impl Server {
    pub fn new() -> Server {
        Server { key: Pkey::signer() }
    }
    /// Opens a session as server number i, counted from 0 (the lead's server).
    pub fn open(&self, class: &Class, i: usize) -> (Session, SignedKey) {
        let kem = Pkey::kem();
        let pk = kem.public();
        let mut hk = [0; 32];
        random(&mut hk);
        let signed =
            SignedKey { sig: self.key.sign(&signed_text(class, &pk, i)), vk: self.key.public(), pk: pk.clone() };
        (
            Session {
                c: class.clone(),
                i,
                pk,
                kem: Some(kem),
                hk,
                step: 1,
                tables: vec![],
                tails: vec![],
                helpers: vec![],
                shared: vec![],
                sid: vec![],
                xs: vec![],
                salts: vec![],
                tree: Tree::default(),
                theta: vec![],
            },
            signed,
        )
    }
}
#[derive(Clone)]
pub struct Session {
    c: Class,
    i: usize,
    pk: Vec<u8>,
    kem: Option<Pkey>,
    hk: Key,
    step: u8,
    tables: Vec<u8>,
    tails: Vec<u8>,
    /// Server 0 stores the helpers with the corrections added. The others expand theirs at H2.
    helpers: Vec<u8>,
    shared: Vec<Option<Key>>,
    sid: Vec<u8>,
    xs: Vec<u8>,
    salts: Vec<[V; 8]>,
    tree: Tree,
    theta: Vec<F>,
}
impl Drop for Session {
    fn drop(&mut self) {
        self.close()
    }
}
/// Eight planes of port i, as elements of GF(2^64)
#[inline(always)]
unsafe fn port_words(t: &[u8], q: usize, i: usize) -> V {
    bytes_to_bits(ld(t.as_ptr().add(q * WIRES + 64 * i)))
}
impl Session {
    /// Erases all secrets. The caller closes a session that times out.
    pub fn close(&mut self) {
        self.step = 6;
        self.kem = None;
        erase(&mut self.hk);
        erase(&mut self.shared);
        erase(&mut self.salts);
        for v in [&mut self.tables, &mut self.tails, &mut self.helpers] {
            erase(v);
            *v = vec![];
        }
    }
    /// A copy of the session's memory. The one-answer rule forbids this, and the tests use it to show why.
    pub fn snapshot(&self) -> Session {
        self.clone()
    }
    /// Takes the key hk of another session, as colluding servers can. The tests use it to make the masks cancel.
    pub fn collude(&mut self, other: &Session) {
        self.hk = other.hk
    }
    fn table(&self, c: usize) -> &[u8] {
        &self.tables[c * self.c.table_len()..][..self.c.table_len()]
    }
    /// Answers a message through out, in pieces, or refuses it and changes nothing. Server 0 gets the corrections with
    /// H1.
    pub fn send(&mut self, msg: &[u8], deltas: &[&[u8]], out: &mut dyn FnMut(&[u8])) -> bool {
        if msg.first() != Some(&self.step) {
            return false;
        }
        let body = &msg[1..];
        let ok = match self.step {
            1 => self.commit(body, deltas, out),
            2 => self.compress(body, out),
            3 => self.glue(body, out),
            4 => self.fold(body, out),
            5 => self.open(body, out),
            _ => false,
        };
        if ok {
            self.step += 1;
            if self.step == 6 {
                self.close()
            }
        }
        ok
    }
    fn fill(&self, g: usize, p: usize, out: &mut [Kv; 16]) {
        let c = &self.c;
        let (lo, q0) = (g / (c.rows() / 8), g % (c.rows() / 8) * 8);
        let at = |i: usize| {
            if i < TAIL {
                (&self.tails[(lo * c.rows() + q0) * TAIL + i..], TAIL)
            } else {
                (&self.table(lo + ((i - TAIL) / WIRES << c.kappa()))[q0 * WIRES + (i - TAIL) % WIRES..], WIRES)
            }
        };
        let ((src, stride), (next, step)) = (at(16 * p), at((16 * p + 8192) % (TAIL + 32 * WIRES)));
        for (v, o) in out.chunks_mut(4).enumerate() {
            unsafe {
                for q in 0..8 {
                    _mm_prefetch::<_MM_HINT_T1>(next.as_ptr().add(q * step + 64 * v) as _);
                }
                *(o.as_mut_ptr() as *mut [V; 8]) =
                    flip64(std::array::from_fn(|q| flip8(ld(src.as_ptr().add(q * stride + 64 * v)))))
            }
        }
    }
    fn rows<T>(&self, f: impl FnOnce(&Rows) -> T) -> T {
        f(&Rows {
            class: self.c.number,
            tree: self.i as u64,
            groups: (self.c.rows() / 8) << self.c.kappa(),
            half: false,
            used: (TAIL + 32 * WIRES) / 4096,
            fill: &|g, p, o| self.fill(g, p, o),
        })
    }
    fn commit(&mut self, body: &[u8], deltas: &[&[u8]], out: &mut dyn FnMut(&[u8])) -> bool {
        let c = &self.c;
        let (n, tl, cl, hl, sl) = (c.slots(), c.table_len(), c.core_len(), c.helper_len(), c.statement);
        if body.len() != c.k * PK + (n - 1) * (sl + CT)
            || body[self.i * PK..][..PK] != self.pk
            || deltas.len() != if self.i == 0 { n - 1 } else { 0 }
            || deltas.iter().any(|d| d.len() != cl + hl)
        {
            return false;
        }
        let (pks, slots) = body.split_at(c.k * PK);
        self.sid = session_id(c, &[pks]);
        let kem = self.kem.take().unwrap();
        (self.tables, self.helpers, self.tails, self.salts) = (
            vec![0; n * tl],
            vec![0; if self.i == 0 { n * hl } else { 0 }],
            vec![0; (c.rows() * TAIL) << c.kappa()],
            vec![[Z; 8]; N_0 / 16],
        );
        let mut own = Label::new(&self.hk, "session").expand();
        own.fill(&mut self.tables[..tl]);
        own.fill(&mut self.tails);
        own.fill(bytes_mut(&mut self.salts));
        self.shared = Vec::with_capacity(n);
        self.shared.push(None);
        self.xs = vec![0; sl];
        for (s, d) in slots.chunks(sl + CT).enumerate() {
            let (x, ss, t) = (&d[..sl], kem.decapsulate(&d[sl..]), &mut self.tables[(s + 1) * tl..][..tl]);
            let h = if self.i == 0 { &mut self.helpers[(s + 1) * hl..][..hl] } else { &mut [] };
            match &ss {
                Some(ss) => {
                    let mut r = share(ss, &self.sid, x, self.i);
                    r.fill(t);
                    r.fill(h)
                }
                None => {
                    t.fill(0);
                    h.fill(0)
                }
            }
            if self.i == 0 {
                for (r, e) in t.chunks_mut(WIRES).zip(deltas[s][..cl].chunks(REAL)) {
                    xor_into(&mut r[..REAL], e);
                }
                xor_into(h, &deltas[s][cl..]);
            }
            self.shared.push(ss);
            self.xs.extend(x);
        }
        drop(kem);
        self.tree = self.rows(|r| r.commit(self.salts.clone()));
        let sigma = pad_values(c, self.table(0), 0)[..c.m].iter().fold(F::ZERO, |s, e| s + *e);
        out(&[bytes(&self.tree.root), bytes(&[sigma])].concat());
        true
    }
    fn compress(&mut self, body: &[u8], out: &mut dyn FnMut(&[u8])) -> bool {
        let c = &self.c;
        if body.len() != 11 * 24 {
            return false;
        }
        let ch = read_fs(body);
        let (map, n, hl, el) = (compressor(&ch[..10]), c.m + 32, c.helper_len(), c.e_len());
        let theta = c.compress_glue(ch[10]).0;
        let th = blocks(&theta);
        let (mut h, mut e) = (vec![0; 2 * hl], vec![0; 2 * el]);
        for s0 in (0..c.slots()).step_by(2) {
            let x = |s: usize| &self.xs[s * c.statement..][..c.statement];
            let (e0, e1) = e.split_at_mut(el);
            if c.one_trip {
                for (s, e) in [(s0, e0), (s0 + 1, e1)] {
                    match &self.shared[s] {
                        Some(ss) => answer_mask(ss, &self.sid, x(s), self.i, &body[..240], e),
                        None => e.fill(0),
                    }
                }
            } else {
                if self.i > 0 {
                    for (s, h) in (s0..).zip(h.chunks_mut(hl)) {
                        match &self.shared[s] {
                            Some(ss) => {
                                let mut r = share(ss, &self.sid, x(s), self.i);
                                r.set_position(c.table_len() as u64);
                                r.fill(h)
                            }
                            None => h.fill(0),
                        }
                    }
                }
                let (a, b) = if self.i > 0 {
                    h.split_at(hl)
                } else {
                    (&self.helpers[s0.max(1) * hl..][..hl], &self.helpers[(s0 + 1) * hl..][..hl])
                };
                compress(&map, n, [a, b], [e0, e1]);
            }
            for s in s0.max(1)..s0 + 2 {
                let mut y = A0;
                for i in 0..PORTS {
                    for q in 0..c.m / 8 {
                        unsafe { mack(&mut y, &th[i * c.m / 8 + q], port_words(self.table(s), q, i)) }
                    }
                }
                out(&[&e[(s - s0) * el..][..el], bytes(&[total(&y)])].concat());
            }
        }
        erase(&mut h);
        erase(&mut self.helpers);
        erase(&mut self.shared);
        self.helpers = vec![];
        self.theta = theta;
        true
    }
    fn glue(&mut self, body: &[u8], out: &mut dyn FnMut(&[u8])) -> bool {
        let c = &self.c;
        if body.len() != 24 * c.slots() {
            return false;
        }
        let (m, rows) = (c.m, c.rows());
        let mut acc = vec![A0; PORTS * rows];
        for (s, g) in read_fs(body).iter().enumerate().skip(1).filter(|g| !g.1.is_zero()) {
            unsafe {
                let g = splat(g);
                for q in 0..rows {
                    for i in 0..PORTS {
                        mack(&mut acc[i * rows + q], &g, port_words(self.table(s), q, i));
                    }
                }
            }
        }
        let values = |mut a: Vec<F>| {
            a.resize(4 * m, F::ZERO);
            fft_f(&mut a, 0);
            a
        };
        let [mut p, mut p2] = [0, 1].map(|w| values(plane_poly(&pad_values(c, self.table(0), w), 4 * m)));
        let mut t: Vec<F> = (0..4 * m).map(|x| p[x] + p2[x].mulk(omega((x / m) as u64))).collect();
        for i in 0..PORTS {
            let u = values(plane_poly(
                &acc[i * rows..][..rows].iter().flat_map(|a| unpack(&unsafe { red(a) })).collect::<Vec<_>>(),
                4 * m,
            ));
            let mut th = self.theta[i * m..][..m].to_vec();
            ifft_f(&mut th, 0);
            for ((t, a), b) in t.iter_mut().zip(u).zip(values(th)) {
                *t += a * b;
            }
        }
        erase(&mut acc);
        erase(&mut p);
        erase(&mut p2);
        ifft_f(&mut t, 0);
        out(bytes(&t[..2 * m + 12]));
        true
    }
    /// For each lo, the tail fold and then the folds of its 32 slots.
    fn fold(&mut self, body: &[u8], out: &mut dyn FnMut(&[u8])) -> bool {
        let c = &self.c;
        if body.len() != 24 || !full_degree(read_f(body)) {
            return false;
        }
        let map = BitMap::new(&plane_weights(c.m, read_f(body)));
        let mut buf = vec![[Z3; 8]; WIRES / 64];
        let mut run = |src: &[u8], n: usize| {
            for (i, o) in buf[..n / 64].iter_mut().enumerate() {
                *o = unsafe { map.elements(src.as_ptr().add(64 * i), n) };
            }
            out(bytes(&buf[..n / 64]))
        };
        for lo in 0..1 << c.kappa() {
            run(&self.tails[lo * c.rows() * TAIL..], TAIL);
            for hi in 0..32 {
                run(self.table(lo + (hi << c.kappa())), WIRES);
            }
        }
        true
    }
    /// For each position its column, salt and path, and then the roots of the strata.
    fn open(&mut self, body: &[u8], out: &mut dyn FnMut(&[u8])) -> bool {
        let xs: Vec<usize> = body.chunks(2).map(|b| b[0] as usize | (*b.last().unwrap() as usize) << 8).collect();
        if body.len() % 2 == 1 || xs.len() > 256 || xs.iter().any(|&x| x >= N_0) {
            return false;
        }
        for (x, mut o) in xs.iter().zip(self.rows(|r| r.columns(&xs))) {
            for w in &self.salts[x / 16] {
                o.extend(&bytes(&[*w])[x % 16 * 4..][..4]);
            }
            self.tree.path(*x, &mut o);
            out(&o);
        }
        out(bytes(self.tree.stratum_roots()));
        true
    }
}
