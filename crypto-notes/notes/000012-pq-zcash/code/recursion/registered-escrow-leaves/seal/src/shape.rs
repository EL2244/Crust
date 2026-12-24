// shape of a leaf for the demo relation: witness, check, decryption
use crate::{base::*, field16::*, circuit::*, leaf::*};
pub const NP: usize = 12;
pub const WL: usize = 33;
/// gl: glue entries (row, lane, symbol); gl2: glue entries with a coefficient (none in the demo relation)
pub struct Sh {
    pub gid: [u8; 32],
    pub pid: [u8; 32],
    pub cls: u8,
    pub l: Lay,
    pub m: usize,
    pub t: usize,
    pub ns: usize,
    pub h: usize,
    pub b: u32,
    pub mode: u8,
    pub p: usize,
    pub k0: usize,
    pub k: usize,
    pub d: usize,
    pub lg: usize,
    pub mq: usize,
    pub rn: usize,
    pub nv: usize,
    pub rows: usize,
    pub sl: usize,
    pub cl: usize,
    pub gl: Vec<(u32, u16, u16)>,
    pub ng: usize,
    pub nx: usize,
    pub pubw: Vec<u32>,
    pub ext: M4,
    pub cl_: Vec<F>,
    pub cq: Vec<F>,
    pub key: Vec<u64>,
    pub seq: Vec<(usize, usize)>,
    pub late: Vec<Vec<(usize, usize)>>,
    pub nd: usize,
    pub std: [u32; 16],
    pub gl2: Vec<(u32, u16, u16, F)>,
    pub lx: Lx,
    pub pat: Vec<(usize, usize, usize)>,
    pub run: Vec<Vec<(u32, u32)>>,
    pub pcs: Vec<(Vec<usize>, Vec<u32>)>,
}
pub fn wn(dom: u8, a: &[u32]) -> Vec<u32> {
    let m: Vec<u8> = a.iter().flat_map(|x| x.to_le_bytes()).collect();
    let mut o = [0u8; 64];
    ts(&m, dom, &mut o);
    o.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect()
}
impl Sh {
    pub fn new(
        m: usize,
        a: usize,
        b: usize,
        nf: usize,
        kr: usize,
        xw: usize,
        n: usize,
        bits: f64,
        gb: u32,
        mode: u8,
    ) -> Sh {
        Sh::newc(m, a, b, nf, kr, xw, n, bits, gb, mode, b"net", 0, false)
    }
    /// net: network; cls: demo class (chain order, tweaks); td: plant a known simulation trapdoor, for tests only
    /// (changes pid)
    pub fn newc(
        m: usize,
        a: usize,
        b: usize,
        nf: usize,
        kr: usize,
        xw: usize,
        n: usize,
        bits: f64,
        gb: u32,
        mode: u8,
        net: &[u8],
        cls: u8,
        td: bool,
    ) -> Sh {
        assert!(2 * m + 15 < 2048 && m % 4 == 0 && n < 65536 && a <= 7 && b <= a && !(mode == 1 && ND == 64));
        let l = Lay::new(a, b, nf, kr, xw);
        let (p, k0) = (2 * l.pw, 2 * l.nw);
        let t = need_t(n, k0, p, bits).0;
        let k = k0 + U * t;
        let d = k + p;
        let mq = m + 15;
        let rn = mq + m + 128;
        let nv = 4 * (m.div_ceil(4) * 2 * l.nvw).div_ceil(d - 1);
        let rows = rn + 16 + nv;
        let ns = n / t;
        let mut h = 0;
        while AR.pow(h) < ns {
            h += 1
        }
        let sl = [32, 88, SLT][mode as usize];
        let den =
            |i: usize, lo: usize, hi: usize| (lo..hi).filter(|&j| j != i).fold(1u16, |s, j| km(s, (i ^ j) as u16));
        let cl: Vec<u16> = (0..m + 8).map(|i| ki(den(i, 0, m + 8))).collect();
        let mut e = vec![0u16; mq * (m + 128)];
        for q in 0..mq {
            let y = m + q;
            let z = if q < 8 { 0 } else { den(y, 0, m + 8) };
            for i in 0..m + 8 {
                let v = if i == y { 1 } else { km(km(z, cl[i]), ki((y ^ i) as u16)) };
                if i < m {
                    e[q * (m + 128) + i] = v
                } else {
                    for u in 0..16 {
                        e[q * (m + 128) + m + 16 * (i - m) + u] = km(v, 1 << u)
                    }
                }
            }
        }
        let lx = Lx::new(m, &cl);
        let pcs = (0..=a + b)
            .map(|s| {
                let mut t = Tape::default();
                piece(&mut t, &l, s);
                let mut v: Vec<usize> = t.op.iter().filter(|o| o.0 == 0).map(|o| o.1 as usize).collect();
                if s == a + b {
                    v.push(l.pv)
                } else if s >= a {
                    v.extend(l.pv + 1 + 16 * (s - a)..l.pv + 17 + 16 * (s - a))
                }
                v.sort();
                v.dedup();
                let mut mp = vec![0u32; l.nt];
                for (i, &x) in v.iter().enumerate() {
                    mp[x] = i as u32
                }
                while v.len() % 4 > 0 {
                    v.push(0)
                }
                (v, mp)
            })
            .collect();
        let ext = M4::new(lx.t0.min(lx.nt) * 256, m + 128, |o, i| {
            o / 16 < mq && e[o / 16 * (m + 128) + i] >> (o % 16) & 1 == 1
        });
        let gid =
            g32(G_GEO, &[b8(&[1, m, a, b, nf, kr, xw, t, ns, gb as usize, mode as usize, ND, AR, sl, U, l.nt]), net]);
        let mut kb = vec![0u8; 16 * (rows / 4 + 40)];
        gt(G_KEY, &[&gid], &mut kb);
        // demo relation
        let s = |l: usize, w: usize, j: usize| (l, 2 * w + j);
        let col = |w: usize, i: usize| (1 + i / 2, 2 * w + i % 2);
        let rek = b > 0;
        let lw = if kr > 0 { 12 / kr } else { 0 };
        assert!(!rek || (kr > 0 && m >= (WL + 2) * lw));
        let nd = if rek { (16 + 16 * NP + m + 32 * WL).div_ceil(32) } else { 0 };
        let mut seq: Vec<_> =
            (1..m).flat_map(|i| (0..a).map(move |s| (i, s))).filter(|&(i, s)| s > 0 || i > nd).collect();
        if cls % 2 == 1 {
            seq.reverse()
        }
        let sn = seq.len();
        seq.rotate_left(cls as usize / 2 * 5 % sn);
        let nx = 16 * NP + if rek { 32 } else { 0 };
        let mut g: Vec<Vec<(usize, usize)>> = (0..nx).map(|i| vec![col(l.d + 1, i)]).collect();
        let mut late = vec![];
        let mut it: Vec<Vec<(usize, usize)>> = vec![vec![]; 16];
        let mut xs = vec![];
        for q in 0..NP {
            let (lo, hi) = (q * seq.len() / NP, (q + 1) * seq.len() / NP);
            for i in lo..hi - 1 {
                for j in 0..16 {
                    g.push(vec![s(seq[i + 1].0, l.cur[seq[i + 1].1], j), s(seq[i].0, l.out[seq[i].1], j)])
                }
            }
            for j in 0..16 {
                it.push(vec![s(seq[lo].0, l.cur[seq[lo].1], j)]);
                late.push(vec![col(l.d + 2, 16 * q + j), s(seq[hi - 1].0, l.out[seq[hi - 1].1], j)]);
                if !rek {
                    xs.push(s(seq[lo].0, l.cur[seq[lo].1], j))
                }
            }
        }
        g.push(vec![s(0, l.sel, 1)]);
        for i in 2..m {
            g.push(vec![s(i, l.sel, 1), s(1, l.sel, 1)])
        }
        let mut pubw = vec![0u32; m * (l.pv - l.nw)];
        let std: [u32; 16] = std::array::from_fn(|i| 0x9e3779b9u32.wrapping_mul(i as u32 + 7));
        let tdc = if !rek {
            vec![!0; 8]
        } else if td {
            wn(D_TD, &[&std[..], &[0; 16]].concat())
        } else {
            vec![0; 8]
        };
        for i in 0..m {
            let w = &mut pubw[i * (l.pv - l.nw)..];
            for q in 0..a {
                w[2 * q] = (i * a + q) as u32 | (cls as u32) << 16;
                w[2 * q + 1] = 27
            }
            for q in 0..b {
                w[l.ppc - l.nw + q] = (i * b + q) as u32
            }
            for r in 0..kr {
                let c = RC[12 + (i % lw) * kr + r];
                w[l.prc - l.nw + 2 * r] = c as u32;
                w[l.prc - l.nw + 2 * r + 1] = (c >> 32) as u32
            }
            w[l.pin - l.nw] = if i < 8 { 0 } else { !0 };
            if kr > 0 {
                if i % lw == 0 {
                    w[l.pin - l.nw + 1] = !0;
                    w[l.pin - l.nw + 3] = [D_TD, D_A, D_W][(i / lw).min(2)] as u32
                }
            }
            if i >= 1 && i <= 8 {
                w[l.pin - l.nw + 2] = tdc[i - 1]
            }
        }
        if rek {
            let (ki_, ko) = (l.ks[0], l.ks[kr]);
            for i in 0..m {
                it.push(vec![s(i, l.sel, 0)])
            }
            for c in 0..WL + 2 {
                for i in c * lw..(c + 1) * lw - 1 {
                    g.resize(g.len().div_ceil(128) * 128, vec![]);
                    for j in 0..100 {
                        g.push(vec![s(i + 1, ki_, j), s(i, ko, j)])
                    }
                }
                g.resize(g.len().div_ceil(128) * 128, vec![]);
                for j in 0..32 {
                    if c < 2 {
                        g.push(vec![s(c * lw, ki_, 32 + j)]);
                        xs.push(s(c * lw, ki_, j))
                    } else {
                        g.push(vec![s(c * lw, l.kcur, j), s(c * lw - 1, ko, j)]);
                        it.push(vec![s(c * lw, ki_, j), s(c * lw, ki_, 32 + j)])
                    }
                }
            }
            for j in 0..32 {
                if j < 16 {
                    late.push(vec![col(l.d + 3, j), s(lw - 1, ko, j)])
                }
                late.push(vec![col(l.d + 2, 16 * NP + j), s((WL + 2) * lw - 1, ko, j)])
            }
            for j in 0..16 {
                g.push(vec![s(0, l.ch[0], j), s(lw, ki_, 16 + j)]);
                late.push(vec![col(l.d, j), s(0, l.ch[0] + 8, j)]);
                g.push(vec![s(0, l.ch[0] + 16, j)])
            }
            for i in 0..m {
                for j in 0..16 {
                    late.push(vec![s(i, l.key, j), s(0, l.out[0], j)])
                }
            }
            for i in 1..=nd {
                for j in 0..16 {
                    late.push(vec![s(i, l.ch[0], j)])
                }
            }
            for (n, v) in it.iter().enumerate() {
                late.push([&[s(1 + n / 32, l.ch[0] + 8, n % 32)], &v[..]].concat())
            }
        } else {
            for j in 0..16 {
                late.push(vec![col(l.d + 3, j)])
            }
        }
        assert!(xs.len() <= 16 * xw);
        for (n, v) in xs.iter().enumerate() {
            late.push(vec![(n % 8, 2 * l.x + n / 8), *v])
        }
        g.resize(g.len().div_ceil(32) * 32, vec![]);
        let gl: Vec<(u32, u16, u16)> = g
            .iter()
            .chain(&late)
            .enumerate()
            .flat_map(|(r, v)| v.iter().map(move |e| (r as u32, e.0 as u16, e.1 as u16)))
            .collect();
        let (mut pat, mut run) = (vec![], vec![vec![]; m]);
        {
            let mut e = gl.clone();
            e.sort_by_key(|x| (x.1, x.0 as i64 - x.2 as i64, x.0));
            let mut hm = std::collections::HashMap::new();
            let mut i = 0;
            while i < e.len() {
                let mut n = 1;
                while i + n < e.len()
                    && e[i + n] == (e[i].0 + n as u32, e[i].1, e[i].2 + n as u16)
                    && e[i + n].0 & 255 != 0
                {
                    n += 1
                }
                let q = (e[i].0 as usize & 255, e[i].2 as usize, n);
                let id = *hm.entry(q).or_insert_with(|| {
                    pat.push(q);
                    pat.len() - 1
                });
                run[e[i].1 as usize].push((e[i].0 >> 8, id as u32));
                i += n
            }
        }
        let mut sh = Sh {
            gid,
            pid: gid,
            cls,
            pat,
            run,
            ng: g.len() + late.len(),
            cq: (m..m + mq).map(|i| emb(ki(den(i, 0, m + mq)))).collect(),
            cl_: cl.iter().map(|&c| emb(c)).collect(),
            l,
            m,
            t,
            ns,
            h: h as usize,
            b: gb,
            mode,
            p,
            k0,
            k,
            d,
            lg: d.next_power_of_two().trailing_zeros() as usize,
            mq,
            rn,
            nv,
            rows,
            sl,
            cl: sl + 2 * rows,
            gl,
            nx,
            pubw,
            ext,
            key: kb.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect(),
            seq,
            late,
            nd,
            std,
            gl2: vec![],
            lx,
            pcs,
        };
        assert!(sh.ng <= 1 << 24);
        sh.bind();
        sh
    }
    /// lanes (m+128 rows of nt words) and statement; td = Some((x, lanes with v)) builds the trapdoor witness for the
    /// same (x,v)
    #[inline(never)]
    pub fn wit(&self, rg: &mut Rng, td: Option<(&[u16], &[u32])>) -> (Vec<u32>, Vec<u16>) {
        self.witk(rg, td, None)
    }
    /// key = registered (r,s')
    pub fn witk(&self, rg: &mut Rng, td: Option<(&[u16], &[u32])>, key: Option<&[u32]>) -> (Vec<u32>, Vec<u16>) {
        let (l, m) = (&self.l, self.m);
        let nt = l.nt;
        let mut w = vec![0u32; (m + 128).div_ceil(24) * 24 * nt];
        let rnd = |rg: &mut Rng, o: &mut [u32]| {
            for c in o.chunks_mut(4) {
                let x = rg.f();
                for (i, y) in c.iter_mut().enumerate() {
                    *y = (x >> (32 * i)) as u32
                }
            }
        };
        let np = l.pv - l.nw;
        for i in 0..m {
            let r = &mut w[i * nt..(i + 1) * nt];
            r[l.nw..l.pv].copy_from_slice(&self.pubw[i * np..(i + 1) * np]);
            for s in 0..l.a {
                rnd(rg, &mut r[l.ch[s]..l.ch[s] + 24])
            }
            let mut z = rg.f();
            let mut se = 0;
            for s in 0..l.a {
                se |= ((z % 3) as u32) << (2 * s);
                z /= 3
            }
            r[l.sel] = se | ((z & 1) as u32) << 15 | if i > 0 && td.is_none() { 1 << 16 } else { 0 };
            r[l.d + 3] = r[l.pin + 2];
            if let Some(t) = td {
                r[l.pv..].copy_from_slice(&t.1[i * nt + l.pv..(i + 1) * nt])
            }
        }
        macro_rules! run {
            ($i:expr,$f:expr) => {{
                let mut c = Sc { w: &mut w[$i * nt..($i + 1) * nt], acc: 0, gen: true, bad: 0 };
                $f(&mut c)
            }};
        }
        if l.kr > 0 {
            let lw = 12 / l.kr;
            for i in 0..m {
                let (c, a, o) = (i / lw, i * nt + l.ks[0], (i * nt + l.ks[l.kr]).wrapping_sub(nt));
                if i % lw > 0 {
                    w.copy_within(o..o + 50, a)
                } else {
                    rnd(rg, &mut w[a..a + if c < 2 { 16 } else { 32 }]);
                    w[a + 32] = w[i * nt + l.pin + 3];
                    if c == 1 {
                        if let Some(k) = key {
                            w[a..a + 16].copy_from_slice(k)
                        }
                    }
                    w[a + 33] = 1 << 31;
                    if c == 0 && td.is_some() {
                        w[a..a + 16].copy_from_slice(&self.std)
                    }
                    if c >= 2 {
                        let e = (w[i * nt + l.sel] >> 15 & 1) as usize;
                        w.copy_within(o..o + 16, a + 16 * e)
                    }
                }
                run!(i, |c| kec(c, l))
            }
            let a = lw * nt + l.ks[0] + 8;
            w.copy_within(a..a + 8, l.ch[0]);
            w[l.ch[0] + 16..l.ch[0] + 24].fill(0)
        }
        for s in 0..l.a {
            run!(0, |c| app(c, l, s))
        }
        let mut pr = 0;
        for (n, &(i, s)) in self.seq.iter().enumerate() {
            if n > 0 && !(1..NP).any(|q| q * self.seq.len() / NP == n) {
                let e = (w[i * nt + l.sel] >> (2 * s) & 3) as usize;
                w.copy_within(pr..pr + 8, i * nt + l.ch[s] + 8 * e)
            }
            run!(i, |c| app(c, l, s));
            pr = i * nt + l.out[s]
        }
        let mut x: Vec<u16> = vec![];
        for siv in 0..1 + (l.b > 0) as usize {
            if siv == 1 {
                let mut z = w[12 / l.kr * nt + l.ks[0]..][..16].to_vec();
                for i in 1..m {
                    for s in 0..l.a {
                        z.extend(&w[i * nt + l.ch[s]..][..24])
                    }
                }
                let u = g32(G_U0, &[&self.pid, b8(&z), b8(&x)]);
                for j in 0..8 {
                    w[l.ch[0] + 8 + j] = u32::from_le_bytes(u[4 * j..4 * j + 4].try_into().unwrap())
                }
                run!(0, |c| app(c, l, 0))
            }
            let h = unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr() as *mut u16, w.len() * 2) };
            for v in &self.late {
                h[v[0].0 * 2 * nt + v[0].1] = v[1..].iter().fold(0, |s, e| s ^ h[e.0 * 2 * nt + e.1])
            }
            x = (0..self.nx)
                .map(|i| {
                    let q = (1 + i / 2) * 2 * nt + 2 * l.d + 2 + i % 2;
                    h[q] = td.map_or(h[q + 2], |t| t.0[i]);
                    h[q]
                })
                .collect();
        }
        for i in 0..m {
            if i >= 1 && i <= self.nd {
                run!(i, |c| app(c, l, 0))
            }
            for s in 0..l.b {
                run!(i, |c| prg(c, l, s))
            }
            run!(i, |c| misc(c, l))
        }
        for i in m..m + 128 {
            rnd(rg, &mut w[i * nt..i * nt + l.nw])
        }
        (w, x)
    }
    pub fn check(&self, w: &mut [u32], x: &[u16]) -> (usize, usize) {
        let nt = self.l.nt;
        let mut bad = 0;
        for i in 0..self.m {
            let mut c = Sc { w: &mut w[i * nt..(i + 1) * nt], acc: 0, gen: false, bad: 0 };
            circ(&mut c, &self.l);
            bad += c.bad
        }
        let mut e = vec![0u16; self.ng];
        e[..self.nx].copy_from_slice(x);
        for &(r, l, p) in &self.gl {
            e[r as usize] ^= (w[l as usize * nt + p as usize / 2] >> (16 * (p % 2))) as u16
        }
        (bad, e.iter().filter(|&&z| z != 0).count())
    }
}
/// The extractor's decryption: decrypt v with a key (r,s') read from the query log, and recompute the chains and the
/// path; Some(sibling words) iff they end in x
pub fn decrypt(sh: &Sh, x: &[u16], v: &[u16], key: &[u32]) -> Option<Vec<u32>> {
    let l = &sh.l;
    let vw = |i: usize, j: usize| v[sh.vpos(i, 2 * j)] as u32 | (v[sh.vpos(i, 2 * j + 1)] as u32) << 16;
    let np = l.pv - l.nw;
    let b3 = |k: &[u32], m: &[u32], c: u32| {
        let mut h = blake3::Hasher::new_keyed(b8(k).try_into().unwrap());
        h.update(b8(m));
        let mut f = h.finalize_xof();
        f.set_position(64 * c as u64);
        let mut o = [0u8; 64];
        f.fill(&mut o);
        o.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect::<Vec<u32>>()
    };
    let u: Vec<u32> = (0..16).map(|j| if j < 8 { vw(1 + j, 0) } else { 0 }).collect();
    let k = b3(&key[8..], &u, sh.pubw[0]);
    let pt = |i: usize, s: usize| {
        let mut p = b3(&k[..8], &[], sh.pubw[i * np + l.ppc - l.nw + s]);
        for j in 0..16 {
            p[j] ^= vw(i, 1 + 16 * s + j)
        }
        p
    };
    let it: Vec<u16> = (1..=sh.nd).flat_map(|i| pt(i, 0)).flat_map(|w| [w as u16, (w >> 16) as u16]).collect();
    if it[..16] != [0; 16] {
        return None;
    }
    let wd = |a: &[u16]| a.chunks(2).map(|c| c[0] as u32 | (c[1] as u32) << 16).collect::<Vec<u32>>();
    let sel = &it[16 + 16 * NP..];
    let mut o = vec![];
    for q in 0..NP {
        let mut cur = wd(&it[16 + 16 * q..32 + 16 * q]);
        for &(i, s) in &sh.seq[q * sh.seq.len() / NP..(q + 1) * sh.seq.len() / NP] {
            let (mut d, e) = (pt(i, s), (sel[i] >> (2 * s) & 3) as usize);
            if e == 3 {
                return None;
            }
            if e > 0 {
                for j in 0..8 {
                    cur[j] ^= d[8 * e - 8 + j]
                }
            }
            for j in 0..16 {
                d[j] ^= cur[j % 8]
            }
            o.extend(&cur);
            o.extend(&d);
            cur = b3(&cur, &d, sh.pubw[i * np + 2 * s])[..8].to_vec()
        }
        if cur != wd(&x[16 * q..16 * q + 16]) {
            return None;
        }
    }
    let mut a = wn(D_A, &[key, &[0; 16]].concat());
    for c in 0..WL {
        let s: Vec<u32> = wd(&sel[sh.m + 32 * c..][..32]).iter().zip(&a).map(|(x, y)| x ^ y).collect();
        a = wn(D_W, &if sel[(c + 2) * 12 / l.kr] >> 15 == 0 { [a, s] } else { [s, a] }.concat())
    }
    if a == wd(&x[16 * NP..]) { Some(o) } else { None }
}
