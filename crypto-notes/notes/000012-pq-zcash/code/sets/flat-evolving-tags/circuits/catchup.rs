#[derive(Clone)]
struct C {
    mk: Dg,
    pin: Option<u64>,
    s: u64,
    c: u64,
    g: Vec<u64>,
    on: Vec<bool>,
    sh: u64,
    lie: bool,
}
// Catch-up proof: G groups of 27 tiles of the archive tree X. C.pin is the pointer in the imported port, if there is
// one.
// pair: index i of X holds pair tile i, the tag is tau_2i and the pointer counts half epochs. No index is bound, since
// y is in the tweak of each triple of the tile.
fn cu(c: &mut Cx, l: &L, pair: bool, w: &C, pubs: &[u64]) {
    let cx: Vec<Kv> = l.ctx().iter().map(|&v| c.word(v)).collect();
    let mk = c.digest(&w.mk);
    let fl = c.bit(w.pin.is_some());
    let (s, ci, co) = (c.word(w.s), c.word(w.pin.unwrap_or(0)), c.word(w.c));
    let (s1, s2) = (c.digest(&[1; 4]), c.digest(&[2; 4]));
    let pi = c.hw(tw(6, 0), &[&mk[..], &s1, &[s.clone(), ci.clone()]].concat());
    let po = c.hw(tw(6, 0), &[&mk[..], &s2, &[s.clone(), co.clone()]].concat());
    let mut z = c.selk(&fl, &s, &ci);
    let one = c.ck(1);
    for (gi, &g) in w.g.iter().enumerate() {
        let mut y = c.word(27 * g + w.sh);
        must!(10, low(c, &y, 31));
        let tg = if pair { vec![] } else { tags(c, &mk, &y, 27) };
        let t = c.ck(tw(7, 1));
        let mut lv = vec![];
        for a in 0..9 {
            let (r, o) = c.h(&t, &std::array::from_fn(|x| l.x.g(0, 27 * g as usize + 3 * a + x / 4)[x % 4]));
            lv.push(o);
            for b in 0..3 {
                let j = 3 * a + b;
                let on = c.bit(w.on[27 * gi + j]);
                let n = add(c, &y, 1);
                let key: Dv = if pair {
                    let t = c.ck(TAG);
                    c.hw(0, &[&mk[..], &[t, y.scale(2)]].concat())
                } else {
                    tg[j].clone()
                };
                // pair: stored pointer is Z+1, so 4i-1 <= Z reads 4i <= z and Z := 4i+3 reads z := 4(i+1)
                let (lo, hi) = if pair { (y.scale(4), n.scale(4)) } else { (y.clone(), n.clone()) };
                le(c, &on, &lo, &z);
                let top = read(c, &on, &y, &key, &l.ti[(27 * g as usize + j).min(l.ti.len() - 1)], w.lie);
                gate(c, &on, &top, &r[4 * b..4 * b + 4]);
                z = c.selk(&on, &z, &hi);
                y = n
            }
        }
        let m: Vec<Dv> = lv.chunks(3).map(|x| c.hw(tw(7, 2), &x.concat())).collect();
        let t = c.hw(tw(7, 3), &m.concat());
        let t = l.x.path(c, 3, g as usize, t);
        must!(
            11,
            for i in 0..4 {
                c.eqk(&t[i], &cx[6 + i])
            }
        )
    }
    le(c, &one, &co, &z);
    let z4 = c.cd(&[0; 4]);
    let pi = sel(c, &fl, &z4, &pi);
    let d = hc(c, 3, &[&cx[..], &[fl], &pi, &po].concat());
    c.publish_or_preimage(&hn(3, pubs), &d, [0; 12], &[0; 4])
}
fn count(nm: &str, f: &dyn Fn(&mut Cx, bool)) {
    let (mut c, mut d) = (Cx::new(), Cx::new());
    f(&mut c, false);
    f(&mut d, true);
    assert!(c.ok && !d.ok);
    #[cfg(not(feature = "proved"))]
    println!("{} {:?}", nm, c.n);
    #[cfg(feature = "proved")]
    measure::row(nm, &|c| Cx::wrap(c, &|c| f(c, false)))
}
fn ckl(mk: &Dg, c: u64, md: u64) -> Dg {
    hn(10, &[&ckn(mk, c, 1)[..], &[md, 0, 0, 1, 2]].concat())
}
// forest: note A, note B, ck(A,ca), ck(A,u) as a mint leaf; A recorded as spent at epoch sp
fn led(u: u64, fd: usize, td: usize, a: Note, b: Note, ca: u64, sp: u64, pair: bool) -> L {
    let r = &mut R(u << 20);
    let mk = a.keys().1;
    let ti: Vec<Tile> = (0..u + 1)
        .map(|y| {
            let mut k: Vec<Dg> = (0..y % 7 * 3).map(|_| r.d()).collect();
            if y == sp {
                k.push(tau(&mk, y << pair as u64))
            }
            tile(y, td, k)
        })
        .collect();
    L {
        u,
        fo: Tr::new(0, fd, vec![a.keys().0, b.keys().0, ckl(&mk, ca, 0), ckl(&mk, u, 1), r.d()], [1; 4]),
        x: Tr::new(7, XD, ti[..u as usize].iter().map(|t| t.t.root()).collect(), [1; 4]),
        ti,
    }
}
fn pubs(l: &L, w: &[W; 2], th: &Dg, bad: usize) -> Vec<u64> {
    let mut v = [&th[..], &l.ctx()].concat();
    for (s, w) in w.iter().enumerate() {
        let mk = w.n.keys().1;
        let o = if bad == 1 { Note { id: 99, s0: 0 }.keys().1 } else { mk };
        v.push(w.port.is_some() as u64);
        v.extend(w.port.map_or([0; 4], |p| psi(&o, 2, p.0, p.1)));
        if w.spend && bad != 2 {
            v.extend(tau(&mk, l.filed()));
            v.extend(tau(&mk, l.filed() + 1 + (bad == 3) as u64))
        } else {
            v.extend(xo(&RHO, DUM | (s as u64) << 8, l.filed()))
        }
        v.extend(if w.real != w.spend { ckn(&mk, w.emit, 2) } else { [0; 4] });
        v.push(if w.spend || bad == 4 { value() } else { 0 })
    }
    v
}
