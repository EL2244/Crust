//! part test: the circuit against rules 1 to 6 on integers, and forged witnesses. part prove: proofs at the depths of
//! section 9.
mod ledger;
mod measure;
mod part;
use ledger::*;
use part::*;
use prover::circuit::Cx;
struct R(u64);
impl R {
    fn d(&mut self) -> Dg {
        self.0 += 1;
        hw(tw(63, 0), &[self.0])
    }
}
/// A chain with frontier f: the canonical tiling, a fragment and the last unit tiles. spent lists (key, filing epoch).
struct L {
    f: u64,
    tiles: Vec<Tile>,
    covers: Vec<Vec<usize>>,
    list: Tree,
    notes: Tree,
}
fn led(f: u64, d: Dims, leaves: Vec<Dg>, spent: &[(Dg, u64)], deep: bool) -> L {
    let r = &mut R(f << 32);
    let mut ent: Vec<(Vec<u64>, u64)> = (0..40)
        .map(|i| {
            let e = f - 1 - i * i % f.min(300);
            (entry(&r.d(), e), e)
        })
        .collect();
    ent.extend(spent.iter().map(|(k, e)| (entry(k, *e), *e)));
    let mk = |v: Node, a: u64, b: u64| {
        tile(
            v,
            a,
            b,
            ent.iter().filter(|x| a <= x.1 && x.1 < b).map(|x| ext(&x.0, &v)).collect(),
            deep.then_some(d.tile),
        )
    };
    let mut tiles: Vec<Tile> = canon(f).iter().map(|v| mk(*v, v.a, v.b)).collect();
    let n = tiles.len();
    let mut covers: Vec<Vec<usize>> = (0..=n.saturating_sub(K)).map(|i| (i..n.min(i + K)).collect()).collect();
    tiles.extend((f - K as u64..f).map(|x| mk(unit(x), x, x + 1)));
    covers.push((n..n + K).collect());
    if n > 1 {
        let v = tiles[n - 2].v;
        tiles.push(mk(v, v.b - 1, v.b));
        covers.push(vec![n - 2, n + K, n - 1])
    }
    let mut l =
        L { f, list: Tree::new(LIST, 0, vec![], Z), notes: Tree::new(NOTE, d.note, leaves, empty()), tiles, covers };
    l.list = Tree::new(LIST, DLIST, (0..l.covers.len()).map(|i| cover_digest(&l.recs(i))).collect(), empty());
    l
}
impl L {
    fn recs(&self, i: usize) -> Vec<Rec> {
        let mut r: Vec<Rec> = self.covers[i].iter().map(|&t| self.tiles[t].rec).collect();
        r.resize(K, NULL);
        r
    }
    fn slot(&self, n: Note, at: usize, cov: usize, on: u32) -> Slot {
        let t: Vec<&Tile> = self.covers[cov].iter().map(|&t| &self.tiles[t]).collect();
        let hi = (self.f - 1) / Q;
        let mk = n.mk();
        Slot {
            real: true,
            spend: true,
            n,
            inc: self.notes.path(at),
            recs: self.recs(cov),
            list: self.list.path(cov),
            eras: [hi.max(1) - 1, hi],
            rho: [at as u64, 7, 7, 7],
            look: (0..K)
                .map(|i| {
                    t.get(i).map_or(Look { on: on >> i & 1 == 1, ..Default::default() }, |t| Look {
                        on: on >> i & 1 == 1,
                        second: t.v.a / Q == hi,
                        gap: t.gap(&key(&mk, &t.v)),
                    })
                })
                .collect(),
            ..Default::default()
        }
    }
    /// the statement, computed outside the circuit
    fn part(&self, e: u64, slots: Vec<Slot>, outs: Vec<Out>, port: Dg) -> Part {
        let zeta = [5; 4];
        let sp = |s: &Slot| s.spend;
        let vin: u64 = slots
            .iter()
            .filter(|s| sp(s))
            .map(|s| if s.n.mu == 1 { s.n.amt } else { s.n.val.wrapping_sub(s.n.amt) })
            .fold(0, u64::wrapping_add);
        let mut x = [
            &self.notes.root()[..],
            &self.list.root(),
            &[e, self.f],
            &[9; 4],
            &entry_tweaks(e),
            &[outs.iter().fold(vin, |s, o| s.wrapping_sub(o.val))],
            &port,
            &input_digest(&zeta, &slots.iter().map(|s| if sp(s) { s.n.lam() } else { empty() }).collect::<Vec<_>>()),
        ]
        .concat();
        for s in &slots {
            x.extend(entry(&if sp(s) { s.n.mk() } else { hw(tw(DUM, 0), &s.rho) }, e))
        }
        for (i, o) in outs.iter().enumerate() {
            x.extend(if o.is_ck { ck(&slots[i].n.mk(), slots[i].s2, slots[i].ctr2) } else { cm(&o.rcm, &o.pk, o.val) });
            x.push(0)
        }
        Part { x, slots, outs, zeta }
    }
}
fn note(r: &mut R, s0: u64, mu: u64) -> Note {
    Note { nk: r.d(), ak: r.d(), rcm: r.d(), val: 1000, mu, amt: 10, pos: (s0 << LOG_L | 77) << 32 | 5, eta: r.d() }
}
fn out(r: &mut R, val: u64) -> Out {
    Out { is_ck: false, rcm: r.d(), pk: r.d(), val }
}
/// For each numbered check, a witness that is refused, and passes once the check is left out. Check 20 follows from 12
/// and 21.
fn single() {
    let (d, f, r) = (Dims { note: 3, tile: 3, fill: 0 }, 130, &mut R(1 << 40));
    let mut seen = vec![];
    let mut only = |n: u32, w: &Part| {
        for skip in [0, n] {
            SKIP.set(skip);
            let mut c = Cx::native();
            part(&mut c, d, w);
            assert_eq!(c.ok, skip > 0, "check {n}")
        }
        SKIP.set(0);
        seen.push(n)
    };
    let (b, all, outs) =
        (note(r, f, 0), (1 << canon(f).len()) - 1, |x: u64, y: u64| vec![out(&mut R(9), x), out(&mut R(19), y)]);
    // a sits at 0 to 2 and b at 3; at 4 is an output whose opening is also the input of a checkpoint of a
    let chain = |a: &Note, spent: &[u64]| {
        led(
            f,
            d,
            vec![a.lam(), a.lam(), a.lam(), b.lam(), leaf(&cm(&a.mk(), &[1, 0, 0, 0], 0), 0, 0, 0, &Z)],
            &spent.iter().map(|e| (a.mk(), *e)).collect::<Vec<_>>(),
            false,
        )
    };
    let two = |l: &L, s: Slot| l.part(f, vec![s, l.slot(b, 3, 0, 0)], outs(3, 4), empty());
    let a = note(r, 3, 0);
    let (l, mk) = (chain(&a, &[]), a.mk());
    let s = l.slot(a, 0, 0, all);
    let w = two(&l, s.clone());
    let with = |g: &dyn Fn(&mut Slot)| {
        let mut u = s.clone();
        g(&mut u);
        two(&l, u)
    };
    only(1, &with(&|u| u.inc[0].0 = 3));
    only(7, &two(&l, l.slot(a, 0, 0, all - 1)));
    only(19, &two(&l, l.slot(a, 0, 0, 0)));
    only(8, &two(&l, Slot { real: false, ..l.slot(note(r, f, 0), 0, 0, 0) }));
    only(11, &with(&|u| (u.real, u.spend, u.src) = (false, false, 6)));
    only(13, &two(&l, l.slot(note(r, f, 0), 0, 0, 0)));
    only(18, &with(&|u| u.list[0].1[0][0] ^= 1));
    let late = |src| Slot { src, s: f, ctr: 2, ..l.slot(a, 0, 0, 0) };
    only(16, &two(&l, late(2)));
    only(17, &two(&l, late(3)));
    let stop = |s2| Slot { spend: false, s2, ctr2: 2, ..s.clone() };
    let pair = |x: Slot, y: Slot| l.part(f, vec![x, y], outs(3, 4), empty());
    only(9, &pair(stop(f), Slot { src: 4, s: f, ctr: 2, ..s.clone() }));
    only(10, &l.part(f, vec![Slot { src: 5, s: 7, ctr: 2, ..s.clone() }], outs(3, 4), ck(&mk, 7, 2)));
    only(14, &pair(Slot { spend: true, ..stop(f) }, late(2)));
    only(15, &pair(stop(3), late(2)));
    only(21, &pair(Slot { look: late(0).look, ..stop(f) }, late(2)));
    for (n, i) in [(22, 30), (23, 34), (24, 35), (25, 36), (35, 50), (36, 21), (37, 26)] {
        let mut v = w.clone();
        v.x[i] ^= 1;
        only(n, &v)
    }
    let mut v = l.part(f, vec![], outs(3, 4), empty());
    v.x[21] = 0;
    only(36, &v);
    let mut v = w.clone();
    v.x[59] = 5;
    only(32, &v);
    only(30, &l.part(f, w.slots.clone(), outs(1000, 981), empty()));
    only(31, &l.part(f, w.slots.clone(), outs(!0, 4), empty()));
    let carry = |val| vec![Out { is_ck: true, val, ..Default::default() }, out(&mut R(19), 4)];
    only(33, &l.part(f, w.slots.clone(), carry(0), empty()));
    only(34, &l.part(f, vec![stop(f), w.slots[1].clone()], carry(3), empty()));
    // leaves that an honest chain never holds
    for (n, val, mu, amt) in [(26, 1000, 2, 10), (27, !0, 0, 10), (28, 1000, 1, !0), (29, 5, 0, 10)] {
        let a = Note { val, mu, amt, ..a };
        let l = chain(&a, &[]);
        let mut v = two(&l, l.slot(a, 0, 0, all));
        if mu == 2 {
            v.x[21] = (990 ^ (990 ^ 10) << 1) + 990 - 7
        }
        only(n, &v)
    }
    // a was spent in the second tile
    let l = chain(&a, &[l.tiles[1].a]);
    let (s, t) = (l.slot(a, 0, 0, all), &l.tiles[1]);
    let k = key(&mk, &t.v);
    let with = |g: &dyn Fn(&mut Look)| {
        let mut u = s.clone();
        g(&mut u.look[1]);
        two(&l, u)
    };
    only(5, &with(&|_| ()));
    only(4, &with(&|u| u.gap = t.gap(&[k[0], k[1], k[2] + 256])));
    only(2, &with(&|u| (u.second, u.gap) = (false, t.gap(&key(&mk, &Node { a: 0, ..t.v })))));
    only(6, &with(&|u| (u.gap.keys, u.gap.g) = ([[0; 3], [0; 3], [0; 3], TOP].concat().try_into().unwrap(), 2)));
    only(12, &two(&l, Slot { src: 1, s: tw(CK, 0) ^ tw(CM, 0), ctr: 1, ..l.slot(a, 4, 0, 0) }));
    // a was spent in the first tile, and two sums of three keys of a leaf enclose its key
    only(
        3,
        &(0..)
            .find_map(|_| {
                let a = note(r, 3, 0);
                let l = chain(&a, &[50]);
                let (t, mut s) = (&l.tiles[0], l.slot(a, 0, 0, all));
                let k = key(&a.mk(), &t.v);
                let sum = |u: &[Key]| -> Key { std::array::from_fn(|j| u[0][j] ^ u[1][j] ^ u[2][j]) };
                let i = (0..t.u.len() / 3).find(|i| sum(&t.u[3 * i..]) < k && k < sum(&t.u[3 * i + 1..]))?;
                s.look[0].gap =
                    Gap { keys: t.u[3 * i..3 * i + 4].concat().try_into().unwrap(), g: 3, path: t.t.path(i) };
                Some(two(&l, s))
            })
            .unwrap(),
    );
    seen.sort();
    seen.dedup();
    println!("{} of 37 checks each refuse a witness that passes without them", seen.len())
}
fn main() {
    let r = &mut R(1);
    if std::env::args().nth(1).as_deref() == Some("prove") {
        let f = 2 * Q + 125; // seven tiles: two eras and five inner nodes
        for (load, note_d, tile) in [("100/s", 30, 20), ("50,000/s", 36, 26)] {
            for (m, fill) in [(1, 0), (2, 0), (4, 0), (0, 1308), (2, 1308)] {
                let d = Dims { note: note_d, tile, fill };
                let n: Vec<Note> = (0..m).map(|_| note(r, 3, 0)).collect();
                let l = led(f, d, n.iter().map(|n| n.lam()).collect(), &[], true);
                assert_eq!(l.covers[0].len(), K);
                let w = l.part(
                    f + 1,
                    (0..m).map(|i| l.slot(n[i], i, 0, 127)).collect(),
                    vec![out(r, 300 * m.min(1) as u64), out(r, 400 * m.min(1) as u64)],
                    empty(),
                );
                measure::row(&format!("{load} inputs {m} filler {fill}"), &|c| part(c, d, &w))
            }
        }
        return;
    }
    let d = Dims { note: 3, tile: 3, fill: 2 };
    let ok = |w: &Part| {
        let mut c = Cx::native();
        part(&mut c, d, w);
        c.ok
    };
    let (mut tot, mut acc, mut forged) = (0, 0, 0);
    for f in [9, 125, 126, 130, 377, 500] {
        for s0 in [0, f - 8, f - 2, f] {
            for back in [0, 1, 2, 7, 200] {
                for mu in 0..2 {
                    let (a, b) = (note(r, s0, mu), note(r, f, 0));
                    let mk = a.mk();
                    let sp = (back > 0 && back <= f).then(|| f - back);
                    let cs = (s0 + f) / 2;
                    let (cpos, ceta) = (f << 44 | 3, r.d());
                    let l = led(
                        f,
                        d,
                        vec![
                            a.lam(),
                            b.lam(),
                            leaf(&ck(&mk, cs, 1), 0, 0, cpos, &ceta),
                            leaf(&ck(&mk, f, 1), 1, 0, cpos, &ceta),
                        ],
                        &sp.map_or(vec![], |e| vec![(mk, e)]),
                        back % 2 == 1,
                    );
                    let e = f + back % 2;
                    for cov in 0..l.covers.len() {
                        for on in [0, 127, 126, 125, 63, 7, 5, 96, 64, 1] {
                            for src in [0, 1, 3] {
                                for mode in 0..3 {
                                    for s2 in [f - 1, f] {
                                        if mode != 1 && s2 != f {
                                            continue;
                                        }
                                        let s = Slot {
                                            real: mode > 0,
                                            spend: mode == 2,
                                            src,
                                            s: cs,
                                            ctr: 1,
                                            ckpos: cpos,
                                            cketa: ceta,
                                            s2,
                                            ctr2: 2,
                                            ..l.slot(a, if src == 1 { 2 } else { 0 }, cov, on)
                                        };
                                        // the rule on integers
                                        let (mut z, mut good) = (if mode > 0 && src > 0 { cs } else { s0 }, true);
                                        for i in 0..K {
                                            if on >> i & 1 == 1 {
                                                match l.covers[cov].get(i).map(|&t| &l.tiles[t]) {
                                                    None => good = false,
                                                    Some(t) => {
                                                        good &= t.a <= z
                                                            && !sp.is_some_and(|e| t.a <= e && e < t.b)
                                                            && (t.v.slot == 5 || s.eras.contains(&(t.v.a / Q)));
                                                        z = z.max(t.b)
                                                    }
                                                }
                                            }
                                        }
                                        good &= [true, s2 <= z, z >= f][mode];
                                        // the second slot spends a fresh note, or carries on from the first slot's
                                        // checkpoint
                                        let t = if mode == 1 && s2 == f {
                                            Slot { src: 2, s: f, ctr: 2, ..l.slot(a, 0, 0, 0) }
                                        } else {
                                            l.slot(b, 1, 0, 0)
                                        };
                                        let port = if src == 3 { ck(&mk, cs, 1) } else { empty() };
                                        let mk_part = |s: &Slot, t: &Slot| {
                                            l.part(
                                                e,
                                                vec![s.clone(), t.clone()],
                                                vec![
                                                    Out {
                                                        is_ck: mode == 1,
                                                        val: if mode == 1 { 0 } else { 3 },
                                                        ..out(&mut R(9), 0)
                                                    },
                                                    out(&mut R(19), 4),
                                                ],
                                                port,
                                            )
                                        };
                                        let w = mk_part(&s, &t);
                                        assert_eq!(
                                            ok(&w),
                                            good,
                                            "f {f} s0 {s0} back {back} cov {cov} on {on} src {src} mode {mode}"
                                        );
                                        tot += 1;
                                        if !good {
                                            continue;
                                        }
                                        acc += 1;
                                        if acc % 8 != 0 {
                                            continue;
                                        }
                                        let mut no = |w: Part| {
                                            assert!(!ok(&w), "forgery {forged} accepted");
                                            forged += 1
                                        };
                                        for i in (0..w.x.len()).filter(|i| !(10..14).contains(i) && (i + tot) % 7 == 0)
                                        {
                                            let free = i == 8
                                                || i < 4 && src == 3 && t.src == 2
                                                || i == 19 && w.x[20] == 0
                                                || (22..26).contains(&i) && !(mode > 0 && src == 3)
                                                || i == 54 && mode != 1
                                                || i == 59;
                                            if !free {
                                                let mut v = w.clone();
                                                v.x[i] ^= if i == 9 { 1 << 20 } else { 1 };
                                                no(v)
                                            }
                                        }
                                        let mut v = w.clone();
                                        v.x[59] = 5;
                                        no(v);
                                        let mut v = w.clone();
                                        v.outs[1].val += 1;
                                        no(v);
                                        if mode > 0 {
                                            let mut u = s.clone();
                                            u.recs[0][5] ^= 1 << 33;
                                            no(mk_part(&u, &t));
                                            no(mk_part(&Slot { src: 2, ..s.clone() }, &t));
                                            if src == 0 {
                                                let mut u = s.clone();
                                                u.n.pos += 1 << 44;
                                                no(mk_part(&u, &t));
                                                u = s.clone();
                                                u.n.mu ^= 1;
                                                no(mk_part(&u, &t));
                                                u = s.clone();
                                                u.n.val += 1;
                                                no(mk_part(&u, &t))
                                            } else {
                                                no(mk_part(&Slot { s: cs + 1, ..s.clone() }, &t));
                                                no(mk_part(
                                                    &Slot {
                                                        s: f,
                                                        src: 1,
                                                        inc: l.notes.path(3),
                                                        ctr: if cs == f { 3 } else { 1 },
                                                        ..s.clone()
                                                    },
                                                    &t,
                                                ))
                                            }
                                        }
                                        if mode != 1 {
                                            no(mk_part(&s, &Slot { src: 2, s: s.s2, ctr: 2, ..l.slot(a, 0, 0, 0) }));
                                            let mut v = w.clone();
                                            v.outs[0].is_ck = true;
                                            v.outs[0].val = 0;
                                            no(l.part(e, v.slots, v.outs, port))
                                        }
                                        for i in (0..K).filter(|i| on >> i & 1 == 1) {
                                            let mut u = s.clone();
                                            u.look[i].gap.keys =
                                                [[0; 3], [0; 3], [0; 3], TOP].concat().try_into().unwrap();
                                            u.look[i].gap.g = 2;
                                            no(mk_part(&u, &t));
                                            u = s.clone();
                                            u.look[i].gap.g = (u.look[i].gap.g + 1) % 3;
                                            no(mk_part(&u, &t));
                                            if l.tiles[l.covers[cov][i]].v.slot < 5 && s.eras[0] != s.eras[1] {
                                                u = s.clone();
                                                u.look[i].second ^= true;
                                                no(mk_part(&u, &t))
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    println!("{tot} witnesses match the rule on integers ({acc} accepted), {forged} forgeries refused");
    single();
    for (load, note_d, tile) in [("100/s", 30, 20), ("50,000/s", 36, 26)] {
        let n = |m: usize| {
            let mut c = Cx::native();
            part(
                &mut c,
                Dims { note: note_d, tile, fill: 0 },
                &Part {
                    x: vec![0; 40 + 10 * m],
                    slots: vec![Default::default(); m],
                    outs: vec![Default::default(); 2],
                    zeta: Z,
                },
            );
            c.n.hash - (40 + 10 * m).div_ceil(8)
        };
        println!(
            "{load}: calls apart from the statement's digest: one slot {}, two inputs and two outputs {}",
            n(2) - n(1),
            n(2)
        )
    }
}
