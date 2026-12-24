// rustc -O --edition 2021 main.rs
// main test Q (Q = 0..3): one quarter of the exhaustive comparison of the circuits with the integer rule
// main slot FILL FOREST_DEPTH TILE_DEPTH | main catchup GROUPS TILE_DEPTH PAIR: gate counts
// The public digest is computed from the ledger outside the circuit.
// With cargo, the circuits run on the prover of ../../../shared/blake3-proof (proved.rs), and slot and catchup also
// prove them.
#[cfg(not(feature = "proved"))]
mod gates;
#[cfg(feature = "proved")]
#[path = "proved.rs"]
mod gates;
#[cfg(feature = "proved")]
#[path = "../../routed-nullifiers/circuit/measure.rs"]
mod measure;
use gates::*;
include!("slot.rs");
include!("catchup.rs");
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n = |i: usize| a[i].parse::<usize>().unwrap();
    if !matches!((a.get(1).map(|s| &s[..]), a.len()), (Some("test"), 3) | (Some("slot" | "catchup"), 5)) {
        eprintln!("usage: main test Q | slot FILL FOREST_DEPTH TILE_DEPTH | catchup GROUPS TILE_DEPTH PAIR");
        std::process::exit(2)
    }
    let w0 = |n: Note, u: u64, pos| W {
        n,
        real: true,
        spend: true,
        pos,
        ck: None,
        mint: 0,
        port: None,
        usep: false,
        rd: [true; 3],
        src: [u - 3, u - 2, u - 1],
        lie: false,
        emit: 0,
    };
    let cp = |l: &L, w: &C, so: u64, mo: &Dg| {
        [
            &l.ctx()[..],
            &[w.pin.is_some() as u64],
            &w.pin.map_or([0; 4], |c| psi(&w.mk, 1, w.s, c)),
            &psi(mo, 2, so, w.c),
        ]
        .concat()
    };
    if a[1] == "slot" {
        let u = 40;
        let (x, y) = (Note { id: 1, s0: 3 }, Note { id: 2, s0: u - 3 });
        let l = led(u, n(3), n(4), x, y, u - 3, 99, false);
        let w = [W { ck: Some(u - 3), ..w0(x, u, 2) }, w0(y, u, 1)];
        count(&a[1..5].join(","), &|c, bad| {
            let w = [W { rd: [!bad, true, true], ..w[0] }, w[1]];
            part(c, &l, n(2), &w, &|t| pubs(&l, &w, t, 0))
        });
        return;
    }
    if a[1] == "catchup" {
        let (g, p) = (n(2) as u64, n(4) > 0);
        let x = Note { id: 1, s0: 0 };
        let l = led(27 * g, 3, n(3), x, x, 0, 9999, p);
        let w = C {
            mk: x.keys().1,
            pin: None,
            s: 0,
            c: 27 * g << 2 * p as u64,
            g: (0..g).collect(),
            on: vec![true; 27 * n(2)],
            sh: 0,
            lie: false,
        };
        count(&a[1..5].join(","), &|c, bad| {
            let w = C { c: w.c + bad as u64, ..w.clone() };
            cu(c, &l, p, &w, &cp(&l, &w, 0, &w.mk))
        });
        return;
    }
    // the numbered checks: a cheat that is refused, and passes once the check is left out
    if n(2) == 0 {
        let u = 9;
        for k in 1..12 {
            for skip in [0, k] {
                CHEAT.set((k, skip));
                let mut c = Cx::new();
                let (s0, ca, sp) = match k {
                    2 => (u - 3, u, u - 2),
                    3 => (u - 3, u, 99),
                    8 => (0, 1 << 32, 99),
                    9 => (1 << 33, u, 99),
                    _ => (u, u, 99),
                };
                let (x, y) = (Note { id: 1, s0 }, Note { id: 2, s0: u });
                let l = led(u, 3, 3, x, y, ca, sp, false);
                let w = W { rd: [k == 2; 3], ..w0(x, u, 0) };
                let w = [
                    match k {
                        4 => W { real: false, n: Note { id: 7, s0 }, ..w },
                        8 => W { ck: Some(ca), pos: 2, ..w },
                        9 => W { spend: false, emit: 1 << 32, ..w },
                        _ => w,
                    },
                    W { rd: [false; 3], ..w0(y, u, 1) },
                ];
                if k < 10 {
                    part(&mut c, &l, 2, &w, &|t| pubs(&l, &w, t, 0))
                } else {
                    let w = C {
                        mk: x.keys().1,
                        pin: None,
                        s: 0,
                        c: 0,
                        g: vec![0],
                        on: vec![false; 27],
                        sh: if k == 10 { 1 << 31 } else { 0 },
                        lie: false,
                    };
                    cu(&mut c, &l, false, &w, &cp(&l, &w, 0, &w.mk))
                }
                assert_eq!(c.ok, skip > 0, "check {k}")
            }
        }
        CHEAT.set((0, 0));
        println!("11 numbered checks each refuse a cheat that passes without them")
    }
    // slot: every combination of free witness choices against the rule evaluated on integers
    let (mut acc, mut tot, mut named) = (0, 0, 0);
    let u = 6 + n(2) as u64;
    for s0 in u - 5..=u + 1 {
        for ca in [s0, u - 3, u - 1, u] {
            for sp in [u - 4, u - 3, u - 2, u - 1, 99] {
                let (x, y) = (Note { id: 1, s0 }, Note { id: 2, s0: u });
                let l = led(u, 3, 3, x, y, ca, sp, false);
                let b = W { real: false, spend: false, rd: [false; 3], ..w0(y, u, 4) };
                let run = |w: W, bad| {
                    let w = [w, b];
                    let mut c = Cx::new();
                    part(&mut c, &l, 1, &w, &|t| pubs(&l, &w, t, bad));
                    c.ok
                };
                for md in 0..4 {
                    for src in 0..3 {
                        for po in 0..7u64 {
                            for up in [false, true] {
                                for rd in 0..8 {
                                    for emit in [u - 1, u, u + 1] {
                                        if md != 1 && emit != u {
                                            continue;
                                        }
                                        let ck = [None, Some(ca), Some(ca + 1)][src];
                                        let z0 = ck.unwrap_or(s0);
                                        let port = if po == 0 {
                                            None
                                        } else {
                                            Some((z0 + (po - 1) % 3 - 1, u - 3 + (po - 1) / 3 * 2))
                                        };
                                        let w = W {
                                            real: md & 1 == 1,
                                            spend: md > 1,
                                            ck,
                                            pos: if src > 0 { 2 } else { 0 },
                                            port,
                                            usep: up,
                                            rd: [rd & 1 > 0, rd & 2 > 0, rd & 4 > 0],
                                            emit,
                                            ..w0(x, u, 0)
                                        };
                                        let mut ok = (w.real || !w.spend && po == 0)
                                            && (src < 2 || !w.real)
                                            && (po > 0 || !up)
                                            && port.map_or(true, |p| p.0 <= z0);
                                        let mut z = if up { port.map_or(0, |p| p.1) } else { z0 };
                                        for i in 0..3 {
                                            if w.rd[i] {
                                                let y = u - 3 + i as u64;
                                                ok &= y <= z && y != sp;
                                                z = y + 1
                                            }
                                        }
                                        ok &= if w.spend { z >= u } else { !w.real || emit <= z };
                                        assert_eq!(run(w, 0), ok);
                                        tot += 1;
                                        if ok {
                                            acc += 1;
                                            let mut no = |w: W, b| {
                                                assert!(!run(w, b));
                                                named += 1
                                            };
                                            if po > 0 {
                                                no(w, 1)
                                            }
                                            if w.spend {
                                                no(w, 2);
                                                no(w, 3)
                                            } else {
                                                no(w, 4)
                                            }
                                            if rd > 0 {
                                                no(W { lie: true, ..w }, 0);
                                                no(W { src: [u - 2, u - 1, u], ..w }, 0)
                                            }
                                            if w.real {
                                                no(W { pos: 1, ..w }, 0);
                                                no(W { n: Note { id: 7, s0 }, ..w }, 0);
                                                no(W { n: Note { id: 1, s0: s0 + 1 }, ..w }, 0);
                                                no(W { ck: Some(u), pos: 3, mint: 1, ..w }, 0);
                                                no(W { ck: Some(u), pos: 3, ..w }, 0)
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
    println!(
        "slot: {} witness combinations match the integer rule ({} accepted), {} named forgeries refused",
        tot, acc, named
    );
    let (mut acc, mut tot, mut named) = (0, 0, 0);
    for p in [false, true] {
        let m = if p { 4 } else { 1 };
        for u in [30u64, 53] {
            if n(2) != 2 * p as usize + (u > 30) as usize {
                continue;
            }
            for sp in [5, 26, 27, 29, 999] {
                let x = Note { id: 1, s0: 0 };
                let l = led(u, 3, 3, x, x, 0, sp, p);
                let mk = x.keys().1;
                let run = |w: &C, so, mo: &Dg| {
                    let mut c = Cx::new();
                    cu(&mut c, &l, p, w, &cp(&l, w, so, mo));
                    c.ok
                };
                for g in [[0u64, 1], [1, 0], [1, 1]] {
                    for lo in [0u64, 5, 6, 26, 27, 28, 30] {
                        for hi in [5, 6, 27, 28, 29, 30, 31, 53, 54] {
                            for hole in [99, 28] {
                                for d in 0..3 {
                                    for pin in [false, true] {
                                        for dc in 0..2 {
                                            let st = (m * lo + d).max(1) - 1;
                                            let ys: Vec<u64> =
                                                (0..54).map(|j| 27 * g[j / 27] + j as u64 % 27).collect();
                                            let on: Vec<bool> =
                                                ys.iter().map(|&y| lo <= y && y < hi && y != hole).collect();
                                            let (mut z, mut ok) = (st, true);
                                            for (j, &y) in ys.iter().enumerate() {
                                                if on[j] {
                                                    ok &= m * y <= z && y < u && y != sp;
                                                    z = m * (y + 1)
                                                }
                                            }
                                            let w = C {
                                                mk,
                                                pin: if pin { Some(st) } else { None },
                                                s: if pin { 0 } else { st },
                                                c: z + dc,
                                                g: g.to_vec(),
                                                on,
                                                sh: 0,
                                                lie: false,
                                            };
                                            ok &= dc == 0;
                                            assert_eq!(run(&w, w.s, &mk), ok);
                                            tot += 1;
                                            if ok {
                                                acc += 1;
                                                assert!(!run(&w, w.s + 1, &mk) && !run(&w, w.s, &[5; 4]));
                                                named += 2;
                                                if w.on.iter().any(|&b| b) {
                                                    for k in [
                                                        C { lie: true, ..w.clone() },
                                                        C { sh: 1, s: w.s + 9, pin: None, ..w.clone() },
                                                        C { g: vec![2, 2], s: 999, pin: None, ..w.clone() },
                                                    ] {
                                                        assert!(!run(&k, k.s, &mk));
                                                        named += 1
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
        }
    }
    println!(
        "catch-up (unit and pair): {} combinations match ({} accepted), {} named forgeries refused",
        tot, acc, named
    )
}
