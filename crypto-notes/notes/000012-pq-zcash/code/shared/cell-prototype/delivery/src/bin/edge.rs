//! edge: edge vectors of set L34. H is SHA3-256; lists are hashed as signed 32-bit words; an integer used as a string is little-endian and zero padded.
use delivery::{hash::*, l34::*, *};
fn hx(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn h(b: &[u8]) -> String { let mut o = [0; 32]; sponge([0; 25], 136, 6, &[b], &mut o); hx(&o) }
fn hl(v: impl IntoIterator<Item = i32>) -> String { h(&v.into_iter().flat_map(i32::to_le_bytes).collect::<Vec<_>>()) }
fn le<const N: usize>(n: u64) -> [u8; N] { let mut o = [0; N]; o[..8].copy_from_slice(&n.to_le_bytes()); o }
fn least(f: impl Fn(u64) -> bool) -> u64 { (0..).find(|n| f(*n)).unwrap() }
/// x_i >> 1 for the first l words
fn xs(w: &[u8], l: usize) -> impl Iterator<Item = i32> + '_ { w[..4 * l].chunks(4).map(|c| (u32::from_le_bytes(c.try_into().unwrap()) >> 1) as i32) }
fn main() { const CT: usize = LC + 16; let (sd, d, sg, mu) = ([1; 32], [2; 16], dg(&[3; 32]), Gauss::seed([4; 32])); let k = Gauss::key(&dg(&sd)); let s = |sd: &[u8]| { let mut w = [0; LS]; four(0, &[sd], &mut w); w };
    println!("T {}", hl(cs().t.concat()));
    let mut w = s(&sd); for i in 0..768 { w[4 * i..][..4].copy_from_slice(&(2 * (C1[i / 2 % 139] as u32 - i as u32 % 2) + i as u32 / 4 % 2).to_le_bytes()) } println!("chi.tie {}", hl(chi::<3>(&w).concat()));
    for b in [BK, BU, BV] { let m = (1 << b) - 1; println!("rd.{b} {}\nlf.{b} {}", hl((0..Q).flat_map(|y| [(0, 0), (0, Q - 1), (m, 0), (m, Q - 1)].map(|x| rd(b, y, x.0, x.1)))), hl((0..Q).flat_map(|t| [0, 1, m].map(|y| lf(b, y, t).rem_euclid(Q))))) }
    for (n, x) in [("key.tie", least(|n| xs(&s(&le::<32>(n)), 768).any(|x| C1.contains(&x)))), ("key.esc", least(|n| xs(&s(&le::<32>(n)), 768).any(|x| x >= C1[138])))] { println!("{n} {x} {}", h(&Gauss::addr(&Gauss::key(&[x, 0, 0, 0]), &d, &sg))) }
    for (n, x) in [("err.esc", least(|n| { let mut w = [0; LE]; four(2, &[&sd, &le::<16>(n), &by(&sg)], &mut w); let r = xs(&w, 256 * L).any(|x| x >= C1[138]); r })), ("A.top", least(|n| { let mut w = [0; LX]; four(1, &[&le::<16>(n), &by(&sg)], &mut w); w[..1536 * L].chunks(2).any(|c| c == [255; 2]) }))] { println!("{n} {x} {}", h(&Gauss::addr(&k, &le(x), &sg))) }
    for x in [0, 255] { println!("enc.{x} {}\nz.{x} {}", h(&(0..8).flat_map(|a| Gauss::enc(&d, &sg, &[x; EK], &mu, &[a, 0, 0, 0])).collect::<Vec<_>>()), hl(Gauss::phase(&k, &[x; CT]))) }
    let z = |n| Gauss::phase(&k, &le::<CT>(n)); let de = |n, q: i32| code::decode(&z(n).map(|z| q - 4 * z.abs()));
    for (n, v) in [("z.top", 32768), ("z.low", -32768)] { let x = least(|n| z(n).contains(&v)); println!("{n} {x} {}", hl(z(x))) }
    for (n, q) in [("L.dn", Q - 1), ("L.up", Q + 1)] { let x = least(|n| de(n, q) != de(n, Q)); println!("{n} {x} {}", hx(&de(x, Q))) }
    for m in [1, 2, 4] { println!("decode.{m} {}", hx(&code::decode(&std::array::from_fn(|i| ((i * i * i / 11 + i / 3) % m) as i32 - m as i32 / 2)))) }
    for m in [16, 256, 10000] { println!("bulk.{m} {}", h(&(0..m).flat_map(|n| { let x = [n, 0, 0, 0]; let ek = Gauss::addr(&Gauss::key(&x), &le(n), &x); let c = Gauss::enc(&le(n), &x, &ek, &le(n), &x); [ek, c].concat() }).collect::<Vec<_>>())) } }
