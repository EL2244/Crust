//! edge : LiveOpen's free epoch at the range's edge, on matrices
use crate::{circuits::*, gadgets::*, matrix::Mat, small::*};
pub fn main() {
    let g = cfg();
    let s = g.get("p");
    let m = Mat::new(s);
    let cm = hx("cm", &[&Z]);
    let l = hd(SECRET, [0, 5, 0], [cm, cm, nw(2), nw(3), Z]);
    for e in [0, ELAST - 1, ELAST, ELAST + 1, 1 << 32, !0] {
        let w = Wt { k: kind("LiveOpen"), l, d: vec![nw(9)], n: vec![e], m: vec![find(TG, &[cm], &cm)], ..Default::default() };
        println!("e {e:x}: holds {}", m.holds(&[hroot(&l), Z], &w))
    }
}
