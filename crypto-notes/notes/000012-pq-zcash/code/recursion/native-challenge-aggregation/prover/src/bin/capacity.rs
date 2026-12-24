use native_seal::{circuit::*, leaf::*, seal::*};
fn main() {
    let sh = shape("11,50,1,1,6,12,50,0,4,12,30,0");
    let n = (1 << sh.nb) - sh.zb() - 1;
    let mut c = Cx::new(Mode::Setup, &sh);
    demo(&mut c, n, 1);
    let mut ci = c.finish().1.unwrap();
    assert!(fits(&ci));
    let l = *ci.m[3].ptr.last().unwrap_or(&0);
    while ci.m[3].ptr.len() <= 6048 {
        ci.m[3].ptr.push(l);
    }
    assert!(!fits(&ci));
    println!("capacity check ok");
}
