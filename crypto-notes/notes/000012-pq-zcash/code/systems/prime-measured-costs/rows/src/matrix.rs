//! Rows as matrices: an app laid alone in set-up mode, then its glue rows and block relations evaluated on the words that witness mode writes. No prover runs.
use crate::{gadgets::*, step::*};
pub struct Mat {
    sh: Shape,
    top: Vec<Csr>,
    app: App,
    k: usize,
    na: usize,
}
fn lay(m: Mode, sh: &Shape, app: &App, kid: &[Dg], w: &Wit) -> (Table, Vec<Csr>) {
    let mut c = Cx::new(m, sh);
    let k: Vec<Dv> = kid.iter().map(|x| c.digest(x)).collect();
    let d = app(&mut c, &k, w);
    for i in 0..4 {
        c.public(1 + i, &d[i])
    }
    let (w, ci) = c.finish(0);
    (w, ci.map_or(vec![], |x| x.top))
}
impl Mat {
    pub fn new(s: &Spec) -> Mat {
        let (sh, app, k) = (&s.shape, s.app.clone(), s.slots.len());
        let mut c = Cx::native();
        let kk = vec![c.cd(&Z); k];
        app(&mut c, &kk, &());
        Mat { na: sh.zb() + c.n.alu, sh: sh.clone(), top: lay(Mode::Setup, sh, &app, &vec![Z; k], &()).1, app, k }
    }
    pub fn words(&self, kid: &[Dg], w: &Wit) -> Table {
        assert!(kid.len() == self.k);
        lay(Mode::Witness, &self.sh, &self.app, kid, w).0
    }
    /** rows that fail: product, linear, dot, block */
    pub fn fails(&self, y: &Table) -> [usize; 4] {
        let (st, t) = (y.stride, &self.top);
        let ev = |s: usize, r: usize| {
            t[s].row(r).iter().fold(F::ZERO, |a, e| a + e.1.mulk(y.w[(e.0 as usize >> 8) * st + (e.0 as usize & 255)]))
        };
        [
            (0..t[0].ptr.len()).filter(|r| ev(0, *r) * ev(1, *r) != ev(2, *r)).count(),
            (0..t[3].ptr.len()).filter(|r| !ev(3, *r).is_zero()).count(),
            (0..t[S_DC].ptr.len())
                .filter(|r| (0..8).fold(F::ZERO, |a, i| a + ev(S_DA + i, *r) * ev(S_DB + i, *r)) != ev(S_DC, *r))
                .count(),
            (self.sh.zb()..self.sh.cap())
                .filter(|b| {
                    let z = &y.w[b * st..];
                    (*b < self.na && {
                        let s = z[J_X] as u128 + z[J_Y] as u128 + (z[J_CO] >> 1 & 1) as u128;
                        z[J_C] != s as u64 ^ z[J_X] ^ z[J_Y]
                            || z[J_CO] != z[J_CO] & 2 | (s >> 64) as u64
                            || z[J_AND] != z[J_X] & z[J_Y]
                    }) || z[J_LF] >> CTL & 1 == 1
                        && (crate::hash::compress(
                            z[J_K..J_K + 4].try_into().unwrap(),
                            z[J_M..J_M + 8].try_into().unwrap(),
                            z[J_T],
                            z[J_LF] & 0xff_0000_00ff,
                        ) != z[J_OUT..J_OUT + 4]
                            || z[J_LF] >> 63 == 1
                                && crate::hash::compress64(
                                    z[J_K..J_K + 4].try_into().unwrap(),
                                    z[J_M..J_M + 8].try_into().unwrap(),
                                    z[J_T],
                                    z[J_LF] & 0xff_0000_00ff,
                                )[1] != z[J_CUR..J_CUR + 4]
                            || (0..12).any(|i| {
                                z[J_LF] >> (CTL + 1 + i / 2) & 1 == 1
                                    && z[if i < 4 { J_K + i } else { J_M + i - 4 }] != z[J_CUR + i % 4]
                            }))
                })
                .count(),
        ]
    }
    pub fn cols(&self) -> Vec<usize> {
        let st = self.sh.stride();
        let mut v: Vec<usize> =
            self.top.iter().flat_map(|m| m.ent.iter().map(|e| (e.0 as usize >> 8) * st + (e.0 as usize & 255))).collect();
        v.sort();
        v.dedup();
        v
    }
    pub fn holds(&self, kid: &[Dg], w: &Wit) -> bool {
        self.fails(&self.words(kid, w)) == [0; 4]
    }
}
