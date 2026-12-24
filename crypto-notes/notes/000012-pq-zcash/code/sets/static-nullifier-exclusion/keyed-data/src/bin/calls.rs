//! Hash calls per nullifier in the Cleared and Update circuits, counted by running them, in both hash modes.
//! Also checks that the root of the empty list is nonzero.
use base::Z;
use prover::circuit::Cx;

macro_rules! mode {
    ($name:expr, $x:ident) => {{
        use $x::gadget::{cleared_in, items_in, u_in, UClass};
        println!("{} root of the empty list is nonzero: {}", $name, $x::Tw::new().z != Z);
        let c = 5;
        let mut cx = Cx::native();
        let d = cx.cd(&Z);
        cleared_in(&mut cx, c, 17, &d, None);
        println!("{} Cleared depth 17: {}", $name, cx.n.hash as f64 / 2.0);
        for (n, d) in [(256, 9), (256, 17), (16, 80)] {
            let mut cx = Cx::native();
            items_in(&mut cx, &UClass { c, n, d, k: n / 2, r: 1 }, &[]);
            println!("{} Update depth {d}, {n} keys: {:.2}", $name, cx.n.hash as f64 / n as f64);
        }
        for d in [6, 17] {
            let mut cx = Cx::native();
            let (rt, k) = (cx.cd(&Z), cx.cd(&Z));
            u_in(&mut cx, &$x::Tw::new(), c, d, &rt, &k, &Default::default());
            println!("{} one step depth {d}: {}", $name, cx.n.hash);
        }
    }};
}

fn main() {
    mode!("keyed-data", exclusion);
    mode!("standard", standard);
}
