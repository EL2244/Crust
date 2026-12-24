//! Sizes of the text of Chk.
use key_proof::{format::*, hash::*, joint::*, signer::*, text::*, verify::*};

fn main() {
    for (shape, g) in [(Shape::STANDARD, 10), (Shape::STANDARD, 4), (Shape::SHORT, 4)] {
        let fmt = Format::new(Chain::TEST, shape);
        let id = Account { shared: false, alg: 1, label: [0; 4] };
        let proof = |i| {
            let (u, p) =
                sign(&fmt, &[i; 4], &id, &Input { alpha: [1; 4], omega: [i; 4], f: [3; 4], code: [4; 4], noise: [5; 4] })
                    .unwrap();
            parse(&fmt, &[3; 4], &u, &p).unwrap()
        };
        let proofs: Vec<_> = (0..g as u64).map(proof).collect();
        let var = assignment(&proofs, &advice(&fmt, &proofs).unwrap());
        for lanes in [Lanes(true, true), Lanes(true, false), Lanes(false, false)] {
            let t = Text::new(&fmt, g, lanes);
            let n =
                |f: &dyn Fn(Code, usize) -> bool| t.ops.iter().filter(|o| matches!(o, Op::App(c, a) if f(*c, a.len()))).count();
            println!(
                "{} bytes, {g} slots, lanes {:?}: registers {}, calls {}, adders {}, variables {}, one product in F {}, more in F {}, sums in K {} ({} with one product), failures {}",
                shape.bytes(),
                (lanes.0, lanes.1),
                t.ops.len(),
                n(&|c, _| matches!(c, Code::Call(_) | Code::Node)),
                n(&|c, _| c == Code::Alu),
                n(&|c, _| matches!(c, Code::Var(_))),
                n(&|c, a| c == Code::Fdot && a < 12),
                n(&|c, a| c == Code::Fdot && a >= 12),
                n(&|c, _| c == Code::Dot),
                n(&|c, a| c == Code::Dot && a < 4),
                t.failures(&var).len()
            );
        }
    }
}
