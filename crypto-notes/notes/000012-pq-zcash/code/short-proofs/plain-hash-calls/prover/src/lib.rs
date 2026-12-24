//! The frames of the recursive design, on keyed or on plain calls, around a relation of 64 hash calls.
use prover::hash::IVW;
use prover::{cx::*, node::*, shape::*, verify::*};

pub fn code(c: &mut Cx, kids: &[Dv], data: &[u64]) -> Dv {
    let key = c.cd(&IVW);
    let m: Vec<In> = kids.iter().flatten().map(In::Wire).chain(data.iter().map(|x| In::New(*x))).collect();
    let mut x = prefixed(c, &key, &m).1;
    for _ in 1..64 {
        x = prefixed(c, &key, &x.iter().map(In::Wire).collect::<Vec<_>>()).1;
    }
    x
}
pub fn frames(v: Variant, plain: bool) -> Frames {
    let mut specs = sixteen_at(v);
    if plain {
        specs.iter_mut().for_each(|s| s.shape = s.shape.on_plain_calls());
    }
    Frames { specs, consts: Constants::new(&TEST_TAG_CV) }
}
pub fn system(v: Variant, plain: bool) -> System {
    let f = frames(v, plain);
    let lay = |s: &Spec| {
        let (mut c, ports) = f.setup(s.id);
        if !s.passes {
            Gadget { code: &code, data: &[0] }.fill(&mut c, &ports);
        }
        c.finish(s.id).1.unwrap()
    };
    let circuits = f.specs.iter().map(lay).collect();
    System::new(f, circuits)
}
/// Fixed strings in place of a host's secret and a digest of the prover's code.
pub fn strings() -> Strings {
    Strings::new(&[1; 4], None, [2; 4])
}
