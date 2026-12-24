//! What the crate exports is what the drivers call, in the sizes that Check/Sizes.lean and Check/Flat.lean lays out (part of the statements). lower.py appends it below curve.rs.
use super::*;

macro_rules! same {
    ($($a:ty = $b:ty),*) => { $(const _: fn($a) -> $b = |x| x;)* };
}
same!(crate::P384<'static> = Curve<'static, 48>, crate::P521<'static> = Curve<'static, 66>, crate::Curve<'static, 48> = Curve<'static, 48>, crate::Work = Work,
    crate::Key<48, ()> = Key<48, ()>, crate::Peer<48, [u64; 1]> = Peer<48, [u64; 1]>, crate::Point<48> = Point<48>, crate::Signature<48> = Signature<48>,
    crate::Secret<48> = Secret<48>, crate::Seed = Secret<32>, crate::Cpu = Cpu, crate::Error = Error);

const _: () = {
    assert!(align_of::<Work>() == 64 && align_of::<Memory>() == 64 && size_of::<Work>() == 8 * 8936);
    assert!(core::mem::offset_of!(Work, once) == 0 && core::mem::offset_of!(Work, p) + core::mem::offset_of!(Program, m) == 8 * 704);
    assert!(size_of::<Curve<48>>() == 8 * 324 && size_of::<Curve<66>>() == 8 * 324 && size_of::<Memory>() == 8 * 7704);
    assert!(crate::CURVE_WORDS == 40887 && crate::KEY_WORDS == 28199 && crate::PEER_WORDS == 10379);
};
