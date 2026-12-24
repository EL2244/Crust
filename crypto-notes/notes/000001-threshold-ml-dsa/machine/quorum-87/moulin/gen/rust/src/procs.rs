//! For test drivers: arguments in hex (scalars, then arrays of little-endian words); gives the result and the written arrays.
extern crate std;
use super::{Io, Work};
use std::vec::Vec;
type Out = (u64, Vec<Vec<u8>>);
fn scalars(s: &[&str]) -> Vec<u64> { s.iter().map(|s| u64::from_str_radix(s, 16).unwrap()).collect() }
fn bytes(s: &str) -> Vec<u8> { (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect() }
macro_rules! words { ($($t:ty, $from:ident, $to:ident;)*) => { $(
    fn $from(s: &str) -> Vec<$t> { bytes(s).chunks_exact(<$t>::BITS as usize / 8).map(|c| <$t>::from_le_bytes(c.try_into().unwrap())).collect() }
    fn $to(a: &[$t]) -> Vec<u8> { a.iter().flat_map(|x| x.to_le_bytes()).collect() } )* } }
words! { u8, from8, to8; u16, from16, to16; u32, from32, to32; u64, from64, to64; }
pub fn call(entry: bool, name: &str, io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Option<Out> {
    ALL.iter().find(|p| p.0 == entry && p.1 == name && p.2 == args.len()).map(|p| p.3(io, work, args))
}
fn call_sponge_xor(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    super::sponge_xor(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_keccak_f(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    super::keccak_f((&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_sponge_absorb(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from8(args[3]);
    let r = u64::from(super::sponge_absorb(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..]));
    (r, std::vec![to64(&a0)])
}
fn call_store_lane(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    super::store_lane(v[0] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_sponge_read(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::sponge_read(&mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_sponge_squeeze(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from8(args[4]);
    super::sponge_squeeze(v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), &mut a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0), to8(&a1)])
}
fn call_kem_sha(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    super::kem_sha(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_unpack(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from32(args[1]);
    let mut a1 = from8(args[2]);
    super::unpack(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_kem_csub(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::kem_csub(v[0] as u32));
    (r, std::vec![])
}
fn call_kem_noise(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from32(args[1]);
    let mut a1 = from8(args[2]);
    super::kem_noise(v[0] as u8, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_kem_red(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::kem_red(v[0] as u32));
    (r, std::vec![])
}
fn call_kem_ntt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    super::kem_ntt((&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_kem_secret(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from8(args[1]);
    super::kem_secret((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_kem_sample(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from32(args[2]);
    let mut a1 = from8(args[3]);
    super::kem_sample(v[0] as u8, v[1] as u8, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_kem_dot(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    let mut a2 = from32(args[2]);
    super::kem_dot((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_kem_add(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    super::kem_add((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_pack(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from32(args[2]);
    super::pack(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_bcopy(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    super::bcopy(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_kem_gen(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::kem_gen(io, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_used(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_used(&a0[..]));
    (r, std::vec![])
}
fn call_j_comok(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let r = u64::from(super::j_comok(v[0] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_partySlot(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let r = u64::from(super::j_partySlot(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_params(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..9]);
    let mut a0 = from8(args[9]);
    super::j_params(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, v[7] as u64, v[8] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_task(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from8(args[6]);
    let mut a3 = from8(args[7]);
    let mut a4 = from8(args[8]);
    let mut a5 = from8(args[9]);
    let r = u64::from(super::j_task(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), &a4[..], (&a5[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_shake256_2(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::shake256_2(&a0[..], &a1[..], &mut a2[..]);
    let r = 0u64;
    (r, std::vec![to8(&a2)])
}
fn call_j_bound(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let r = u64::from(super::j_bound(v[0] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_keyed(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_keyed((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_bzero(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    super::bzero(&mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_cdiv(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_cdiv(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_j_max(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_max(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_load32(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::load32((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_load64(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::load64((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_pdims(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_pdims((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_psize(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_psize((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_offK(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_offK((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_kgeo(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    super::j_kgeo(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_sizeK(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_sizeK((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_size(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_size((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_put64(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    super::j_put64(v[0] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_room(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let r = u64::from(super::j_room(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_ekat(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_ekat(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_vin(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from32(args[2]);
    let r = u64::from(super::vin(v[0] as u32, v[1] as u32, &a0[..]));
    (r, std::vec![])
}
fn call_kem_ok(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::kem_ok((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_same(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let r = u64::from(super::same(&a0[..], &a1[..]));
    (r, std::vec![])
}
fn call_j_eks(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from64(args[4]);
    let r = u64::from(super::j_eks(v[0] as u64, v[1] as u64, &a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_bytes(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_bytes(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_j_ld3(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_ld3((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_unpack(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    super::j_unpack(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_st8(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    super::j_st8(v[0] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_st(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::j_st(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_unpackw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    super::j_unpackw(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_store32(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    super::store32(v[0] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_load(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::j_load(&mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_sponge_start(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    super::sponge_start((&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_cshake256_5(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::cshake256_5(&a0[..], &a1[..], &a2[..], &a3[..], &a4[..], &mut a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a5)])
}
fn call_cshake256_4(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    super::cshake256_4(&a0[..], &a1[..], &a2[..], &a3[..], &mut a4[..]);
    let r = 0u64;
    (r, std::vec![to8(&a4)])
}
fn call_j_drawn(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from8(args[5]);
    super::j_drawn(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_kem_intt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    super::kem_intt((&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_kem_compress(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from32(args[2]);
    super::kem_compress(v[0] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to32(&a1)])
}
fn call_kem_decode(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from8(args[1]);
    super::kem_decode((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_kem_decompress(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from32(args[1]);
    let mut a1 = from8(args[2]);
    super::kem_decompress(v[0] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..]);
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_kem_encrypt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    super::kem_encrypt((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_kem_enc(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    super::kem_enc((&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_caps(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from8(args[6]);
    let mut a4 = from64(args[7]);
    let r = u64::from(super::j_caps(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), &a3[..], (&a4[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_open(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from8(args[5]);
    let mut a4 = from8(args[6]);
    let mut a5 = from8(args[7]);
    let mut a6 = from8(args[8]);
    let mut a7 = from8(args[9]);
    let r = u64::from(super::j_open(io, v[0] as u64, v[1] as u64, &mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), &a4[..], &a5[..], &a6[..], &a7[..]));
    (r, std::vec![to8(&a0), to8(&a1), to8(&a2)])
}
fn call_j_quorum(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let r = u64::from(super::j_quorum(v[0] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_set(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let r = u64::from(super::j_set(v[0] as u64, v[1] as u64, v[2] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_okq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let r = u64::from(super::j_okq(v[0] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_pkof(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::j_pkof((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_cshake256_2(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::cshake256_2(&a0[..], &a1[..], &mut a2[..]);
    let r = 0u64;
    (r, std::vec![to8(&a2)])
}
fn call_cshake256_3(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    super::cshake256_3(&a0[..], &a1[..], &a2[..], &mut a3[..]);
    let r = 0u64;
    (r, std::vec![to8(&a3)])
}
fn call_j_ids(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from8(args[4]);
    let r = u64::from(super::j_ids(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), &a2[..], &a3[..]));
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_kem_sub(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    super::kem_sub((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_kem_decrypt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::kem_decrypt((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_kem_dec(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    super::kem_dec((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_cshake256_6(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from8(args[6]);
    super::cshake256_6(&a0[..], &a1[..], &a2[..], &a3[..], &a4[..], &a5[..], &mut a6[..]);
    let r = 0u64;
    (r, std::vec![to8(&a6)])
}
fn call_j_pairkey(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from8(args[5]);
    let mut a4 = from8(args[6]);
    let mut a5 = from8(args[7]);
    super::j_pairkey(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pairs(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from64(args[6]);
    super::j_pairs((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), &a4[..], &a5[..], (&a6[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_dealers(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_dealers((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_npartners(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_npartners((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_nseeds(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_nseeds((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_runkeys(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    super::j_runkeys((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_rekey(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from64(args[6]);
    super::j_rekey((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), &a4[..], &a5[..], (&a6[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_zero(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    super::j_zero(&mut a0[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_digits(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from8(args[3]);
    super::j_digits(v[0] as u64, v[1] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_draw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    super::j_draw(v[0] as u8, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_strm(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from64(args[5]);
    let mut a1 = from8(args[6]);
    super::j_strm(v[0] as u8, v[1] as u8, v[2] as u8, v[3] as u64, v[4] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pfill(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..6]);
    let mut a0 = from8(args[6]);
    let mut a1 = from8(args[7]);
    let mut a2 = from8(args[8]);
    super::j_pfill(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u8, v[4] as u8, v[5] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_rank(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_rank(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_j_pcor(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let r = u64::from(super::j_pcor(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64));
    (r, std::vec![])
}
fn call_j_step(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::j_step(v[0] as u64));
    (r, std::vec![])
}
fn call_j_csub(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_csub(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_j_redc(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_redc(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_j_montp(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_montp(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_j_up(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_up(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_j_sub(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_sub(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_csub(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::csub(v[0] as u32));
    (r, std::vec![])
}
fn call_redq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::redq(v[0] as u64));
    (r, std::vec![])
}
fn call_mulq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::mulq(v[0] as u32, v[1] as u32));
    (r, std::vec![])
}
fn call_j_mont(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_mont(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_j_pow(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_pow(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_j_inv(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_inv(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_j_binv(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_binv(v[0] as u64, &mut a0[..], &mut a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_dens(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    super::j_dens(v[0] as u64, &mut a0[..], &mut a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_mul(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_mul(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_j_nums(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from64(args[4]);
    super::j_nums(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_prows(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from64(args[5]);
    let mut a1 = from64(args[6]);
    let mut a2 = from64(args[7]);
    let mut a3 = from8(args[8]);
    let r = u64::from(super::j_prows(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap()));
    (r, std::vec![to64(&a0), to64(&a1), to64(&a2)])
}
fn call_j_ld(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_ld(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_redq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::j_redq(v[0] as u64));
    (r, std::vec![])
}
fn call_j_red(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let r = u64::from(super::j_red(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64));
    (r, std::vec![])
}
fn call_j_dot1(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from64(args[4]);
    let r = u64::from(super::j_dot1(v[0] as u64, v[1] as u64, v[2] as u64, &a0[..], &a1[..]));
    (r, std::vec![])
}
fn call_j_ppoly(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..9]);
    let mut a0 = from8(args[9]);
    let mut a1 = from8(args[10]);
    super::j_ppoly(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, v[7] as u64, v[8] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pcorr(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..6]);
    let mut a0 = from8(args[6]);
    let r = u64::from(super::j_pcorr(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, &mut a0[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_powers(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    super::j_powers(v[0] as u64, v[1] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pst(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    super::j_pst(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pext(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..11]);
    let mut a0 = from8(args[11]);
    let mut a1 = from8(args[12]);
    super::j_pext(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, v[7] as u64, v[8] as u64, v[9] as u64, v[10] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pdeal(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..14]);
    let mut a0 = from8(args[14]);
    let mut a1 = from8(args[15]);
    let mut a2 = from8(args[16]);
    let mut a3 = from64(args[17]);
    let r = u64::from(super::j_pdeal(v[0] as u8, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, v[7] as u64, v[8] as u64, v[9] as u64, v[10] as u64, v[11] as u64, v[12] as u64, v[13] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_add(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_add(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_j_had(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    super::j_had(v[0] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_vscale(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    super::j_vscale(v[0] as u64, v[1] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pmix(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    super::j_pmix(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pmask(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..8]);
    let mut a0 = from8(args[8]);
    let mut a1 = from8(args[9]);
    super::j_pmask(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, v[7] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_st3(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    super::j_st3(v[0] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pack(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    super::j_pack(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_packw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    super::j_packw(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pfirst(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    super::j_pfirst(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_seeded(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let r = u64::from(super::j_seeded(v[0] as u64, v[1] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_sends(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let r = u64::from(super::j_sends(v[0] as u64, v[1] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_dealOff(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    let mut a4 = from64(args[5]);
    let r = u64::from(super::j_dealOff(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap()));
    (r, std::vec![to64(&a0)])
}
fn call_j_seedpts(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    super::j_seedpts(&mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_seedrows(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from64(args[6]);
    super::j_seedrows(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_dot(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from64(args[4]);
    let r = u64::from(super::j_dot(v[0] as u64, v[1] as u64, v[2] as u64, &a0[..], &a1[..]));
    (r, std::vec![])
}
fn call_j_comb(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    super::j_comb(v[0] as u64, &mut a0[..], &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_vadd(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_vadd(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_dealOut(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from64(args[5]);
    let mut a2 = from8(args[6]);
    let mut a3 = from8(args[7]);
    let mut a4 = from64(args[8]);
    super::j_dealOut(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_firstK(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    super::j_firstK(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_efirst(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    super::j_efirst(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_binds(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let r = u64::from(super::j_binds(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_dealt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let r = u64::from(super::j_dealt(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_begun(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    super::j_begun(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_pnsum(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..6]);
    let r = u64::from(super::j_pnsum(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64));
    (r, std::vec![])
}
fn call_j_pcnt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let r = u64::from(super::j_pcnt(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_ptos(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let r = u64::from(super::j_ptos(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_pnret(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let r = u64::from(super::j_pnret(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64));
    (r, std::vec![])
}
fn call_j_pplan(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_pplan((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_planK(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_planK((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_plan(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_plan((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_k(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_k((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_row(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..9]);
    let mut a0 = from64(args[9]);
    super::j_row(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, v[7] as u64, v[8] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_lst(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    super::j_lst(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_listed(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let r = u64::from(super::j_listed(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_runform(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    super::j_runform((&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_form(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..7]);
    let mut a0 = from64(args[7]);
    let mut a1 = from8(args[8]);
    super::j_form(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_postform(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let r = u64::from(super::j_postform((&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap()));
    (r, std::vec![to64(&a0), to8(&a1)])
}
fn call_j_await(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from8(args[4]);
    super::j_await(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to8(&a1), to64(&a2)])
}
fn call_j_lenp(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::j_lenp(v[0] as u64));
    (r, std::vec![])
}
fn call_j_places(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let r = u64::from(super::j_places(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap()));
    (r, std::vec![to64(&a0)])
}
fn call_j_offsets(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    super::j_offsets((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_okp(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let r = u64::from(super::j_okp(v[0] as u64, v[1] as u64, v[2] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_okv(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from8(args[5]);
    let r = u64::from(super::j_okv(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_oke(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let r = u64::from(super::j_oke(v[0] as u64, &a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_okw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let r = u64::from(super::j_okw(v[0] as u64, v[1] as u64, v[2] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_tail(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let r = u64::from(super::j_tail((&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_okt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let r = u64::from(super::j_okt(v[0] as u64, &a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_read(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let r = u64::from(super::j_read((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..]));
    (r, std::vec![to64(&a0)])
}
fn call_j_hold(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_hold((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_receive(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from64(args[3]);
    let r = u64::from(super::j_receive((&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_cshake256_7(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from8(args[6]);
    let mut a7 = from8(args[7]);
    super::cshake256_7(&a0[..], &a1[..], &a2[..], &a3[..], &a4[..], &a5[..], &a6[..], &mut a7[..]);
    let r = 0u64;
    (r, std::vec![to8(&a7)])
}
fn call_j_tag(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from8(args[6]);
    let mut a3 = from8(args[7]);
    let mut a4 = from8(args[8]);
    super::j_tag(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), &a3[..], &a4[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_checks(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from8(args[5]);
    let mut a4 = from64(args[6]);
    let mut a5 = from64(args[7]);
    let r = u64::from(super::j_checks(v[0] as u64, v[1] as u64, (&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..], &a3[..], (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_rootsq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    super::j_rootsq(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_view(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from8(args[6]);
    let mut a4 = from8(args[7]);
    super::j_view(v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..], &a3[..], &a4[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_nextth(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    super::j_nextth((&mut a0[..]).try_into().unwrap(), &mut a1[..], (&a2[..]).try_into().unwrap(), &a3[..], (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_peers(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    super::j_peers(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_stop(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_stop((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_passes(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let r = u64::from(super::j_passes(v[0] as u64, (&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_poff(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    super::j_poff((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pld(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let r = u64::from(super::j_pld(v[0] as u64, v[1] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_pget(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let r = u64::from(super::j_pget(v[0] as u64, v[1] as u64, v[2] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_psums(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..12]);
    let mut a0 = from8(args[12]);
    let mut a1 = from8(args[13]);
    super::j_psums(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, v[7] as u64, v[8] as u64, v[9] as u64, v[10] as u64, v[11] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pun(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let r = u64::from(super::j_pun(v[0] as u64, v[1] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_pw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let r = u64::from(super::j_pw(v[0] as u64, v[1] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_pput(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    super::j_pput(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_phat(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::j_phat(&mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_points(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    super::j_points(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_lag(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    super::j_lag(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_wt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let r = u64::from(super::j_wt(v[0] as u64, v[1] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_vsub(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_vsub(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pad(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from64(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from8(args[6]);
    super::j_pad(v[0] as u8, v[1] as u64, v[2] as u64, v[3] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_mag(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_mag(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_j_gauss(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    super::j_gauss(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_chain(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from64(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from8(args[6]);
    super::j_chain(v[0] as u8, v[1] as u64, v[2] as u64, v[3] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_dither(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from8(args[5]);
    super::j_dither(v[0] as u8, v[1] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_redp(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::j_redp(v[0] as u64));
    (r, std::vec![])
}
fn call_j_sgn(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_sgn(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_j_cen(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::j_cen(v[0] as u64));
    (r, std::vec![])
}
fn call_j_round1(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_round1(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_j_round(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_round(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_ld4(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_ld4(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_rounding(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from8(args[5]);
    let mut a1 = from8(args[6]);
    let mut a2 = from8(args[7]);
    let mut a3 = from8(args[8]);
    super::j_rounding(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_psq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    super::j_psq(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pdone(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    super::j_pdone(v[0] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pstep0(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from8(args[5]);
    let mut a5 = from64(args[6]);
    let mut a6 = from64(args[7]);
    super::j_pstep0(v[0] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), &a4[..], (&a5[..]).try_into().unwrap(), (&a6[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_audraw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from8(args[5]);
    let mut a4 = from8(args[6]);
    let r = u64::from(super::j_audraw(v[0] as u64, v[1] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to8(&a2)])
}
fn call_j_pret(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..8]);
    let mut a0 = from8(args[8]);
    let mut a1 = from8(args[9]);
    super::j_pret(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, v[7] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_plb(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let r = u64::from(super::j_plb(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_pback(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    super::j_pback(v[0] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_psrc(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let r = u64::from(super::j_psrc(v[0] as u64, v[1] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_psg(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from64(args[4]);
    super::j_psg(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pnine(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from64(args[5]);
    super::j_pnine(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_plog4(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::j_plog4(&mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_opened(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    super::j_opened(v[0] as u64, v[1] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_rowsum(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let r = u64::from(super::j_rowsum(&a0[..], &a1[..]));
    (r, std::vec![])
}
fn call_j_audit(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from8(args[6]);
    super::j_audit(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pmb(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let r = u64::from(super::j_pmb(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_pxb(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let r = u64::from(super::j_pxb(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_pnp(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let r = u64::from(super::j_pnp(v[0] as u64, v[1] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_pmx(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let r = u64::from(super::j_pmx(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_pn6(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let r = u64::from(super::j_pn6(v[0] as u64, (&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_pmaskno(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from8(args[4]);
    let r = u64::from(super::j_pmaskno(v[0] as u64, v[1] as u64, v[2] as u64, (&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_popen(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from8(args[4]);
    super::j_popen(v[0] as u64, v[1] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pstep1(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from8(args[5]);
    let mut a5 = from8(args[6]);
    let mut a6 = from64(args[7]);
    let mut a7 = from64(args[8]);
    let r = u64::from(super::j_pstep1(v[0] as u64, &mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), &a5[..], (&a6[..]).try_into().unwrap(), (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_pres(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let r = u64::from(super::j_pres(v[0] as u64, &a0[..], (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_plog5(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::j_plog5(&mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_hadg(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    super::j_hadg(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_norm(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    super::j_norm(&mut a0[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_core(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from64(args[4]);
    super::j_core(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_mixu(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    super::j_mixu(v[0] as u64, v[1] as u64, &mut a0[..], &mut a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_pmixu(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from64(args[3]);
    super::j_pmixu(v[0] as u64, v[1] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_plog6(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::j_plog6(&mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pnc(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    super::j_pnc(&mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_roots(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    super::j_roots(v[0] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_slottab(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    super::j_slottab((&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_copy(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    super::j_copy(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_tw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::j_tw(v[0] as u64, v[1] as u64, v[2] as u64));
    (r, std::vec![])
}
fn call_j_lay2(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from64(args[4]);
    let mut a2 = from64(args[5]);
    super::j_lay2(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_lay3(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from64(args[4]);
    let mut a2 = from64(args[5]);
    super::j_lay3(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_dft(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from64(args[4]);
    super::j_dft(v[0] as u64, v[1] as u64, &mut a0[..], &mut a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_slots(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    super::j_slots(v[0] as u64, &mut a0[..], &mut a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_slot1(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    super::j_slot1((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_ppolyx(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    super::j_ppolyx(v[0] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_plogu(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::j_plogu(&mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_padw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    super::j_padw(v[0] as u8, v[1] as u64, v[2] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_psumu(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from8(args[4]);
    super::j_psumu(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pwpub(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    super::j_pwpub(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pup(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from8(args[3]);
    super::j_pup(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), &a2[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_ppar(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    super::j_ppar((&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pseg(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    super::j_pseg(v[0] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pregs(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    super::j_pregs(v[0] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pcell(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let r = u64::from(super::j_pcell(v[0] as u64, &a0[..], (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_poh(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from8(args[3]);
    super::j_poh(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pscat(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    super::j_pscat(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pcmp(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from64(args[4]);
    let mut a3 = from64(args[5]);
    super::j_pcmp(v[0] as u64, v[1] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), &a2[..], &a3[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pwide7(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from8(args[4]);
    super::j_pwide7(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pwide8(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from8(args[4]);
    super::j_pwide8(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pform(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let r = u64::from(super::j_pform(v[0] as u64, v[1] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_psingle(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from64(args[5]);
    let mut a2 = from64(args[6]);
    super::j_psingle(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_neg(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_neg(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_j_pcoins(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    super::j_pcoins(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pwsum(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let r = u64::from(super::j_pwsum(v[0] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_pside(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from64(args[5]);
    let mut a2 = from64(args[6]);
    let mut a3 = from64(args[7]);
    let mut a4 = from8(args[8]);
    let mut a5 = from64(args[9]);
    super::j_pside(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_plast(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::j_plast(&mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pstepn(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from64(args[4]);
    let mut a3 = from8(args[5]);
    let mut a4 = from8(args[6]);
    let mut a5 = from8(args[7]);
    let mut a6 = from64(args[8]);
    let mut a7 = from64(args[9]);
    super::j_pstepn(v[0] as u64, v[1] as u64, &mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), &a5[..], (&a6[..]).try_into().unwrap(), (&a7[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_pbits(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from8(args[3]);
    let r = u64::from(super::j_pbits(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), &a2[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_ptd(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from8(args[3]);
    super::j_ptd(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), &a2[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_list(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from64(args[3]);
    let mut a4 = from64(args[4]);
    super::j_list(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), &a3[..], &a4[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_ckP0(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from64(args[3]);
    super::j_ckP0(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_rows(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..10]);
    let mut a0 = from64(args[10]);
    let mut a1 = from64(args[11]);
    let mut a2 = from8(args[12]);
    let mut a3 = from64(args[13]);
    let mut a4 = from8(args[14]);
    super::j_rows(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, v[7] as u64, v[8] as u64, v[9] as u64, &mut a0[..], &a1[..], &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_fit(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from64(args[4]);
    let r = u64::from(super::j_fit(v[0] as u64, v[1] as u64, v[2] as u64, &a0[..], &a1[..]));
    (r, std::vec![])
}
fn call_j_fits(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..11]);
    let mut a0 = from64(args[11]);
    let mut a1 = from64(args[12]);
    let mut a2 = from8(args[13]);
    let mut a3 = from64(args[14]);
    let mut a4 = from8(args[15]);
    let r = u64::from(super::j_fits(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, v[7] as u64, v[8] as u64, v[9] as u64, v[10] as u64, &mut a0[..], &a1[..], &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap()));
    (r, std::vec![to64(&a0)])
}
fn call_j_coin(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from64(args[4]);
    let mut a3 = from8(args[5]);
    let r = u64::from(super::j_coin(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap()));
    (r, std::vec![to64(&a0)])
}
fn call_j_same(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let r = u64::from(super::j_same(&a0[..], &a1[..]));
    (r, std::vec![])
}
fn call_j_st4(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::j_st4(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_off(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let r = u64::from(super::j_off(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_split(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from32(args[1]);
    let mut a1 = from32(args[2]);
    let mut a2 = from64(args[3]);
    super::j_split(v[0] as u32, &mut a0[..], &mut a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to32(&a0), to32(&a1)])
}
fn call_j_dotl(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from32(args[1]);
    let mut a1 = from32(args[2]);
    let mut a2 = from32(args[3]);
    let mut a3 = from32(args[4]);
    let r = u64::from(super::j_dotl(v[0] as u64, &a0[..], &a1[..], &a2[..], &a3[..]));
    (r, std::vec![])
}
fn call_j_emont(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    super::j_emont(v[0] as u64, &mut a0[..], &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_vup(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    super::j_vup(v[0] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_emul(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    super::j_emul(v[0] as u64, &mut a0[..], &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_eby(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_eby(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_epow(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    super::j_epow(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_p7(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from64(args[3]);
    let r = u64::from(super::j_p7((&a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_cseg(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    super::j_cseg(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_cgeo(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_cgeo(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_combw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from64(args[4]);
    let mut a2 = from8(args[5]);
    super::j_combw(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_montw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_montw(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_j_mixed(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from64(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from64(args[6]);
    super::j_mixed(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_slide(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_slide(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_slotpt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    super::j_slotpt(&mut a0[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_einv(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    super::j_einv((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_ups(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    super::j_ups(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_rowp(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    let mut a6 = from64(args[6]);
    super::j_rowp((&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), (&a6[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_oddtab(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    super::j_oddtab((&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_erows(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    super::j_erows((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_turn(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    super::j_turn(v[0] as u64, &mut a0[..], &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_oddl(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    super::j_oddl(v[0] as u64, &mut a0[..], &mut a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_odd(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    super::j_odd(v[0] as u64, &mut a0[..], &mut a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_ctail(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    super::j_ctail(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_cfind(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_cfind(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_col(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    let mut a4 = from64(args[5]);
    super::j_col(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_two(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    super::j_two((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_pair(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    super::j_pair(v[0] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_lane(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from64(args[4]);
    let mut a4 = from64(args[5]);
    super::j_lane(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_grow(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_grow(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_row8(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from64(args[3]);
    super::j_row8((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_crows(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from64(args[3]);
    super::j_crows((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_eight(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    let mut a4 = from64(args[5]);
    let mut a5 = from64(args[6]);
    let mut a6 = from64(args[7]);
    let mut a7 = from8(args[8]);
    let mut a8 = from64(args[9]);
    let mut a9 = from64(args[10]);
    let mut a10 = from64(args[11]);
    let mut a11 = from64(args[12]);
    let mut a12 = from64(args[13]);
    super::j_eight(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&mut a2[..]).try_into().unwrap(), (&mut a3[..]).try_into().unwrap(), (&mut a4[..]).try_into().unwrap(), (&mut a5[..]).try_into().unwrap(), (&mut a6[..]).try_into().unwrap(), &a7[..], (&a8[..]).try_into().unwrap(), (&a9[..]).try_into().unwrap(), (&a10[..]).try_into().unwrap(), (&a11[..]).try_into().unwrap(), (&a12[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1), to64(&a2), to64(&a3), to64(&a4), to64(&a5), to64(&a6)])
}
fn call_j_fold1(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from64(args[3]);
    let mut a4 = from64(args[4]);
    super::j_fold1((&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_axpy(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    super::j_axpy(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_lsig(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    super::j_lsig((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_terma(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    super::j_terma(v[0] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_rowq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    super::j_rowq((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_termb(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from64(args[5]);
    super::j_termb(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_sum(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from64(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from8(args[6]);
    super::j_sum(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_p2(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    let mut a6 = from64(args[6]);
    super::j_p2(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), (&a6[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_masked(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    super::j_masked(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_elt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from8(args[3]);
    super::j_elt(v[0] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_pts(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    super::j_pts((&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_numse(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from64(args[3]);
    super::j_numse(&mut a0[..], &a1[..], &a2[..], (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_lagr(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    super::j_lagr(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_down(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::j_down(v[0] as u64));
    (r, std::vec![])
}
fn call_j_cdot(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from64(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    super::j_cdot((&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_tdot(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from64(args[4]);
    super::j_tdot(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_eval1(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from64(args[4]);
    let mut a3 = from64(args[5]);
    let mut a4 = from64(args[6]);
    super::j_eval1(v[0] as u64, v[1] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_cmove(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    super::j_cmove(v[0] as u64, v[1] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_target(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from64(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    super::j_target((&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_ctie(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from64(args[4]);
    super::j_ctie(v[0] as u64, v[1] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_edot(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    super::j_edot(v[0] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_claim1(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from64(args[4]);
    let mut a3 = from64(args[5]);
    let mut a4 = from64(args[6]);
    super::j_claim1(v[0] as u64, v[1] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_p3(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from64(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    super::j_p3(&mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_deni(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    super::j_deni(&mut a0[..], &mut a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_grow2(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from32(args[3]);
    let mut a2 = from32(args[4]);
    super::j_grow2(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_far(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from32(args[3]);
    let mut a2 = from32(args[4]);
    let mut a3 = from64(args[5]);
    let mut a4 = from64(args[6]);
    super::j_far(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_fold2(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from64(args[4]);
    let mut a1 = from8(args[5]);
    super::j_fold2(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_p4(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    super::j_p4(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_second(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from8(args[5]);
    super::j_second(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_count(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    super::j_count((&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_lagi(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    super::j_lagi(&mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_blind(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from64(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from64(args[6]);
    super::j_blind(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..], &a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_rest(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from64(args[4]);
    super::j_rest(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_claim2(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from64(args[5]);
    let mut a3 = from64(args[6]);
    super::j_claim2(v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), &mut a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to8(&a1)])
}
fn call_j_p6(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from64(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    let mut a6 = from64(args[6]);
    super::j_p6(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), (&a6[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_ckP(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from64(args[6]);
    let mut a7 = from64(args[7]);
    let r = u64::from(super::j_ckP(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), &a5[..], (&a6[..]).try_into().unwrap(), (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_pmove(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    super::j_pmove(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pout(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    super::j_pout(&mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pnext(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from8(args[6]);
    let mut a7 = from64(args[7]);
    let r = u64::from(super::j_pnext(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), &a6[..], (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_dealRows(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from64(args[5]);
    let mut a1 = from64(args[6]);
    let mut a2 = from8(args[7]);
    let mut a3 = from64(args[8]);
    let mut a4 = from8(args[9]);
    let mut a5 = from8(args[10]);
    let mut a6 = from64(args[11]);
    super::j_dealRows(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), (&a6[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_vmont(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_vmont(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_dealIn(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from8(args[5]);
    let mut a1 = from8(args[6]);
    let mut a2 = from64(args[7]);
    let mut a3 = from8(args[8]);
    let mut a4 = from8(args[9]);
    let mut a5 = from64(args[10]);
    super::j_dealIn(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_shares(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from64(args[5]);
    super::j_shares(&mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_parts(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    super::j_parts(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_hand(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from64(args[4]);
    let mut a3 = from8(args[5]);
    let mut a4 = from8(args[6]);
    super::j_hand(v[0] as u64, v[1] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), &mut a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1), to64(&a2)])
}
fn call_j_resh4(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from64(args[4]);
    super::j_resh4(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_kmove(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    super::j_kmove(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_entry(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    super::j_entry(v[0] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_resh6(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from8(args[5]);
    let mut a5 = from8(args[6]);
    let mut a6 = from64(args[7]);
    let mut a7 = from64(args[8]);
    let r = u64::from(super::j_resh6(v[0] as u64, &mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), &a5[..], (&a6[..]).try_into().unwrap(), (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_agree(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from64(args[4]);
    let mut a2 = from64(args[5]);
    let mut a3 = from64(args[6]);
    let mut a4 = from8(args[7]);
    let mut a5 = from8(args[8]);
    let mut a6 = from8(args[9]);
    let mut a7 = from64(args[10]);
    let r = u64::from(super::j_agree(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &mut a1[..], &mut a2[..], &a3[..], &a4[..], (&a5[..]).try_into().unwrap(), &a6[..], (&a7[..]).try_into().unwrap()));
    (r, std::vec![to64(&a0), to64(&a1), to64(&a2)])
}
fn call_j_resh7(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from64(args[3]);
    let r = u64::from(super::j_resh7(&a0[..], (&a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_nextR(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from8(args[6]);
    let mut a7 = from64(args[7]);
    let r = u64::from(super::j_nextR(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), &a6[..], (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_squares(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    super::j_squares(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_step3(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from64(args[5]);
    let mut a5 = from64(args[6]);
    let r = u64::from(super::j_step3(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), &a3[..], (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_signs(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from64(args[4]);
    super::j_signs(v[0] as u64, &mut a0[..], &mut a1[..], &a2[..], (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to8(&a1)])
}
fn call_j_bits(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from64(args[4]);
    super::j_bits(v[0] as u64, &mut a0[..], &mut a1[..], &a2[..], (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to8(&a1)])
}
fn call_j_keyTrip(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    super::j_keyTrip(&mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_keyPairs(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    super::j_keyPairs(v[0] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_key4(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    super::j_key4(&mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_submask(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    super::j_submask(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_kseg(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..7]);
    let mut a0 = from8(args[7]);
    super::j_kseg(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_showw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    super::j_showw(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_reveal(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from64(args[5]);
    let r = u64::from(super::j_reveal(v[0] as u64, v[1] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_keyPick(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    let r = u64::from(super::j_keyPick(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..]));
    (r, std::vec![to64(&a0)])
}
fn call_j_plus(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from64(args[3]);
    super::j_plus(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_unslots(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    super::j_unslots((&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_keyGam(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    super::j_keyGam(v[0] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_keyOut(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    super::j_keyOut(&mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_keyHold(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    let mut a4 = from64(args[5]);
    let r = u64::from(super::j_keyHold(v[0] as u64, &mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_absorb(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    super::j_absorb(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_took(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    super::j_took(v[0] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_keyS(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from64(args[3]);
    super::j_keyS((&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_keyCross(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from64(args[4]);
    let mut a2 = from64(args[5]);
    super::j_keyCross(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_key5(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    super::j_key5(&mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_seginit(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from64(args[4]);
    super::j_seginit(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), &a2[..], &a3[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_keySeg(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from64(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from64(args[6]);
    super::j_keySeg(v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_stepV(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    super::j_stepV((&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_lessV(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from64(args[4]);
    super::j_lessV(v[0] as u64, v[1] as u64, &mut a0[..], &mut a1[..], &a2[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_stepP(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from64(args[3]);
    super::j_stepP(&mut a0[..], &mut a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_lessP(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from64(args[4]);
    let mut a3 = from64(args[5]);
    super::j_lessP(v[0] as u64, v[1] as u64, &mut a0[..], &mut a1[..], &a2[..], &a3[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_keyLess(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from64(args[5]);
    let mut a2 = from64(args[6]);
    let mut a3 = from64(args[7]);
    super::j_keyLess(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1), to64(&a2)])
}
fn call_j_key6(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::j_key6(&mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_keyVals(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    super::j_keyVals((&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_num(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let r = u64::from(super::j_num(&a0[..]));
    (r, std::vec![])
}
fn call_j_key11(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    super::j_key11(&mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_keyCap(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::j_keyCap(v[0] as u64));
    (r, std::vec![])
}
fn call_j_key12(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from64(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from64(args[5]);
    super::j_key12(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), &a4[..], (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1), to64(&a2)])
}
fn call_j_key16(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from64(args[3]);
    super::j_key16(&mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_keyForm(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from64(args[5]);
    super::j_keyForm(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), &a3[..], (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_keyStep(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from8(args[5]);
    let mut a5 = from8(args[6]);
    let mut a6 = from64(args[7]);
    let r = u64::from(super::j_keyStep(v[0] as u64, &mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), &a5[..], (&a6[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_rowk(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from64(args[2]);
    super::j_rowk((&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_ckK0(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from64(args[3]);
    super::j_ckK0(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_k7(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let r = u64::from(super::j_k7((&a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_k6(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from64(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    let mut a6 = from64(args[6]);
    super::j_k6(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), (&a6[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_k2(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    super::j_k2(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_k4(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from64(args[4]);
    let mut a5 = from64(args[5]);
    let mut a6 = from64(args[6]);
    super::j_k4(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), (&a6[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_ckK(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from64(args[6]);
    let mut a7 = from64(args[7]);
    let r = u64::from(super::j_ckK(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), &a5[..], (&a6[..]).try_into().unwrap(), (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_nextK(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from8(args[6]);
    let mut a7 = from64(args[7]);
    let r = u64::from(super::j_nextK(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), &a6[..], (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_enext(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from8(args[6]);
    let mut a7 = from64(args[7]);
    let r = u64::from(super::j_enext(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), &a6[..], (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_wide(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    super::j_wide(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_conv(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    super::j_conv(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_tags(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from8(args[5]);
    let mut a1 = from8(args[6]);
    let mut a2 = from8(args[7]);
    let mut a3 = from8(args[8]);
    let r = u64::from(super::j_tags(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), &a3[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_shift(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    super::j_shift((&mut a0[..]).try_into().unwrap(), &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_file(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from8(args[6]);
    super::j_file(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_write(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    super::j_write(&mut a0[..], (&mut a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_shake128_2(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::shake128_2(&a0[..], &a1[..], &mut a2[..]);
    let r = 0u64;
    (r, std::vec![to8(&a2)])
}
fn call_rejntt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from8(args[1]);
    super::rejntt((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_expandA(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from8(args[1]);
    super::expandA((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_j_ldq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from8(args[1]);
    super::j_ldq(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_vcopy(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    super::vcopy(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_subq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::subq(v[0] as u32, v[1] as u32));
    (r, std::vec![])
}
fn call_addq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::addq(v[0] as u32, v[1] as u32));
    (r, std::vec![])
}
fn call_ntt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    super::ntt((&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_ntts(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    super::ntts(&mut a0[..]);
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_arow(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    let mut a2 = from32(args[2]);
    super::arow((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_intt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    super::intt((&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_amul(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    let mut a2 = from32(args[2]);
    super::amul((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_vadd(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    super::vadd(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_abar(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    let mut a2 = from32(args[2]);
    super::abar((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_j_widen(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from32(args[1]);
    super::j_widen(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_formw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    super::j_formw(v[0] as u64, v[1] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_sym(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from64(args[4]);
    super::j_sym(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_symbols(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..6]);
    let mut a0 = from8(args[6]);
    super::j_symbols(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_otags(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..7]);
    let mut a0 = from8(args[7]);
    let mut a1 = from8(args[8]);
    let mut a2 = from8(args[9]);
    let mut a3 = from8(args[10]);
    let mut a4 = from8(args[11]);
    let r = u64::from(super::j_otags(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), &a4[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_move(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    super::j_move(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_say(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..6]);
    let mut a0 = from8(args[6]);
    let mut a1 = from64(args[7]);
    let mut a2 = from8(args[8]);
    let mut a3 = from8(args[9]);
    super::j_say(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_pass(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_pass(&a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a1), to64(&a2)])
}
fn call_j_run(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from64(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from8(args[5]);
    let mut a5 = from8(args[6]);
    let mut a6 = from8(args[7]);
    let mut a7 = from64(args[8]);
    let r = u64::from(super::j_run(v[0] as u64, &mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), &a6[..], (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_k22(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_k22(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_rho(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    super::j_rho((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_narrow(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from64(args[1]);
    super::j_narrow(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_j_tz(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::j_tz((&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_k23(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from64(args[6]);
    let r = u64::from(super::j_k23(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), &a5[..], (&a6[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2)])
}
fn call_j_tie(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    super::j_tie(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_weights(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    super::j_weights(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_tee(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    super::j_tee((&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_spread(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from64(args[6]);
    let r = u64::from(super::j_spread(&a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), &a5[..], (&a6[..]).try_into().unwrap()));
    (r, std::vec![to8(&a1), to64(&a2)])
}
fn call_j_coefs(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    super::j_coefs(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_longq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from64(args[4]);
    let mut a3 = from8(args[5]);
    super::j_longq(v[0] as u64, v[1] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_keytie(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let r = u64::from(super::j_keytie((&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_movet(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::j_movet((&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_k25(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from8(args[6]);
    let mut a7 = from64(args[7]);
    let r = u64::from(super::j_k25(&a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&mut a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), &a6[..], (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a1), to64(&a2), to8(&a3)])
}
fn call_j_unload(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from64(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from64(args[5]);
    let r = u64::from(super::j_unload(&mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), &a4[..], (&a5[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_j_long(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from64(args[5]);
    let mut a3 = from8(args[6]);
    super::j_long(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_lanes(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from64(args[0]);
    let mut a1 = from64(args[1]);
    super::j_lanes((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_keyin(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    super::j_keyin(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_addw(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    super::j_addw(v[0] as u64, &mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_trim(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    super::j_trim(v[0] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_loaded(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from64(args[4]);
    let r = u64::from(super::j_loaded(&mut a0[..], &mut a1[..], (&a2[..]).try_into().unwrap(), &a3[..], (&a4[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_post(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from64(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    let mut a6 = from8(args[6]);
    let mut a7 = from64(args[7]);
    let r = u64::from(super::j_post(&mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&mut a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), &a6[..], (&a7[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to64(&a2), to8(&a3)])
}
fn call_j_verdict(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let r = u64::from(super::j_verdict(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64));
    (r, std::vec![])
}
fn call_j_judge(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from64(args[5]);
    let mut a5 = from64(args[6]);
    let mut a6 = from8(args[7]);
    let mut a7 = from8(args[8]);
    let mut a8 = from8(args[9]);
    let mut a9 = from64(args[10]);
    let mut a10 = from8(args[11]);
    let mut a11 = from64(args[12]);
    let mut a12 = from64(args[13]);
    let r = u64::from(super::j_judge(v[0] as u64, &mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&mut a3[..]).try_into().unwrap(), (&mut a4[..]).try_into().unwrap(), (&mut a5[..]).try_into().unwrap(), (&a6[..]).try_into().unwrap(), (&a7[..]).try_into().unwrap(), (&a8[..]).try_into().unwrap(), (&a9[..]).try_into().unwrap(), &a10[..], (&a11[..]).try_into().unwrap(), (&a12[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to8(&a2), to8(&a3), to64(&a4), to64(&a5)])
}
fn call_j_ready(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    super::j_ready(v[0] as u64, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_vtag(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    super::j_vtag(v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_cover(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from8(args[6]);
    super::j_cover(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_seal(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..7]);
    let mut a0 = from8(args[7]);
    let mut a1 = from8(args[8]);
    let mut a2 = from8(args[9]);
    let mut a3 = from8(args[10]);
    let mut a4 = from8(args[11]);
    super::j_seal(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, v[5] as u64, v[6] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_send(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from8(args[5]);
    let mut a5 = from64(args[6]);
    let mut a6 = from64(args[7]);
    let r = u64::from(super::j_send(io, v[0] as u64, &mut a0[..], &mut a1[..], (&mut a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), (&a6[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to8(&a1), to8(&a2)])
}
fn call_j_code(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let r = u64::from(super::j_code(v[0] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_fresh(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let r = u64::from(super::j_fresh(&a0[..], &a1[..]));
    (r, std::vec![])
}
fn call_j_bit(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let r = u64::from(super::j_bit(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_inside(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let r = u64::from(super::j_inside((&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_broad(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let r = u64::from(super::j_broad((&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_takes(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let r = u64::from(super::j_takes(v[0] as u64, &a0[..], &a1[..], &a2[..]));
    (r, std::vec![])
}
fn call_shake256_1(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    super::shake256_1(&a0[..], &mut a1[..]);
    let r = 0u64;
    (r, std::vec![to8(&a1)])
}
fn call_j_extat(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let r = u64::from(super::j_extat(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_seed(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    super::j_seed(v[0] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_sealu(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from8(args[5]);
    let mut a5 = from8(args[6]);
    super::j_sealu(v[0] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_form1(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from8(args[6]);
    let mut a4 = from8(args[7]);
    let mut a5 = from8(args[8]);
    let r = u64::from(super::j_form1(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_oopen(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_oopen(&mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_start(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let r = u64::from(super::j_start(io, &mut a0[..], &mut a1[..], &a2[..], &a3[..]));
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_find(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let r = u64::from(super::j_find(&a0[..], &a1[..]));
    (r, std::vec![])
}
fn call_j_unseal(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from8(args[4]);
    let r = u64::from(super::j_unseal(io, v[0] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), &a3[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_late(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    super::j_late(v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_term(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from64(args[5]);
    let mut a1 = from8(args[6]);
    let mut a2 = from8(args[7]);
    super::j_term(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_ticket(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from8(args[6]);
    let mut a3 = from64(args[7]);
    super::j_ticket(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_check(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from8(args[5]);
    let r = u64::from(super::j_check(io, v[0] as u64, v[1] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), &a3[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_name(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let r = u64::from(super::j_name(v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_tally(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from8(args[5]);
    let mut a4 = from64(args[6]);
    let mut a5 = from64(args[7]);
    let r = u64::from(super::j_tally(v[0] as u64, v[1] as u64, (&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..], &a3[..], (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_mine(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from8(args[6]);
    let mut a3 = from8(args[7]);
    let mut a4 = from64(args[8]);
    let r = u64::from(super::j_mine(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, &a0[..], &a1[..], (&a2[..]).try_into().unwrap(), &a3[..], (&a4[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_counted(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from64(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from8(args[6]);
    let mut a4 = from8(args[7]);
    let mut a5 = from8(args[8]);
    let mut a6 = from64(args[9]);
    let mut a7 = from64(args[10]);
    let r = u64::from(super::j_counted(v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), &a1[..], &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), &a5[..], (&a6[..]).try_into().unwrap(), (&a7[..]).try_into().unwrap()));
    (r, std::vec![to64(&a0)])
}
fn call_rd14(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::rd14(v[0] as u32));
    (r, std::vec![])
}
fn call_extend(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from16(args[0]);
    let mut a1 = from32(args[1]);
    super::extend((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to16(&a0)])
}
fn call_offsets(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from16(args[0]);
    let mut a1 = from32(args[1]);
    super::offsets((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to16(&a0)])
}
fn call_j_six(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    super::j_six(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_shifted(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from16(args[0]);
    let mut a1 = from32(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    super::j_shifted((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to16(&a0)])
}
fn call_term(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let r = u64::from(super::term(v[0] as u16));
    (r, std::vec![])
}
fn call_half(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from16(args[0]);
    let mut a1 = from16(args[1]);
    let r = u64::from(super::half((&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_scores(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from16(args[1]);
    let mut a2 = from16(args[2]);
    super::j_scores((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_j_least(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let r = u64::from(super::j_least((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_high(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from32(args[1]);
    let mut a1 = from16(args[2]);
    let mut a2 = from16(args[3]);
    super::j_high(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_j_cands(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from16(args[1]);
    let mut a2 = from16(args[2]);
    super::j_cands((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_distinct(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_distinct((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_ones(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let r = u64::from(super::ones(v[0] as u16, v[1] as u16, v[2] as u64));
    (r, std::vec![])
}
fn call_places(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from16(args[0]);
    let mut a1 = from8(args[1]);
    super::places((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to16(&a0)])
}
fn call_ball(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from8(args[1]);
    super::ball((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_narrow(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from32(args[1]);
    super::narrow((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_auto(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from16(args[1]);
    let mut a1 = from8(args[2]);
    super::j_auto(v[0] as u16, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to16(&a0)])
}
fn call_j_sumsq(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from16(args[1]);
    let r = u64::from(super::j_sumsq(v[0] as u64, (&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_filter(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_filter((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_twin(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let r = u64::from(super::j_twin((&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_mate(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let r = u64::from(super::j_mate(v[0] as u64, (&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_pick(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from16(args[1]);
    let mut a2 = from16(args[2]);
    let mut a3 = from8(args[3]);
    let r = u64::from(super::j_pick((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_picks(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from64(args[3]);
    let r = u64::from(super::j_picks(v[0] as u64, v[1] as u64, &mut a0[..], (&a1[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_kitat(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_kitat((&a0[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_formv(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from8(args[6]);
    super::j_formv(v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_owns(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from64(args[2]);
    let mut a2 = from8(args[3]);
    let mut a3 = from8(args[4]);
    super::j_owns(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_fars(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from64(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    super::j_fars(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_rests(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from64(args[5]);
    let mut a1 = from64(args[6]);
    let mut a2 = from64(args[7]);
    super::j_rests(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0), to64(&a1)])
}
fn call_j_admits(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let r = u64::from(super::j_admits(v[0] as u64, v[1] as u64));
    (r, std::vec![])
}
fn call_j_cellsum(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let r = u64::from(super::j_cellsum(v[0] as u64, v[1] as u64, &a0[..]));
    (r, std::vec![])
}
fn call_j_share(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from64(args[5]);
    let r = u64::from(super::j_share(v[0] as u64, v[1] as u64, &a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_part(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from64(args[4]);
    let mut a1 = from64(args[5]);
    let mut a2 = from64(args[6]);
    super::j_part(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_key(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from64(args[2]);
    let mut a1 = from64(args[3]);
    super::j_key(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to64(&a0)])
}
fn call_j_shut(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from64(args[2]);
    super::j_shut(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_pieces(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from64(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from8(args[5]);
    let mut a4 = from8(args[6]);
    let mut a5 = from64(args[7]);
    let r = u64::from(super::j_pieces(v[0] as u64, v[1] as u64, &mut a0[..], (&mut a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to64(&a1)])
}
fn call_widen(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from8(args[1]);
    super::widen((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_cmul(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    let mut a2 = from32(args[2]);
    super::cmul(&mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_j_encResps(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from8(args[5]);
    let mut a1 = from64(args[6]);
    let mut a2 = from8(args[7]);
    let mut a3 = from8(args[8]);
    let mut a4 = from8(args[9]);
    let r = u64::from(super::j_encResps(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), &a2[..], (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_spent(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    super::j_spent(v[0] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_form3(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..5]);
    let mut a0 = from8(args[5]);
    let mut a1 = from8(args[6]);
    let mut a2 = from8(args[7]);
    let mut a3 = from8(args[8]);
    let mut a4 = from8(args[9]);
    let mut a5 = from64(args[10]);
    let r = u64::from(super::j_form3(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, v[4] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_reply(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from8(args[6]);
    let r = u64::from(super::j_reply(io, v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], &mut a1[..], (&a2[..]).try_into().unwrap(), &a3[..]));
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_burn(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    super::j_burn(v[0] as u64, &mut a0[..], (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_erase(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from8(args[2]);
    let mut a2 = from8(args[3]);
    super::j_erase(v[0] as u64, &mut a0[..], &a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_return(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    super::j_return(v[0] as u64, v[1] as u64, &mut a0[..], &mut a1[..], (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_runhash(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    super::j_runhash(v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_cx(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::j_cx((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_note(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    super::j_note(v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_notes(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    super::j_notes(io, v[0] as u64, v[1] as u64, v[2] as u64, &mut a0[..], (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_rowed(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let r = u64::from(super::j_rowed(io, v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_echoed(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let r = u64::from(super::j_echoed(&a0[..]));
    (r, std::vec![])
}
fn call_j_claim(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let r = u64::from(super::j_claim(&a0[..], (&a1[..]).try_into().unwrap()));
    (r, std::vec![])
}
fn call_j_ticketed(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let r = u64::from(super::j_ticketed((&a0[..]).try_into().unwrap(), &a1[..], &a2[..]));
    (r, std::vec![])
}
fn call_j_value(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::j_value((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_printed(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let r = u64::from(super::j_printed((&a0[..]).try_into().unwrap(), &a1[..]));
    (r, std::vec![])
}
fn call_j_cxof(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    super::j_cxof((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0)])
}
fn call_j_accuse(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from8(args[5]);
    let mut a4 = from8(args[6]);
    let r = u64::from(super::j_accuse(io, v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), &a3[..], &a4[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_witness(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..2]);
    let mut a0 = from8(args[2]);
    let mut a1 = from8(args[3]);
    let mut a2 = from8(args[4]);
    let mut a3 = from8(args[5]);
    let r = u64::from(super::j_witness(io, v[0] as u64, v[1] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_j_vouched(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..4]);
    let mut a0 = from8(args[4]);
    let mut a1 = from8(args[5]);
    let mut a2 = from8(args[6]);
    let r = u64::from(super::j_vouched(v[0] as u64, v[1] as u64, v[2] as u64, v[3] as u64, (&a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), &a2[..]));
    (r, std::vec![])
}
fn call_j_show(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from8(args[6]);
    let mut a4 = from8(args[7]);
    let r = u64::from(super::j_show(io, v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), &a3[..], &a4[..]));
    (r, std::vec![to8(&a0)])
}
fn call_j_held(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..3]);
    let mut a0 = from8(args[3]);
    let mut a1 = from8(args[4]);
    let mut a2 = from8(args[5]);
    let mut a3 = from8(args[6]);
    let r = u64::from(super::j_held(io, v[0] as u64, v[1] as u64, v[2] as u64, (&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), &a3[..]));
    (r, std::vec![to8(&a0)])
}
fn call_ballt(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from8(args[1]);
    super::ballt((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_shift(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from32(args[1]);
    super::shift(v[0] as u64, (&mut a0[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_vsub(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    super::vsub(&mut a0[..], &a1[..]);
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_back(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from32(args[0]);
    let mut a1 = from32(args[1]);
    let mut a2 = from32(args[2]);
    let mut a3 = from32(args[3]);
    let mut a4 = from32(args[4]);
    super::back((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap());
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_hints(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from32(args[1]);
    let mut a2 = from32(args[2]);
    let r = u64::from(super::hints((&mut a0[..]).try_into().unwrap(), (&a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0)])
}
fn call_vfrom(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from32(args[1]);
    super::vfrom(v[0] as u32, &mut a0[..]);
    let r = 0u64;
    (r, std::vec![to32(&a0)])
}
fn call_assemble(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..1]);
    let mut a0 = from8(args[1]);
    let mut a1 = from32(args[2]);
    let mut a2 = from32(args[3]);
    let mut a3 = from8(args[4]);
    let mut a4 = from8(args[5]);
    let mut a5 = from32(args[6]);
    let mut a6 = from32(args[7]);
    let r = u64::from(super::assemble(v[0] as u64, (&mut a0[..]).try_into().unwrap(), (&mut a1[..]).try_into().unwrap(), (&a2[..]).try_into().unwrap(), (&a3[..]).try_into().unwrap(), (&a4[..]).try_into().unwrap(), (&a5[..]).try_into().unwrap(), (&a6[..]).try_into().unwrap()));
    (r, std::vec![to8(&a0), to32(&a1)])
}
fn call_j_makee(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_makee(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_keygene(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_keygene(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_batche(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_batche(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_leavee(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_leavee(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_joine(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_joine(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_firste(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_firste(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_stepe(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_stepe(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_begin(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_begin(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_phase(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_phase(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_closee(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_closee(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_handede(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_handede(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_free(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_free(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_assist(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_assist(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_hear(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_hear(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
fn call_j_asm(io: &mut dyn Io, work: &mut Work, args: &[&str]) -> Out {
    let v = scalars(&args[..0]);
    let mut a0 = from8(args[0]);
    let mut a1 = from8(args[1]);
    let mut a2 = from8(args[2]);
    let mut a3 = from8(args[3]);
    let mut a4 = from8(args[4]);
    let mut a5 = from8(args[5]);
    super::j_asm(io, work, &mut a0[..], &mut a1[..], &a2[..], &a3[..], &a4[..], &a5[..]);
    let r = 0u64;
    (r, std::vec![to8(&a0), to8(&a1)])
}
static ALL: &[(bool, &str, usize, fn(&mut dyn Io, &mut Work, &[&str]) -> Out)] = &[
    (false, "sponge_xor", 3, call_sponge_xor),
    (false, "keccak_f", 1, call_keccak_f),
    (false, "sponge_absorb", 4, call_sponge_absorb),
    (false, "store_lane", 2, call_store_lane),
    (false, "sponge_read", 2, call_sponge_read),
    (false, "sponge_squeeze", 5, call_sponge_squeeze),
    (false, "kem_sha", 5, call_kem_sha),
    (false, "unpack", 3, call_unpack),
    (false, "kem_csub", 1, call_kem_csub),
    (false, "kem_noise", 3, call_kem_noise),
    (false, "kem_red", 1, call_kem_red),
    (false, "kem_ntt", 1, call_kem_ntt),
    (false, "kem_secret", 2, call_kem_secret),
    (false, "kem_sample", 4, call_kem_sample),
    (false, "kem_dot", 3, call_kem_dot),
    (false, "kem_add", 2, call_kem_add),
    (false, "pack", 3, call_pack),
    (false, "bcopy", 2, call_bcopy),
    (false, "kem_gen", 3, call_kem_gen),
    (false, "j_used", 1, call_j_used),
    (false, "j_comok", 2, call_j_comok),
    (false, "j_partySlot", 4, call_j_partySlot),
    (false, "j_params", 10, call_j_params),
    (false, "j_task", 10, call_j_task),
    (false, "shake256_2", 3, call_shake256_2),
    (false, "j_bound", 3, call_j_bound),
    (false, "j_keyed", 2, call_j_keyed),
    (false, "bzero", 1, call_bzero),
    (false, "j_cdiv", 2, call_j_cdiv),
    (false, "j_max", 2, call_j_max),
    (false, "load32", 1, call_load32),
    (false, "load64", 1, call_load64),
    (false, "j_pdims", 2, call_j_pdims),
    (false, "j_psize", 2, call_j_psize),
    (false, "j_offK", 2, call_j_offK),
    (false, "j_kgeo", 3, call_j_kgeo),
    (false, "j_sizeK", 2, call_j_sizeK),
    (false, "j_size", 2, call_j_size),
    (false, "j_put64", 2, call_j_put64),
    (false, "j_room", 3, call_j_room),
    (false, "j_ekat", 3, call_j_ekat),
    (false, "vin", 3, call_vin),
    (false, "kem_ok", 1, call_kem_ok),
    (false, "same", 2, call_same),
    (false, "j_eks", 5, call_j_eks),
    (false, "j_bytes", 2, call_j_bytes),
    (false, "j_ld3", 1, call_j_ld3),
    (false, "j_unpack", 3, call_j_unpack),
    (false, "j_st8", 2, call_j_st8),
    (false, "j_st", 2, call_j_st),
    (false, "j_unpackw", 3, call_j_unpackw),
    (false, "store32", 2, call_store32),
    (false, "j_load", 3, call_j_load),
    (false, "sponge_start", 1, call_sponge_start),
    (false, "cshake256_5", 6, call_cshake256_5),
    (false, "cshake256_4", 5, call_cshake256_4),
    (false, "j_drawn", 6, call_j_drawn),
    (false, "kem_intt", 1, call_kem_intt),
    (false, "kem_compress", 3, call_kem_compress),
    (false, "kem_decode", 2, call_kem_decode),
    (false, "kem_decompress", 3, call_kem_decompress),
    (false, "kem_encrypt", 4, call_kem_encrypt),
    (false, "kem_enc", 4, call_kem_enc),
    (false, "j_caps", 8, call_j_caps),
    (false, "j_open", 10, call_j_open),
    (false, "j_quorum", 2, call_j_quorum),
    (false, "j_set", 4, call_j_set),
    (false, "j_okq", 2, call_j_okq),
    (false, "j_pkof", 3, call_j_pkof),
    (false, "cshake256_2", 3, call_cshake256_2),
    (false, "cshake256_3", 4, call_cshake256_3),
    (false, "j_ids", 5, call_j_ids),
    (false, "kem_sub", 2, call_kem_sub),
    (false, "kem_decrypt", 3, call_kem_decrypt),
    (false, "kem_dec", 5, call_kem_dec),
    (false, "cshake256_6", 7, call_cshake256_6),
    (false, "j_pairkey", 8, call_j_pairkey),
    (false, "j_pairs", 7, call_j_pairs),
    (false, "j_dealers", 1, call_j_dealers),
    (false, "j_npartners", 1, call_j_npartners),
    (false, "j_nseeds", 1, call_j_nseeds),
    (false, "j_runkeys", 2, call_j_runkeys),
    (false, "j_rekey", 7, call_j_rekey),
    (false, "j_zero", 1, call_j_zero),
    (false, "j_digits", 4, call_j_digits),
    (false, "j_draw", 6, call_j_draw),
    (false, "j_strm", 7, call_j_strm),
    (false, "j_pfill", 9, call_j_pfill),
    (false, "j_rank", 3, call_j_rank),
    (false, "j_pcor", 5, call_j_pcor),
    (false, "j_step", 1, call_j_step),
    (false, "j_csub", 2, call_j_csub),
    (false, "j_redc", 3, call_j_redc),
    (false, "j_montp", 2, call_j_montp),
    (false, "j_up", 2, call_j_up),
    (false, "j_sub", 3, call_j_sub),
    (false, "csub", 1, call_csub),
    (false, "redq", 1, call_redq),
    (false, "mulq", 2, call_mulq),
    (false, "j_mont", 3, call_j_mont),
    (false, "j_pow", 3, call_j_pow),
    (false, "j_inv", 2, call_j_inv),
    (false, "j_binv", 3, call_j_binv),
    (false, "j_dens", 4, call_j_dens),
    (false, "j_mul", 3, call_j_mul),
    (false, "j_nums", 5, call_j_nums),
    (false, "j_prows", 9, call_j_prows),
    (false, "j_ld", 2, call_j_ld),
    (false, "j_redq", 1, call_j_redq),
    (false, "j_red", 4, call_j_red),
    (false, "j_dot1", 5, call_j_dot1),
    (false, "j_ppoly", 11, call_j_ppoly),
    (false, "j_pcorr", 7, call_j_pcorr),
    (false, "j_powers", 3, call_j_powers),
    (false, "j_pst", 4, call_j_pst),
    (false, "j_pext", 13, call_j_pext),
    (false, "j_pdeal", 18, call_j_pdeal),
    (false, "j_add", 3, call_j_add),
    (false, "j_had", 2, call_j_had),
    (false, "j_vscale", 3, call_j_vscale),
    (false, "j_pmix", 5, call_j_pmix),
    (false, "j_pmask", 10, call_j_pmask),
    (false, "j_st3", 2, call_j_st3),
    (false, "j_pack", 3, call_j_pack),
    (false, "j_packw", 5, call_j_packw),
    (false, "j_pfirst", 5, call_j_pfirst),
    (false, "j_seeded", 3, call_j_seeded),
    (false, "j_sends", 3, call_j_sends),
    (false, "j_dealOff", 6, call_j_dealOff),
    (false, "j_seedpts", 3, call_j_seedpts),
    (false, "j_seedrows", 7, call_j_seedrows),
    (false, "j_dot", 5, call_j_dot),
    (false, "j_comb", 4, call_j_comb),
    (false, "j_vadd", 3, call_j_vadd),
    (false, "j_dealOut", 9, call_j_dealOut),
    (false, "j_firstK", 5, call_j_firstK),
    (false, "j_efirst", 5, call_j_efirst),
    (false, "j_binds", 4, call_j_binds),
    (false, "j_dealt", 5, call_j_dealt),
    (false, "j_begun", 3, call_j_begun),
    (false, "j_pnsum", 6, call_j_pnsum),
    (false, "j_pcnt", 2, call_j_pcnt),
    (false, "j_ptos", 2, call_j_ptos),
    (false, "j_pnret", 4, call_j_pnret),
    (false, "j_pplan", 2, call_j_pplan),
    (false, "j_planK", 2, call_j_planK),
    (false, "j_plan", 2, call_j_plan),
    (false, "j_k", 1, call_j_k),
    (false, "j_row", 10, call_j_row),
    (false, "j_lst", 3, call_j_lst),
    (false, "j_listed", 2, call_j_listed),
    (false, "j_runform", 3, call_j_runform),
    (false, "j_form", 9, call_j_form),
    (false, "j_postform", 3, call_j_postform),
    (false, "j_await", 5, call_j_await),
    (false, "j_lenp", 1, call_j_lenp),
    (false, "j_places", 3, call_j_places),
    (false, "j_offsets", 2, call_j_offsets),
    (false, "j_okp", 4, call_j_okp),
    (false, "j_okv", 6, call_j_okv),
    (false, "j_oke", 4, call_j_oke),
    (false, "j_okw", 4, call_j_okw),
    (false, "j_tail", 2, call_j_tail),
    (false, "j_okt", 4, call_j_okt),
    (false, "j_read", 3, call_j_read),
    (false, "j_hold", 1, call_j_hold),
    (false, "j_receive", 4, call_j_receive),
    (false, "cshake256_7", 8, call_cshake256_7),
    (false, "j_tag", 9, call_j_tag),
    (false, "j_checks", 8, call_j_checks),
    (false, "j_rootsq", 3, call_j_rootsq),
    (false, "j_view", 8, call_j_view),
    (false, "j_nextth", 6, call_j_nextth),
    (false, "j_peers", 3, call_j_peers),
    (false, "j_stop", 1, call_j_stop),
    (false, "j_passes", 3, call_j_passes),
    (false, "j_poff", 2, call_j_poff),
    (false, "j_pld", 3, call_j_pld),
    (false, "j_pget", 4, call_j_pget),
    (false, "j_psums", 14, call_j_psums),
    (false, "j_pun", 3, call_j_pun),
    (false, "j_pw", 3, call_j_pw),
    (false, "j_pput", 4, call_j_pput),
    (false, "j_phat", 2, call_j_phat),
    (false, "j_points", 3, call_j_points),
    (false, "j_lag", 4, call_j_lag),
    (false, "j_wt", 3, call_j_wt),
    (false, "j_vsub", 3, call_j_vsub),
    (false, "j_pad", 7, call_j_pad),
    (false, "j_mag", 3, call_j_mag),
    (false, "j_gauss", 3, call_j_gauss),
    (false, "j_chain", 7, call_j_chain),
    (false, "j_dither", 6, call_j_dither),
    (false, "j_redp", 1, call_j_redp),
    (false, "j_sgn", 2, call_j_sgn),
    (false, "j_cen", 1, call_j_cen),
    (false, "j_round1", 3, call_j_round1),
    (false, "j_round", 3, call_j_round),
    (false, "j_ld4", 2, call_j_ld4),
    (false, "j_rounding", 9, call_j_rounding),
    (false, "j_psq", 3, call_j_psq),
    (false, "j_pdone", 2, call_j_pdone),
    (false, "j_pstep0", 8, call_j_pstep0),
    (false, "j_audraw", 7, call_j_audraw),
    (false, "j_pret", 10, call_j_pret),
    (false, "j_plb", 2, call_j_plb),
    (false, "j_pback", 5, call_j_pback),
    (false, "j_psrc", 3, call_j_psrc),
    (false, "j_psg", 5, call_j_psg),
    (false, "j_pnine", 6, call_j_pnine),
    (false, "j_plog4", 2, call_j_plog4),
    (false, "j_opened", 5, call_j_opened),
    (false, "j_rowsum", 2, call_j_rowsum),
    (false, "j_audit", 7, call_j_audit),
    (false, "j_pmb", 2, call_j_pmb),
    (false, "j_pxb", 2, call_j_pxb),
    (false, "j_pnp", 3, call_j_pnp),
    (false, "j_pmx", 2, call_j_pmx),
    (false, "j_pn6", 3, call_j_pn6),
    (false, "j_pmaskno", 5, call_j_pmaskno),
    (false, "j_popen", 5, call_j_popen),
    (false, "j_pstep1", 9, call_j_pstep1),
    (false, "j_pres", 3, call_j_pres),
    (false, "j_plog5", 2, call_j_plog5),
    (false, "j_hadg", 4, call_j_hadg),
    (false, "j_norm", 1, call_j_norm),
    (false, "j_core", 5, call_j_core),
    (false, "j_mixu", 4, call_j_mixu),
    (false, "j_pmixu", 4, call_j_pmixu),
    (false, "j_plog6", 2, call_j_plog6),
    (false, "j_pnc", 3, call_j_pnc),
    (false, "j_roots", 2, call_j_roots),
    (false, "j_slottab", 1, call_j_slottab),
    (false, "j_copy", 2, call_j_copy),
    (false, "j_tw", 3, call_j_tw),
    (false, "j_lay2", 6, call_j_lay2),
    (false, "j_lay3", 6, call_j_lay3),
    (false, "j_dft", 5, call_j_dft),
    (false, "j_slots", 4, call_j_slots),
    (false, "j_slot1", 3, call_j_slot1),
    (false, "j_ppolyx", 4, call_j_ppolyx),
    (false, "j_plogu", 2, call_j_plogu),
    (false, "j_padw", 6, call_j_padw),
    (false, "j_psumu", 5, call_j_psumu),
    (false, "j_pwpub", 4, call_j_pwpub),
    (false, "j_pup", 4, call_j_pup),
    (false, "j_ppar", 1, call_j_ppar),
    (false, "j_pseg", 4, call_j_pseg),
    (false, "j_pregs", 4, call_j_pregs),
    (false, "j_pcell", 3, call_j_pcell),
    (false, "j_poh", 4, call_j_poh),
    (false, "j_pscat", 4, call_j_pscat),
    (false, "j_pcmp", 6, call_j_pcmp),
    (false, "j_pwide7", 5, call_j_pwide7),
    (false, "j_pwide8", 5, call_j_pwide8),
    (false, "j_pform", 3, call_j_pform),
    (false, "j_psingle", 7, call_j_psingle),
    (false, "j_neg", 2, call_j_neg),
    (false, "j_pcoins", 3, call_j_pcoins),
    (false, "j_pwsum", 2, call_j_pwsum),
    (false, "j_pside", 10, call_j_pside),
    (false, "j_plast", 2, call_j_plast),
    (false, "j_pstepn", 10, call_j_pstepn),
    (false, "j_pbits", 4, call_j_pbits),
    (false, "j_ptd", 4, call_j_ptd),
    (false, "j_list", 5, call_j_list),
    (false, "j_ckP0", 4, call_j_ckP0),
    (false, "j_rows", 15, call_j_rows),
    (false, "j_fit", 5, call_j_fit),
    (false, "j_fits", 16, call_j_fits),
    (false, "j_coin", 6, call_j_coin),
    (false, "j_same", 2, call_j_same),
    (false, "j_st4", 2, call_j_st4),
    (false, "j_off", 2, call_j_off),
    (false, "j_split", 4, call_j_split),
    (false, "j_dotl", 5, call_j_dotl),
    (false, "j_emont", 4, call_j_emont),
    (false, "j_vup", 2, call_j_vup),
    (false, "j_emul", 4, call_j_emul),
    (false, "j_eby", 3, call_j_eby),
    (false, "j_epow", 4, call_j_epow),
    (false, "j_p7", 4, call_j_p7),
    (false, "j_cseg", 3, call_j_cseg),
    (false, "j_cgeo", 3, call_j_cgeo),
    (false, "j_combw", 6, call_j_combw),
    (false, "j_montw", 2, call_j_montw),
    (false, "j_mixed", 7, call_j_mixed),
    (false, "j_slide", 3, call_j_slide),
    (false, "j_slotpt", 1, call_j_slotpt),
    (false, "j_einv", 2, call_j_einv),
    (false, "j_ups", 5, call_j_ups),
    (false, "j_rowp", 7, call_j_rowp),
    (false, "j_oddtab", 2, call_j_oddtab),
    (false, "j_erows", 3, call_j_erows),
    (false, "j_turn", 4, call_j_turn),
    (false, "j_oddl", 5, call_j_oddl),
    (false, "j_odd", 5, call_j_odd),
    (false, "j_ctail", 5, call_j_ctail),
    (false, "j_cfind", 3, call_j_cfind),
    (false, "j_col", 6, call_j_col),
    (false, "j_two", 2, call_j_two),
    (false, "j_pair", 4, call_j_pair),
    (false, "j_lane", 6, call_j_lane),
    (false, "j_grow", 3, call_j_grow),
    (false, "j_row8", 4, call_j_row8),
    (false, "j_crows", 4, call_j_crows),
    (false, "j_eight", 14, call_j_eight),
    (false, "j_fold1", 5, call_j_fold1),
    (false, "j_axpy", 4, call_j_axpy),
    (false, "j_lsig", 3, call_j_lsig),
    (false, "j_terma", 4, call_j_terma),
    (false, "j_rowq", 3, call_j_rowq),
    (false, "j_termb", 6, call_j_termb),
    (false, "j_sum", 7, call_j_sum),
    (false, "j_p2", 7, call_j_p2),
    (false, "j_masked", 5, call_j_masked),
    (false, "j_elt", 4, call_j_elt),
    (false, "j_pts", 1, call_j_pts),
    (false, "j_numse", 4, call_j_numse),
    (false, "j_lagr", 4, call_j_lagr),
    (false, "j_down", 1, call_j_down),
    (false, "j_cdot", 6, call_j_cdot),
    (false, "j_tdot", 5, call_j_tdot),
    (false, "j_eval1", 7, call_j_eval1),
    (false, "j_cmove", 3, call_j_cmove),
    (false, "j_target", 6, call_j_target),
    (false, "j_ctie", 5, call_j_ctie),
    (false, "j_edot", 4, call_j_edot),
    (false, "j_claim1", 7, call_j_claim1),
    (false, "j_p3", 6, call_j_p3),
    (false, "j_deni", 2, call_j_deni),
    (false, "j_grow2", 5, call_j_grow2),
    (false, "j_far", 7, call_j_far),
    (false, "j_fold2", 6, call_j_fold2),
    (false, "j_p4", 6, call_j_p4),
    (false, "j_second", 6, call_j_second),
    (false, "j_count", 1, call_j_count),
    (false, "j_lagi", 3, call_j_lagi),
    (false, "j_blind", 7, call_j_blind),
    (false, "j_rest", 5, call_j_rest),
    (false, "j_claim2", 7, call_j_claim2),
    (false, "j_p6", 7, call_j_p6),
    (false, "j_ckP", 8, call_j_ckP),
    (false, "j_pmove", 5, call_j_pmove),
    (false, "j_pout", 4, call_j_pout),
    (false, "j_pnext", 8, call_j_pnext),
    (false, "j_dealRows", 12, call_j_dealRows),
    (false, "j_vmont", 3, call_j_vmont),
    (false, "j_dealIn", 11, call_j_dealIn),
    (false, "j_shares", 6, call_j_shares),
    (false, "j_parts", 4, call_j_parts),
    (false, "j_hand", 7, call_j_hand),
    (false, "j_resh4", 5, call_j_resh4),
    (false, "j_kmove", 4, call_j_kmove),
    (false, "j_entry", 5, call_j_entry),
    (false, "j_resh6", 9, call_j_resh6),
    (false, "j_agree", 11, call_j_agree),
    (false, "j_resh7", 4, call_j_resh7),
    (false, "j_nextR", 8, call_j_nextR),
    (false, "j_squares", 6, call_j_squares),
    (false, "j_step3", 7, call_j_step3),
    (false, "j_signs", 5, call_j_signs),
    (false, "j_bits", 5, call_j_bits),
    (false, "j_keyTrip", 3, call_j_keyTrip),
    (false, "j_keyPairs", 4, call_j_keyPairs),
    (false, "j_key4", 3, call_j_key4),
    (false, "j_submask", 5, call_j_submask),
    (false, "j_kseg", 8, call_j_kseg),
    (false, "j_showw", 6, call_j_showw),
    (false, "j_reveal", 6, call_j_reveal),
    (false, "j_keyPick", 4, call_j_keyPick),
    (false, "j_plus", 4, call_j_plus),
    (false, "j_unslots", 3, call_j_unslots),
    (false, "j_keyGam", 3, call_j_keyGam),
    (false, "j_keyOut", 3, call_j_keyOut),
    (false, "j_keyHold", 6, call_j_keyHold),
    (false, "j_absorb", 2, call_j_absorb),
    (false, "j_took", 4, call_j_took),
    (false, "j_keyS", 4, call_j_keyS),
    (false, "j_keyCross", 6, call_j_keyCross),
    (false, "j_key5", 3, call_j_key5),
    (false, "j_seginit", 5, call_j_seginit),
    (false, "j_keySeg", 7, call_j_keySeg),
    (false, "j_stepV", 3, call_j_stepV),
    (false, "j_lessV", 5, call_j_lessV),
    (false, "j_stepP", 4, call_j_stepP),
    (false, "j_lessP", 6, call_j_lessP),
    (false, "j_keyLess", 8, call_j_keyLess),
    (false, "j_key6", 2, call_j_key6),
    (false, "j_keyVals", 3, call_j_keyVals),
    (false, "j_num", 1, call_j_num),
    (false, "j_key11", 3, call_j_key11),
    (false, "j_keyCap", 1, call_j_keyCap),
    (false, "j_key12", 6, call_j_key12),
    (false, "j_key16", 4, call_j_key16),
    (false, "j_keyForm", 6, call_j_keyForm),
    (false, "j_keyStep", 8, call_j_keyStep),
    (false, "j_rowk", 3, call_j_rowk),
    (false, "j_ckK0", 4, call_j_ckK0),
    (false, "j_k7", 3, call_j_k7),
    (false, "j_k6", 7, call_j_k6),
    (false, "j_k2", 6, call_j_k2),
    (false, "j_k4", 7, call_j_k4),
    (false, "j_ckK", 8, call_j_ckK),
    (false, "j_nextK", 8, call_j_nextK),
    (false, "j_enext", 8, call_j_enext),
    (false, "j_wide", 3, call_j_wide),
    (false, "j_conv", 4, call_j_conv),
    (false, "j_tags", 9, call_j_tags),
    (false, "j_shift", 2, call_j_shift),
    (false, "j_file", 7, call_j_file),
    (false, "j_write", 5, call_j_write),
    (false, "shake128_2", 3, call_shake128_2),
    (false, "rejntt", 2, call_rejntt),
    (false, "expandA", 2, call_expandA),
    (false, "j_ldq", 2, call_j_ldq),
    (false, "vcopy", 2, call_vcopy),
    (false, "subq", 2, call_subq),
    (false, "addq", 2, call_addq),
    (false, "ntt", 1, call_ntt),
    (false, "ntts", 1, call_ntts),
    (false, "arow", 3, call_arow),
    (false, "intt", 1, call_intt),
    (false, "amul", 3, call_amul),
    (false, "vadd", 2, call_vadd),
    (false, "abar", 3, call_abar),
    (false, "j_widen", 2, call_j_widen),
    (false, "j_formw", 4, call_j_formw),
    (false, "j_sym", 5, call_j_sym),
    (false, "j_symbols", 7, call_j_symbols),
    (false, "j_otags", 12, call_j_otags),
    (false, "j_move", 4, call_j_move),
    (false, "j_say", 10, call_j_say),
    (false, "j_pass", 6, call_j_pass),
    (false, "j_run", 9, call_j_run),
    (false, "j_k22", 6, call_j_k22),
    (false, "j_rho", 2, call_j_rho),
    (false, "j_narrow", 2, call_j_narrow),
    (false, "j_tz", 3, call_j_tz),
    (false, "j_k23", 7, call_j_k23),
    (false, "j_tie", 4, call_j_tie),
    (false, "j_weights", 3, call_j_weights),
    (false, "j_tee", 5, call_j_tee),
    (false, "j_spread", 7, call_j_spread),
    (false, "j_coefs", 3, call_j_coefs),
    (false, "j_longq", 6, call_j_longq),
    (false, "j_keytie", 5, call_j_keytie),
    (false, "j_movet", 3, call_j_movet),
    (false, "j_k25", 8, call_j_k25),
    (false, "j_unload", 6, call_j_unload),
    (false, "j_long", 7, call_j_long),
    (false, "j_lanes", 2, call_j_lanes),
    (false, "j_keyin", 3, call_j_keyin),
    (false, "j_addw", 3, call_j_addw),
    (false, "j_trim", 2, call_j_trim),
    (false, "j_loaded", 5, call_j_loaded),
    (false, "j_post", 8, call_j_post),
    (false, "j_verdict", 4, call_j_verdict),
    (false, "j_judge", 14, call_j_judge),
    (false, "j_ready", 2, call_j_ready),
    (false, "j_vtag", 6, call_j_vtag),
    (false, "j_cover", 7, call_j_cover),
    (false, "j_seal", 12, call_j_seal),
    (false, "j_send", 8, call_j_send),
    (false, "j_code", 2, call_j_code),
    (false, "j_fresh", 2, call_j_fresh),
    (false, "j_bit", 2, call_j_bit),
    (false, "j_inside", 2, call_j_inside),
    (false, "j_broad", 3, call_j_broad),
    (false, "j_takes", 4, call_j_takes),
    (false, "shake256_1", 2, call_shake256_1),
    (false, "j_extat", 2, call_j_extat),
    (false, "j_seed", 4, call_j_seed),
    (false, "j_sealu", 7, call_j_sealu),
    (false, "j_form1", 9, call_j_form1),
    (false, "j_oopen", 6, call_j_oopen),
    (false, "j_start", 4, call_j_start),
    (false, "j_find", 2, call_j_find),
    (false, "j_unseal", 5, call_j_unseal),
    (false, "j_late", 6, call_j_late),
    (false, "j_term", 8, call_j_term),
    (false, "j_ticket", 8, call_j_ticket),
    (false, "j_check", 6, call_j_check),
    (false, "j_name", 5, call_j_name),
    (false, "j_tally", 8, call_j_tally),
    (false, "j_mine", 9, call_j_mine),
    (false, "j_counted", 11, call_j_counted),
    (false, "rd14", 1, call_rd14),
    (false, "extend", 2, call_extend),
    (false, "offsets", 2, call_offsets),
    (false, "j_six", 3, call_j_six),
    (false, "j_shifted", 4, call_j_shifted),
    (false, "term", 1, call_term),
    (false, "half", 2, call_half),
    (false, "j_scores", 3, call_j_scores),
    (false, "j_least", 1, call_j_least),
    (false, "j_high", 4, call_j_high),
    (false, "j_cands", 3, call_j_cands),
    (false, "j_distinct", 1, call_j_distinct),
    (false, "ones", 3, call_ones),
    (false, "places", 2, call_places),
    (false, "ball", 2, call_ball),
    (false, "narrow", 2, call_narrow),
    (false, "j_auto", 3, call_j_auto),
    (false, "j_sumsq", 2, call_j_sumsq),
    (false, "j_filter", 1, call_j_filter),
    (false, "j_twin", 2, call_j_twin),
    (false, "j_mate", 3, call_j_mate),
    (false, "j_pick", 4, call_j_pick),
    (false, "j_picks", 4, call_j_picks),
    (false, "j_kitat", 1, call_j_kitat),
    (false, "j_formv", 7, call_j_formv),
    (false, "j_owns", 5, call_j_owns),
    (false, "j_fars", 4, call_j_fars),
    (false, "j_rests", 8, call_j_rests),
    (false, "j_admits", 2, call_j_admits),
    (false, "j_cellsum", 3, call_j_cellsum),
    (false, "j_share", 6, call_j_share),
    (false, "j_part", 7, call_j_part),
    (false, "j_key", 4, call_j_key),
    (false, "j_shut", 3, call_j_shut),
    (false, "j_pieces", 8, call_j_pieces),
    (false, "widen", 2, call_widen),
    (false, "cmul", 3, call_cmul),
    (false, "j_encResps", 10, call_j_encResps),
    (false, "j_spent", 4, call_j_spent),
    (false, "j_form3", 11, call_j_form3),
    (false, "j_reply", 7, call_j_reply),
    (false, "j_burn", 3, call_j_burn),
    (false, "j_erase", 4, call_j_erase),
    (false, "j_return", 5, call_j_return),
    (false, "j_runhash", 5, call_j_runhash),
    (false, "j_cx", 3, call_j_cx),
    (false, "j_note", 6, call_j_note),
    (false, "j_notes", 6, call_j_notes),
    (false, "j_rowed", 5, call_j_rowed),
    (false, "j_echoed", 1, call_j_echoed),
    (false, "j_claim", 2, call_j_claim),
    (false, "j_ticketed", 3, call_j_ticketed),
    (false, "j_value", 3, call_j_value),
    (false, "j_printed", 2, call_j_printed),
    (false, "j_cxof", 3, call_j_cxof),
    (false, "j_accuse", 7, call_j_accuse),
    (false, "j_witness", 6, call_j_witness),
    (false, "j_vouched", 7, call_j_vouched),
    (false, "j_show", 8, call_j_show),
    (false, "j_held", 7, call_j_held),
    (false, "ballt", 2, call_ballt),
    (false, "shift", 2, call_shift),
    (false, "vsub", 2, call_vsub),
    (false, "back", 5, call_back),
    (false, "hints", 3, call_hints),
    (false, "vfrom", 2, call_vfrom),
    (false, "assemble", 8, call_assemble),
    (true, "j_makee", 6, call_j_makee),
    (true, "j_keygene", 6, call_j_keygene),
    (true, "j_batche", 6, call_j_batche),
    (true, "j_leavee", 6, call_j_leavee),
    (true, "j_joine", 6, call_j_joine),
    (true, "j_firste", 6, call_j_firste),
    (true, "j_stepe", 6, call_j_stepe),
    (true, "j_begin", 6, call_j_begin),
    (true, "j_phase", 6, call_j_phase),
    (true, "j_closee", 6, call_j_closee),
    (true, "j_handede", 6, call_j_handede),
    (true, "j_free", 6, call_j_free),
    (true, "j_assist", 6, call_j_assist),
    (true, "j_hear", 6, call_j_hear),
    (true, "j_asm", 6, call_j_asm),
];
