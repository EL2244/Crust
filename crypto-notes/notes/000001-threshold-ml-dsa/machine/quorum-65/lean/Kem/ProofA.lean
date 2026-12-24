import Kem.Code
import Kem.Facts
import Lang.KeccakProof
import Prog.Proof.Pack
/-! Contracts of the sponge, of the arithmetic and of the codings. -/
namespace Threshold.KCode
open Threshold.Lang Threshold.Kem Threshold.Lang.Kp Threshold.Code
open Sig.Encode (simpleBitPack simpleBitUnpack)
variable (O : Oracle)

theorem bnd_of_bytes {a : Vec} (h : IsBytes a.toList) : Bnd a 256 := by
  have := Bnd.toArray (l := a.toList) (by decide) h
  simpa using this
theorem sha_eq {r d : Nat} (hr : 0 < r) (hd : 0 < d ∧ d < 128) (n : Nat) (M : Bytes) :
    sha r d n M = (List.range n).map fun i => Keccak.byte (Nat.repeat Keccak.f (i / r + 1)
      (Keccak.close r d (Keccak.feed r (zeros 25, 0) M))) (i % r) := by
  refine List.map_congr_left fun p _ => ?_
  unfold Keccak.sponge; simp only
  rw [Keccak.absorb_pad hr hd, Keccak.repeat_succ']; rfl

theorem kem_sha.spec (r d : Nat) (y a b : Vec) (hr : 0 < r ∧ r ≤ 200) (hd : d = 6 ∨ d = 31) (hy : y.size < 2 ^ 64) :
    kem_sha.Does O [r, d] [y, a, b] fun _ out => (out 0).toList = sha r d y.size (a.toList ++ b.toList) ∧ Bnd (out 0) 256 := by
  have pos : ∀ (s : Keccak.State × Nat) (m : Bytes), s.2 < r → (Keccak.feed r s m).2 < r := fun s m h => by
    rw [Keccak.feed_pos s m h]; exact Nat.mod_lt _ hr.1
  vc_start
  vc_call sponge_absorb_does size_zeros hr.1 hr.2
  have p1 := pos (zeros 25, 0) a.toList hr.1
  rw [← h_sponge_absorb] at p1
  vc_call sponge_absorb_does sz_st p1 hr.2
  have p2 := pos _ b.toList p1
  rw [← h_sponge_absorb] at p2
  vc_call sponge_squeeze_does sz_st p2 hr.2 hy
  vc
  have e : out.toList = sha r d y.size (a.toList ++ b.toList) := by
    rw [h_sponge_squeeze, h_sponge_absorb, h_sponge_absorb_0, ← Keccak.feed_append,
      sha_eq hr.1 (by rcases hd with rfl | rfl <;> decide)]
  exact ⟨e, bnd_of_bytes (e ▸ sha_bytes _ _ _ _)⟩

theorem kem_csub.spec (x : Nat) (h : x < 6658) : kem_csub.Does O [x] [] fun r _ => r = x % 3329 := by
  vc_start; vc
  by_cases c : x < 3329
  · have : t = x + 4294963967 := by omega
    rw [show t / 2 ^ 16 = 65535 by omega, show 65535 &&& 3329 = 3329 by decide]; omega
  · have : t = x - 3329 := by omega
    rw [show t / 2 ^ 16 = 0 by omega, Nat.zero_and]; omega
theorem kem_red.spec (p : Nat) (h : p < 2 ^ 32) : kem_red.Does O [p] [] fun r _ => r = p % 3329 := by
  vc_start; vc
  all_goals omega
theorem add_does (a b : Vec) (sa : a.size = 256) (sb : b.size = 256) (ha : Bnd a 3329) (hb : Bnd b 3329) :
    kem_add.Does O [] [a, b] fun _ out => out 0 = add a b := by
  vc_start
  vc_for Fill a a₀ (fun j => (rd a₀ j + rd b j) % 3329) j
  · exact Fill.start
  · have := ha j; have := hb j; have e := inv.here
    vc; exact inv.wr (by omega) (by rw [h_kem_csub, e])
  · vc; exact eq_poly sz_a fun j hj => by rw [inv.on hj, get_eq, get_eq]
theorem sub_does (a b : Vec) (sa : a.size = 256) (sb : b.size = 256) (ha : Bnd a 3329) (hb : Bnd b 3329) :
    kem_sub.Does O [] [a, b] fun _ out => out 0 = sub a b := by
  vc_start
  vc_for Fill a a₀ (fun j => (rd a₀ j + 3328 * rd b j) % 3329) j
  · exact Fill.start
  · have := ha j; have := hb j; have e := inv.here
    vc; exact inv.wr (by omega) (by rw [h_kem_csub, e]; omega)
  · vc; exact eq_poly sz_a fun j hj => by rw [inv.on hj, get_eq, get_eq]; rfl

theorem noise_does (b : Nat) (a s : Vec) (sa : a.size = 256) (ss : s.size = 32) (hb : b < 256) :
    kem_noise.Does O [b] [a, s] fun _ out => out 0 = noise s.toList b := by
  vc_start
  vc
  have e : t.toList = PRF s.toList b := by
    rw [h_kem_sha.1, size_zeros]; rfl
  have u := h_unpack
  vc_for Fill a a₀ (fun j => (rd a₀ j % 2 + rd a₀ j / 2 % 2 + 3328 * (rd a₀ j / 4 % 2 + rd a₀ j / 8)) % 3329) j
  · exact Fill.start
  · have b4 := u.2 j; have e := inv.here
    have k : ∀ x, x < 16 → (x % 2 ^ 1 + x / 2 ^ 1 % 2 ^ 1 + 3329 - x / 2 ^ 2 % 2 ^ 1 - x / 2 ^ 3) % 3329 =
        (x % 2 + x / 2 % 2 + 3328 * (x / 4 % 2 + x / 8)) % 3329 := by decide
    vc; exact inv.wr (by omega) (by rw [h_kem_csub, hx, e]; exact k _ b4)
  · vc; exact eq_poly sz_a fun j hj => by rw [inv.on hj, u.1.2 j (by omega), e, Spec.unpack_bits]; rfl

theorem comp_div (x d : Nat) (hx : x < 3329) (hd : d = 1 ∨ d = 4 ∨ d = 10) :
    (x * 2 ^ d + 1664) * 20642679 / 2 ^ 36 = (2 ^ (d + 1) * x + 3329) / (2 * 3329) := by
  rcases hd with rfl | rfl | rfl <;> omega
theorem kem_compress.spec (d : Nat) (o a : Vec) (sa : a.size = 256) (so : o.size = 32 * d) (hd : d = 1 ∨ d = 4 ∨ d = 10)
    (ha : Bnd a 3329) : kem_compress.Does O [d] [o, a] fun _ out => (out 0).toList = compress d a := by
  have p : 0 < 2 ^ d ∧ 2 ^ d ≤ 1024 := by rcases hd with rfl | rfl | rfl <;> decide
  vc_start
  vc_for Fill a a₀ (fun j => (2 ^ (d + 1) * rd a₀ j + 3329) / (2 * 3329) % 2 ^ d) j
  · exact Fill.start
  · have b := ha j; have e := inv.here
    have m : rd a j * 2 ^ d ≤ 3328 * 1024 := Nat.mul_le_mul (by omega) p.2
    have m' : ∀ x, x &&& 2 ^ d - 1 = x % 2 ^ d := fun x => Nat.and_two_pow_sub_one_eq_mod ..
    have l := fun x => Nat.mod_lt x p.1
    vc
    refine inv.wr (by omega) ?_
    rw [← comp_div _ _ b hd, hm, ht, e]
    first | rfl | exact m' _ | (simp only [Nat.one_mul]; exact m' _)
  · have I := inv.is sz_a
    have B : Bnd a (2 ^ d) := I.bnd p.1 fun k _ => Nat.mod_lt _ p.1
    have z : 8 * o.size = d * a.size := by rw [so, sz_a]; omega
    vc
    rw [h_pack, sz_a, compress, bitPack_eq]
    exact Pm.pack_congr fun i hi => by rw [I.2 i hi, get_eq]; rfl
theorem decompress_does (d : Nat) (a o : Vec) (sa : a.size = 256) (so : o.size = 32 * d) (hd : d = 1 ∨ d = 4 ∨ d = 10)
    (ho : Bnd o 256) : kem_decompress.Does O [d] [a, o] fun _ out => out 0 = decompress d o.toList := by
  have p : 0 < 2 ^ d ∧ 2 ^ d ≤ 1024 := by rcases hd with rfl | rfl | rfl <;> decide
  have z : 8 * o.size = d * a.size := by rw [so, sa]; omega
  vc_start
  vc
  have u := h_unpack
  vc_for Fill a a₀ (fun j => (6658 * rd a₀ j + 2 ^ d) / 2 ^ (d + 1)) j
  · exact Fill.start
  · have b := u.2 j; have e := inv.here
    vc
    exact inv.wr (by omega) (by rw [e])
  · vc
    refine eq_poly sz_a fun j hj => ?_
    have b := u.2 j
    have v := u.1.2 j (by omega)
    rw [inv.on hj, bitUnpack_eq, ← v]
    show _ = (6658 * _ + 2 ^ d) / 2 ^ (d + 1) % 3329
    rcases hd with rfl | rfl | rfl <;> omega
end Threshold.KCode
