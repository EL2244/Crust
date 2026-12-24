import OnProgram.Tests
/-! One product for c s₁ and c s₂. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

/-- s₁ + 2048 s₂, and the last polynomial of s₂. -/
def jointOf (s : Nat → Int) (n : Nat) : Int := if n < 1792 then s n + 2048 * s (1792 + n) else s (1792 + n)
theorem times_2048 (a : Rq) (j : Nat) : coef (a * 2048) j = coef a j * 2048 % 8380417 := by
  have e : (a * 2048).coeff j = a.coeff j * 2048 := by
    rw [Sig.NP.coeff, Lean.Grind.CommSemiring.mul_comm _ (2048 : Rq), Sig.NP.ofNat_eq, Sig.NP.C_mul_f,
      Lean.Grind.CommSemiring.mul_comm (2048 : Sig.Fq)]; rfl
  rw [coef, coef, e, Sig.ZP.val_mul]; rfl
theorem joint_low (s : Nat → Int) {i : Nat} (hi : i < 7) : polysQ (jointOf s) i = polysQ s i + polysQ s (7 + i) * 2048 := by
  rw [← Sig.Polys.ofInts_coef (polysQ s i + _)]
  refine Sig.Polys.ofInts_congr fun j hj => ?_
  rw [Sig.Polys.coef_add, times_2048, polysQ, polysQ, Sig.Polys.coef_ofInts _ hj, Sig.Polys.coef_ofInts _ hj, jointOf,
    if_pos (by omega), show 256 * (7 + i) + j = 1792 + (256 * i + j) by omega]
  omega
theorem joint_last (s : Nat → Int) : polysQ (jointOf s) 7 = polysQ s 14 :=
  Sig.Polys.ofInts_congr fun j _ => by rw [jointOf, if_neg (by omega), show 1792 + (256 * 7 + j) = 256 * 14 + j by omega]
theorem product_small (ct : Bytes) {s : Nat → Int} (hs : ∀ n, -11 ≤ s n ∧ s n ≤ 11) (i j : Nat) :
    ∃ x : Int, -660 ≤ x ∧ x ≤ 660 ∧ coef (toq (sib O ct) * polysQ s i) j = x % 8380417 := by
  obtain ⟨h1, h2, -⟩ := Sig.sampleInBall_challenge (fun t => ((stream O .shake256 ct 384).getD (t / 8) 0).testBit (t % 8))
    ((stream O .shake256 ct 384).drop 8)
  rw [← show sib O ct = Sig.sampleInBall _ _ from rfl] at h1
  have b := Sig.challenge_mul_abs_le (s := Problems.polys s i) (b := 11) h1
    (fun k hk => by rw [Problems.polys, Sig.NP.coeff_ofCoeffs _ hk]; exact hs _) j
  have m : toq (sib O ct * Problems.polys s i) = toq (sib O ct) * toq (Problems.polys s i) := (Sig.NP.isHom_map Sig.NP.isHom_intCast).map_mul _ _
  exact ⟨(sib O ct * Problems.polys s i).coeff j, by omega, by omega, by rw [← Problems.toq_polys, ← m, Sig.Polys.coef_toq]⟩
theorem unpack_shift {c m k : Nat} (b : Bytes) (o i : Nat) (h : 8 * m = k * c) : Spec.unpack c b (o + m) i = Spec.unpack c b o (k + i) := by
  rw [Spec.unpack, Spec.unpack, Sig.Encode.simpleBitUnpack, Sig.Encode.simpleBitUnpack, bits_drop, bits_drop, List.drop_drop,
    List.drop_drop, Nat.mul_add, Nat.add_mul, h, Nat.add_assoc]
theorem unpacked_small (x : Bytes) (o n : Nat) : -11 ≤ unpacked 3 2 x o n ∧ unpacked 3 2 x o n ≤ 11 := by
  have : Spec.unpack 3 x o n < 2 ^ 3 := Pm.unpack_lt ..
  rw [unpacked_eq]; omega
/-- The low eleven bits of v hold 1024 + c s₁. -/
def Low (v : Vec) (g : Nat → Rq) : Prop := v.size = 1792 ∧ ∀ n, n < 1792 → ((rd v n % 2048 : Nat) - 1024 - flat g n) % 8380417 = 0
theorem decode (ct : Bytes) {s : Nat → Int} (hs : ∀ n, -11 ≤ s n ∧ s n ≤ 11) {n x : Nat} (hn : n < 1792)
    (h : x = ((flat (fun i => toq (sib O ct) * polysQ (jointOf s) i) n).toNat + 2098176) % 8380417) :
    x / 2048 ≤ 1684 ∧ ((x % 2048 : Nat) - 1024 - flat (fun i => toq (sib O ct) * polysQ s i) n) % 8380417 = 0 ∧
      ((x / 2048 : Nat) - 1024 - flat (fun i => toq (sib O ct) * polysQ s (7 + i)) n) % 8380417 = 0 := by
  obtain ⟨a, a1, a2, a3⟩ := product_small O ct hs (n / 256) (n % 256)
  obtain ⟨b, b1, b2, b3⟩ := product_small O ct hs (7 + n / 256) (n % 256)
  simp only [flat] at h ⊢
  rw [joint_low s (by omega), Lean.Grind.Semiring.left_distrib, ← Lean.Grind.Semiring.mul_assoc, Sig.Polys.coef_add, times_2048,
    a3, b3] at h
  rw [a3, b3]
  have : (x : Int) = a + 1024 + 2048 * (b + 1024) := by omega
  clear h
  omega

attribute [local irreducible] stream sib toq polysQ jointOf unpacked
theorem joint.spec (a b : Vec) (sa : a.size = 1792) (sb : b.size = 1792) (ba : Bnd a (2 ^ 3)) (bb : Bnd b (2 ^ 3)) :
    joint.Does O [] [a, b] fun _ out => Is (out 0) 1792 fun i => 8384515 - rd b i - rd a i * 2048 := by
  vc_start
  vc_for Fill a a₀ (fun i => 8384515 - rd b i - rd a₀ i * 2048) i
  · exact Fill.start
  · have e := inv.here
    have := ba i; have := bb i
    vc
    exact inv.wr (by omega) (by show _ = _ - _; omega)
  · vc; exact inv.is (by omega)
theorem lift11.spec (a : Vec) (sa : a.size = 1792) (ba : Bnd a 8380417) :
    lift11.Does O [] [a] fun _ out => Is (out 0) 1792 fun i => rd a i + 2098176 := by
  vc_start
  vc_for Fill a a₀ (fun i => rd a₀ i + 2098176) i
  · exact Fill.start
  · have e := inv.here
    have := ba i
    vc
    exact inv.wr (by omega) (by rw [e])
  · vc; exact inv.is (by omega)
theorem low11.spec (z v : Vec) (sz : z.size = 1792) (sv : v.size = 1792) (bz : Bnd z 8380417) :
    low11.Does O [] [z, v] fun _ out => Is (out 0) 1792 fun i => 8905729 - rd z i - rd v i % 2048 := by
  vc_start
  vc_for Fill z z₀ (fun i => 8905729 - rd z₀ i - rd v i % 2048) i
  · exact Fill.start
  · have e := inv.here
    have := bz i
    vc
    exact inv.wr (by omega) (by show _ = _ - _; omega)
  · vc; exact inv.is (by omega)
theorem high11.spec (w v : Vec) (sw : w.size = 1792) (sv : v.size = 1792) (bw : Bnd w 8380417) (bv : Bnd v 8380417) :
    high11.Does O [] [w, v] fun _ out => Is (out 0) 1792 fun i => rd w i + 8381441 - rd v i / 2048 := by
  vc_start
  vc_for Fill w w₀ (fun i => rd w₀ i + 8381441 - rd v i / 2048) i
  · exact Fill.start
  · have e := inv.here
    have := bw i; have := bv i
    vc
    exact inv.wr (by omega) (by show _ = _ - _; omega)
  · vc; exact inv.is (by omega)
theorem answer_joint.spec (z v : Vec) (p g : Nat → Rq) (hz : Coefs z 7 p) (hv : Low v g) :
    answer_joint.Does O [] [z, v] fun r out => r = (failZ 0 (cent fun l => p l + g l)).or.toNat ∧
      (r = 0 → Bnd (out 0) (2 ^ 20) ∧ Is (out 0) 1792 fun n => (524288 - cent (fun l => p l + g l) n).toNat) := by
  have sz : z.size = 1792 := hz.size
  have sv := hv.1
  have bz := hz.bnd
  vc_start
  vc_step 1
  vc_call lower.spec O _ (h_low11.bnd (by decide) fun i _ => by omega)
  have k := is_mod h_low11 h_lower
  have b2 : Bnd z 8380417 := k.bnd (by decide) fun _ _ => Nat.mod_lt _ (by decide)
  vc
  refine z_done sz_z (fun n hn => (k.2 n hn).trans ?_) h_out5 _ rfl
  obtain ⟨a1, -, a3⟩ := coef_at hz (n := n) hn
  have e := hv.2 n hn
  have c : flat (fun l => p l + g l) n = (flat p n + flat g n) % 8380417 := Sig.Polys.coef_add ..
  show (_ - _ - _) % _ = _
  omega
end MlDsa.PCode
