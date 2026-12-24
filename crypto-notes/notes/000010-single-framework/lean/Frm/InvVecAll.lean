import Frm.InvVec
import Frm.InvVecData
import Frm.VecSha
namespace Frm.Vec
open Skel Lean.Grind Arith Frm.Inv
open Standards.Sp800186 (P256)

def ecdsaTest (Q : Nat × Nat) (m : Bytes) (σ : Nat) : Bool :=
  let r := res P256.n (σ / 2 ^ 256); let s := res P256.n (σ % 2 ^ 256); let w := res P256.n (inv P256.n (s : Fin _).val)
  let a := res P256.n (sha256 m) * w; let b := r * w; let R := (a * 1 + b * 0, a * 0 + b * 1)
  if σ / 2 ^ 256 < P256.n ∧ σ % 2 ^ 256 < P256.n then
    decide (((0, 1) : Zp P256.n × Zp P256.n) ≠ (0, 0) ∧ r ≠ 0 ∧ s ≠ 0 ∧ R ≠ (0, 0) ∧ absAt Q R = r) else false
theorem ecdsa_gives {l : Tests} (h : (l.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true) :
    ∀ g ∈ l, ∀ t ∈ g.2, Gives sha256 (ecdsaBytes g.1 t.2.2.1 t.2.2.2) t.2.1 := fun g hg t ht => by
  rw [← beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 h g hg) t ht)]
  unfold ecdsaBytes ecdsaTest; dsimp only; split
  · rw [ecdsaVf, gives_ask, gives_ret]; refine decide_eq_decide.2 ?_; rw [EcdsaOk, inv_res]; rfl
  · exact gives_ret.2 rfl
theorem wyc1_ok : (wyc1.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc2_ok : (wyc2.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc3_ok : (wyc3.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc4_ok : (wyc4.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc5_ok : (wyc5.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc6_ok : (wyc6.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc7_ok : (wyc7.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc8_ok : (wyc8.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc9_ok : (wyc9.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc10_ok : (wyc10.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc11_ok : (wyc11.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc12_ok : (wyc12.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc13_ok : (wyc13.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc14_ok : (wyc14.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc15_ok : (wyc15.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc16_ok : (wyc16.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
theorem wyc17_ok : (wyc17.all fun g => g.2.all fun t => ecdsaTest g.1 t.2.2.1 t.2.2.2 == t.2.1) = true := by
  unfold ecdsaTest absAt; rw [p256_mul, sha256_eq]; decide +kernel
/-- **Wycheproof, ECDSA on P-256 with SHA-256.** The 173 valid signatures are accepted and the 68 others refused, 44 of them
for r or s not below n. -/
theorem wycheproof_ecdsa : (∀ g ∈ wycheproof, ∀ t ∈ g.2, Gives sha256 (ecdsaBytes g.1 t.2.2.1 t.2.2.2) t.2.1) ∧
    (wycheproof.flatMap (·.2)).countP (·.2.1) = 173 ∧ (wycheproof.flatMap (·.2)).countP (!·.2.1) = 68 ∧
    (wycheproof.flatMap (·.2)).countP (fun t => ¬ (t.2.2.2 / 2 ^ 256 < P256.n ∧ t.2.2.2 % 2 ^ 256 < P256.n)) = 44 :=
  ⟨ecdsa_gives (by simp only [wycheproof, List.all_append, wyc1_ok, wyc2_ok, wyc3_ok, wyc4_ok, wyc5_ok, wyc6_ok, wyc7_ok, wyc8_ok, wyc9_ok, wyc10_ok, wyc11_ok, wyc12_ok, wyc13_ok, wyc14_ok, wyc15_ok, wyc16_ok, wyc17_ok, Bool.and_self]), by decide +kernel⟩

/-- The key x = −h / r, for which the point of the verifier is at infinity. -/
def keyAt (m : Bytes) (σ : Nat) : Zp P256.n := -(res P256.n (sha256 m) * (res P256.n (σ / 2 ^ 256))⁻¹)
/-- **The five tests whose point is at infinity.** Their key is known, so the group can be Zp n. The verifier refuses them for each
conv, whatever abscissa it gives to the point at infinity. -/
theorem wycheproof_infinity : (∀ g ∈ wycheproof, ∀ t ∈ g.2, t.1 ∈ [169, 205, 208, 222, 223] →
      (P256.mul (keyAt t.2.2.1 t.2.2.2 : Fin _).val (some P256.G)).val = some g.1 ∧ ∀ conv, Gives sha256 (ecdsaVf (Pt := Unit) (Sp := Unit) 1 conv id
        (res P256.n) (.key (keyAt t.2.2.1 t.2.2.2)) t.2.2.1 (res P256.n (t.2.2.2 / 2 ^ 256), res P256.n (t.2.2.2 % 2 ^ 256))) false) ∧
    (wycheproof.flatMap (·.2)).countP (·.1 ∈ [169, 205, 208, 222, 223]) = 5 := by
  have a : ∀ g ∈ wycheproof, ∀ t ∈ g.2, t.1 ∈ [169, 205, 208, 222, 223] →
      (P256.mul (keyAt t.2.2.1 t.2.2.2 : Fin _).val (some P256.G)).val = some g.1 ∧
        res P256.n (sha256 t.2.2.1) + res P256.n (t.2.2.2 / 2 ^ 256) * keyAt t.2.2.1 t.2.2.2 = 0 := by
    simp only [keyAt, inv_res, p256_mul, sha256_eq]; decide +kernel
  refine ⟨fun g hg t ht h => ⟨(a g hg t ht h).1, fun conv => ?_⟩, by decide +kernel⟩
  rw [ecdsaVf, gives_ask, gives_test]
  refine ⟨fun c => absurd ?_ c.2.2.2.1, nofun⟩
  have := (a g hg t ht h).2
  show res P256.n (sha256 t.2.2.1) * _ * 1 + _ * _ * _ = 0
  grind

end Frm.Vec
