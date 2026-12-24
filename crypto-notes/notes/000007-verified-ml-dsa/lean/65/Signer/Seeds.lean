import Signer.WrapJudge
import Signer.Masks
/-! From the specification on streams to single attempts: tables for ExpandA and SampleInBall, and hidden seeds. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Spec
open Problems (Y Env Rho tOf)
variable {G : Reg XQ Y}

namespace Sd
theorem enc_inj (p p' : Nm) (e : p.enc = p'.enc) : p = p' := by
  obtain ⟨a, b⟩ := List.append_inj e (by simp only [Problems.PF.bytesOf_length])
  exact Prod.ext (by rw [← Orc.bytes_decode p.1, a, Orc.bytes_decode]) (bytes_inj b)
theorem enc_long (p : Nm) : 96 ≤ p.enc.length := by simp only [Nm.enc, List.length_append, Problems.PF.bytesOf_length]; decide
theorem envLaw_mass : Problems.envLaw.mass = 1 :=
  Problems.PF.mass_bind Problems.PF.xaLaw_mass fun _ => (Problems.PF.mass_map _ _).trans Problems.PF.unifT_mass
theorem full_uY : Full uY := ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
theorem fresh_le (E : Env) (pad : Orc.Pad) (ρ : Rho) (strong : Bool) (A : AdvQ G) :
    (iid (Orc.octets 512) 11).E (fun ss => val uY [] (served preU mskU
      (signer E pad ρ (secret ss) strong A (ss.map pattern) (Short (ss.map Fips.halves))))) ≤
      Problems.keyLaw.E fun s => val uY [] (realGame E (E.xa ρ) s strong (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A)) := by
  have a : ∀ s (ss : List Bytes), ¬ Short (ss.map Fips.halves) → signer E pad ρ s strong A (ss.map pattern) (Short (ss.map Fips.halves)) =
      signer E pad ρ s strong A (ss.map pattern) False := fun s ss c => by rw [eq_false c]
  refine Rat.le_trans (Dist.E_mono _ (g := fun ss => if Short (ss.map Fips.halves) then 0 else
    val uY [] (served preU mskU (signer E pad ρ (secret ss) strong A (ss.map pattern) False))) fun ss => ?_) ?_
  · split
    · next c =>
      rw [eq_true c]
      have := Quant.val_le (a := 0) (κ := 0) full_uY Rat.le_refl (T' := (.ret false : QP G XQ Y Bool))
        (T := served preU mskU (signer E pad ρ (secret ss) strong A (ss.map pattern) True)) fun h => by
        rw [Rat.zero_mul, Rat.add_zero]; exact short_nil E pad ρ (secret ss) preU mskU h strong A (ss.map pattern) G.v0
      rwa [Rat.zero_mul, Rat.add_zero] at this
    · next c => exact le_of_eq' (by rw [a _ _ c])
  · rw [law_secret fun s pats => val uY [] (served preU mskU (signer E pad ρ s strong A pats False))]
    refine Dist.E_mono _ fun s => ?_
    have := Quant.val_le (a := 1) (κ := 0) full_uY zero_le_one' (T := .coin (iid (Orc.octets 512) 11) fun ss =>
      served preU mskU (signer E pad ρ s strong A (ss.map pattern) (Short (ss.map Fips.halves))))
      (T' := realGame E (E.xa ρ) s strong (lowered E pad (keyAt E ρ s) A)) fun h => by
        rw [Rat.one_mul, Rat.add_zero]; exact ideal_le E pad ρ s h strong A G.v0
    rw [Rat.one_mul, Rat.add_zero, val_coin] at this
    refine Rat.le_trans (Dist.E_mono _ fun ss => ?_) this
    split
    · exact val_nonneg ..
    · next c => exact le_of_eq' (by rw [a _ _ c])
theorem seeds_sum {v a b x y c₁ c₂ c n e η p p' : Rat} (he : 0 < e) (hη : 0 < η) (hn : 0 ≤ n) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (h1 : c₁ ≤ c) (h2 : c₂ ≤ c) (hx : x ≤ y) (h : v ≤ a + (1 + e) * (c₁ * p + b + (1 + η) * (c₂ * n * p' + x))) :
    v ≤ a + (1 + e) * (c * p + b + (1 + η) * (c * n * p' + y)) := by
  have u := Rat.mul_le_mul_of_nonneg_right h1 hp
  have w := Rat.mul_le_mul_of_nonneg_right h2 (Rat.mul_nonneg hn hp')
  have z := Rat.mul_le_mul_of_nonneg_left (show c₂ * n * p' + x ≤ c * n * p' + y by grind) (show 0 ≤ 1 + η by grind)
  have t := Rat.mul_le_mul_of_nonneg_left (show c₁ * p + b + (1 + η) * (c₂ * n * p' + x) ≤ c * p + b + (1 + η) * (c * n * p' + y) by grind)
    (show 0 ≤ 1 + e by grind)
  grind

end Sd
open Sd
/-- q classical queries, s calls in superposition, n signing calls. -/
theorem seeds_le (strong : Bool) (A : AdvQ G) (hP : Quant.Plain A) {q s n : Nat} (hq : A.Budget Cmd.isXof 0 q)
    (hs : A.Budget (fun _ => 0) 1 s) (hn : A.Budget Cmd.isSign 0 n) {e η : Rat} (he : 0 < e) (hη : 0 < η) :
    let c : Rat := (q + 2 ^ 16 * (n + 1) : Nat)
    val uY [] (gameMu strong A) ≤ 1 / 2 ^ 279 + (1 + e⁻¹) * (4 * s ^ 2 / 2 ^ 256) + (1 + e) * (c / 2 ^ 256 + (n + 1) ^ 2 / 2 ^ 512 +
      (1 + η⁻¹) * (4 * s ^ 2 * (n + 1) / 2 ^ 512) + (1 + η) * (c * (n + 1) / 2 ^ 512 +
        overKeys fun E pad ρ s => val uY [] (realGame E (E.xa ρ) s strong (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A)))) := by
  intro c
  have key : ∀ E pad, val uY [] (seeded Nm.enc fun ρ ss => signer E pad ρ (secret ss) strong A (ss.map pattern)
      (Short (ss.map Fips.halves))) ≤ (1 + e⁻¹) * (4 * s ^ 2 / 2 ^ 256) + (1 + e) * (c / 2 ^ 256 + (n + 1) ^ 2 / 2 ^ 512 +
      (1 + η⁻¹) * (4 * s ^ 2 * (n + 1) / 2 ^ 512) + (1 + η) * (c * (n + 1) / 2 ^ 512 + (Problems.unifT Rho).E fun ρ =>
        Problems.keyLaw.E fun s => val uY [] (realGame E (E.xa ρ) s strong (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A)))) := fun E pad => by
    have m := masks_le Nm.enc enc_inj enc_long
      (fun ρ ss => signer E pad ρ (secret ss) strong A (ss.map pattern) (Short (ss.map Fips.halves)))
      (q := q + 1025 * n + 3) (s := s) (n := n) (m := 1024 * n)
      (fun ρ ss => budget_signer E pad ρ _ (a := 1) (b := 0) (d := 0) (q := 0) (fun _ => rfl) (fun _ => rfl) rfl strong
        (Quant.budget_le (fun _ => by omega) (by omega) (hq.add (hn.scale 1025))) _ _)
      (fun ρ ss => budget_signer E pad ρ _ (a := 0) (b := 0) (d := 0) (q := 0) (fun _ => rfl) (fun _ => rfl) rfl strong
        (Quant.budget_le (fun _ => by omega) (by omega) hs) _ _)
      (fun ρ ss => budget_signer E pad ρ _ (a := 0) (b := 1) (d := 0) (q := 0) (fun _ => rfl) (fun _ => rfl) rfl strong
        (Quant.budget_le (fun _ => by omega) (by omega) hn) _ _)
      (fun ρ ss => budget_signer E pad ρ _ (a := 0) (b := 0) (d := 1) (q := 0) (fun _ => rfl) (fun _ => rfl) rfl strong
        (Quant.budget_le (fun _ => by omega) (by omega) (hn.scale 1024)) _ _) he hη
    have n0 : (0 : Rat) ≤ n + 1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
    rw [Rat.div_def c, Rat.div_def (c * _), Rat.add_assoc (c * _)]
    rw [Rat.div_def (((q + 1025 * n + 3 + 50 * (1024 * n) : Nat) : Rat)), Rat.div_def (((q + 1025 * n + 3 : Nat) : Rat) * _),
      Rat.add_assoc (((q + 1025 * n + 3 + 50 * (1024 * n) : Nat) : Rat) * _)] at m
    exact seeds_sum he hη n0 (by decide +kernel) (by decide +kernel) (Rat.natCast_le_natCast.2 (by omega))
      (Rat.natCast_le_natCast.2 (by omega)) (Dist.E_mono _ fun ρ => fresh_le E pad ρ strong A) m
  refine Rat.le_trans (land_val _ _ fun E pad hE hp h => real_le_seeded hE hp h strong A hP G.v0) ?_
  refine Rat.le_trans (Rat.add_le_add_right.2 (Dist.E_mono _ fun E => Dist.E_mono _ (key E))) (le_of_eq' ?_)
  simp only [overKeys, Dist.E_add, Dist.E_mul_left, Problems.PF.E_one Orc.padLaw_mass, Problems.PF.E_one envLaw_mass]
  grind
end MlDsa.Signer
