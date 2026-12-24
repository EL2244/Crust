import Signer.CoreSplit
import Signer.HardMean
/-! From real attempts to simulated attempts, and on to the hard problems. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Spec
open Problems (Y Env Rho Mat tOf advMLWE succSTM)
variable {G : Reg XQ Y}

theorem Hop.core_num {x y z δ N m : Rat} (hδ : 0 ≤ δ) (hN : 0 ≤ N) (hm : 1 ≤ m) (a : x ≤ y + N * (δ + (1 + δ) * m / 2 ^ 1000))
    (b : y ≤ z + N * (1 / 2 ^ 6000)) : x ≤ z + N * (δ + (1 + δ) * m / 2 ^ 999) := by
  have e : ((2 : Rat) ^ 999)⁻¹ = 2 * (2 ^ 1000)⁻¹ := by decide +kernel
  have f : (1 : Rat) / 2 ^ 6000 ≤ (2 ^ 1000)⁻¹ := by decide +kernel
  have p : (0 : Rat) ≤ (2 ^ 1000)⁻¹ := by decide +kernel
  rw [Rat.div_def] at a ⊢
  rw [e]
  generalize ((2 : Rat) ^ 1000)⁻¹ = u at *
  generalize (1 : Rat) / 2 ^ 6000 = v at *
  have g : 1 ≤ (1 + δ) * m := by have := Rat.mul_nonneg hδ (Rat.le_trans zero_le_one' hm); grind
  have h1 := Rat.mul_le_mul_of_nonneg_left f hN
  have h2 := Rat.mul_le_mul_of_nonneg_left g (Rat.mul_nonneg hN p)
  grind
/-- N attempts and d queries to the oracle. -/
theorem core_le (E : Env) {A : Mat} {δ : Rat} (hδ : Spread δ A) {s : Nat → Int} (hs : Problems.Short s) (strong : Bool) (B : LowQ G)
    {N d : Nat} (hN : B.Budget Low.isReq 0 N) (hd : B.Budget Low.isXof 1 d) (hb : Quant.QAsks Low.bare B) :
    val uY [] (realGame E A s strong B) ≤ val uY [] (freeGame E A (tOf A s) B) +
      (if strong then val uY [] (shortGame E A (tOf A s) B) else 0) + N * (δ + (1 + δ) * ((N + d + 1 : Nat) : Rat) / 2 ^ 999) := by
  have a := Hop.prog_le hδ E.chal (fun y => Problems.PK.sib_challenge E _) hs B (valid E A (tOf A s) strong) hN hd
  have b := split_le E A (tOf A s) strong B hN hb
  have c : (1 : Rat) ≤ ((N + d + 1 : Nat) : Rat) := Rat.natCast_le_natCast.2 (show 1 ≤ N + d + 1 by omega)
  exact Hop.core_num hδ.nonneg Rat.natCast_nonneg c a b
/-- All of it, in the mean over keys. -/
theorem real_le (strong : Bool) (A : AdvQ G) {q n : Nat} (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isSign 0 n) :
    overKeys (fun E pad ρ s => val uY [] (realGame E (E.xa ρ) s strong (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A))) ≤
      (hardQ A).den.adv strong + ((1024 * n : Nat) : Rat) / 2 ^ 424 + ((q + 2 ^ 10 * (n + 1) : Nat) : Rat) ^ 2 / 2 ^ 540 := by
  obtain ⟨δ, hδ, hm⟩ := lattice
  exact Hop.Hard.mean_le (fun M => (hδ M).nonneg) hm strong A (N := 1024 * n) (K := 1024 * n + (q + n + 2) + 1) (by omega) (by omega)
    (by omega) fun E pad ρ s hs => core_le E (hδ _) hs strong _ (lowered_req _ _ _ hn) (lowered_xof _ _ _ hq hn) (lowered_bare ..)
end MlDsa.Signer
