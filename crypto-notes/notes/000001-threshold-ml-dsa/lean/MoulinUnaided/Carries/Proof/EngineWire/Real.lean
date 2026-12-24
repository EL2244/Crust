import MoulinUnaided.Carries.Proof.EngineWire.Core
import MoulinUnaided.Proof.EngineWire.Real
/-! # From the real game to ideal tags, ciphertexts and tosses -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open scoped ENNReal

variable {G : Setup} {Γ : Suite G} {F : Face G} {α β : Type} (ρ : Rules G) (L : Limits) (K : After F α)
/-- The parties' code over the later game and its oracles. -/
def opsC (s : Crs G) (x : Op F) (u : (Parties G × K.σ) × Tab K.V) : PMF (x.Ans × (Parties G × K.σ) × Tab K.V) :=
  (lawWith (ro K.ν) ((ofCoins (partiesC ρ s x u.1.1)).serve K.around u.1.2) u.2).map fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)
/-- The whole game as a program over the primitives. -/
def wholeC (A : Attacker F Γ α) : Prog (Prim Γ) (Prim.Ans Γ) Prop :=
  .draw strings fun s => .draw (lawWith (ro K.ν) K.init fun _ => none) fun y =>
    inside (opsC ρ K s) (verdict K) (wired L A (y.1.1, s)) ((⟨[], [], 0⟩, y.1.2), y.2)
variable (A : Attacker F Γ α)
theorem mid_wholeC : mean (lawWith (ro K.ν) (midGameC ρ L K A) fun _ => none) (fun r => ind r.1) =
    win gadgets (wholeC ρ L K A) (.init Γ) := by
  rw [midGameC, mean_lawWith_seq, lawWith_constants, mean_map, wholeC, win_draw]
  refine mean_congr _ fun s _ => ?_
  rw [mean_lawWith_seq, win_draw]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine win_inside (opsC ρ K s) (verdict K) gadgets (under (ro K.ν) (midC ρ s K)) (fun a b => ((a.1, b), a.2)) (fun x a b => ?_) (fun x a b => ?_) _ (fun x a b => ?_) _
    ((⟨[], [], 0⟩, y.1.2), y.2) (.init Γ)
  · simp only [under, midC, opsC, lawWith_map, PMF.map_comp]; rfl
  · simp only [under, midC, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [verdict, mean_map]
theorem open_wholeC : mean (lawWith (ro K.ν) (aside (fun _ => unif _) (openGameC ρ L K A)) fun _ => none) (fun r => ind r.1) =
    win (under (streamHost Γ) primitives) (wholeC ρ L K A) ((fun _ _ _ => default, .init _), fun _ => none) := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, openGameC, mean_lawWith_seq, lawWith_constants, mean_map, wholeC, win_draw]
  refine mean_congr _ fun s _ => ?_
  erw [mean_lawWith_seq, both_left, mean_map, win_draw]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine win_inside (opsC ρ K s) (verdict K) (under (streamHost Γ) primitives) (under (both K Γ) (belowC ρ s K))
    (fun a b => ((a.1, b.1), b.2, a.2)) (fun x a b => ?_) (fun x a b => ?_) _ (fun x a b => ?_) _
    ((⟨[], [], 0⟩, y.1.2), y.2) ((fun _ _ _ => default, .init _), fun _ => none)
  · rw [under, belowC, lawWith_map]; erw [both_left]; simp only [opsC, PMF.map_comp]; rfl
  · rw [under, belowC, lawWith_map]; erw [both_right]; simp only [under, PMF.map_comp]; rfl
  · dsimp only; rw [mean_lawWith_map]; erw [both_left]; rw [verdict, mean_map, mean_map, mean_lawWith_map]
theorem realsC (h : Tosses.Claim) : RealsC := fun G α F K ρ Γ L A n q hA => by
  have calls {o : Prim Γ → Bool} {a b c} (w : Weighs o a b c) : (wholeC ρ L K A).Calls o ((256 * a + 4 * c) * n + b * q) :=
    fun s y => calls_inside _ _ (calls_wired w L hA _) _
  have c := prims_le h (calls (o := isTest) (a := 1) (b := 0) (c := 0) fun x => by simp)
    (calls (o := isHash) (a := 0) (b := 1) (c := 0) fun x => by simp) (calls (o := isStep) (a := 0) (b := 0) (c := 1) fun x => by simp)
  rw [← open_wholeC, ← mid_wholeC] at c
  have fin (x : ℝ≥0∞) (hx : x ≠ ⊤) : x / Fintype.card Piece ≠ ⊤ := ENNReal.div_ne_top hx (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have f1 := fin (2 * (((256 * 0 + 4 * 0) * n + 1 * q + ((256 * 0 + 4 * 1) * n + 0 * q) * 130 : ℕ) : ℝ≥0∞) ^ 2) (by finiteness)
  have f2 : (((256 * 1 + 4 * 0) * n + 0 * q : ℕ) : ℝ≥0∞) * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have r := toReal_le_add (mean_ne_top _ fun _ => ind_le_one _) (ENNReal.add_ne_top.2 ⟨f2, by
    unfold Tosses.guesses; exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f1⟩, f1⟩⟩) c
  unfold Tosses.guesses at r
  rw [ENNReal.toReal_add f2 (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f1⟩, f1⟩),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f1⟩) f1, ENNReal.toReal_add f1 f1] at r
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_inv, card_cast card_piece] at r
  have d := hashed_le K (openGameC ρ L K A)
  have p (x : Prog K.Z K.V Prop) : (Env.random K.ν).Pr x = (mean (lawWith (ro K.ν) x fun _ => none) fun r => ind r.1).toReal := by
    rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure ..)
  rw [← p, ← p] at r
  have g : guesses Γ n q = 256 * n * (Fintype.card Γ.Tag : ℝ)⁻¹ + 3 * (2 * (q + 520 * n : ℝ) ^ 2 / 2 ^ 512) := by
    rw [guesses]; generalize (2 : ℝ) ^ 512 = y; ring
  rw [chanceC, costC, prfMany, g]
  push_cast at r
  rw [show (0 * n + 1 * q + (4 * n + 0 * q) * 130 : ℝ) = q + 520 * n by ring, zero_mul, add_zero] at r
  linarith
end MoulinUnaided.EngineWire
