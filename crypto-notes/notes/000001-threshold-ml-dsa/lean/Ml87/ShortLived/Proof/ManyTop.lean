import Ml87.ShortLived.Proof.ManyEmbedSim
import Ml87.ShortLived.Proof.ManyCounts
import Ml87.ShortLived.Proof.EnvReal
import Ml87.Common.Hops.Main
-- A copy of `ShortLived.Proof.ManyTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The bound for many signers, from the steps -/
noncomputable section
namespace ShortLived.Many.Plan
open Common ShortLived ShortLived.Many Classical Finset Function

theorem leaves_serve_fst {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop}
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R β) (hp : Leaves P p) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw d f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact ShortLived.Steps.leaves_seq' (h x s) fun r => ih r.1 (hp r.1) r.2

/-- A chain of steps `P (j + 1) ≤ c j + f P j` from `U` down to `0`. -/
theorem chain (f : ℝ) (hf : 0 ≤ f) (P c : ℕ → ℝ) : ∀ U : ℕ, (∀ j < U, P (j + 1) ≤ c j + f * P j) →
    P U ≤ ∑ j ∈ Finset.range U, f ^ (U - 1 - j) * c j + f ^ U * P 0
  | 0, _ => by simp
  | U + 1, h => by
    have ih := chain f hf P c U fun j hj => h j (by omega)
    have e : ∑ j ∈ Finset.range U, f ^ (U + 1 - 1 - j) * c j = f * ∑ j ∈ Finset.range U, f ^ (U - 1 - j) * c j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show U + 1 - 1 - j = (U - 1 - j) + 1 by have := Finset.mem_range.1 hj; omega]; ring
    rw [Finset.sum_range_succ, e, show U + 1 - 1 - U = 0 by omega]
    calc P (U + 1) ≤ c U + f * P U := h U (by omega)
      _ ≤ c U + f * (∑ j ∈ Finset.range U, f ^ (U - 1 - j) * c j + f ^ U * P 0) := by gcongr
      _ = _ := by ring

theorem stepFactor_nonneg {S : Signer} {W : Widths} {eS μ : ℝ} (fit : S.Fit W eS μ) : 0 ≤ stepFactor S eS := by
  have d0 := Common.Gauss.delta_nonneg 2
  have d1 : Common.Gauss.delta 2 < 1 := Common.Gauss.delta_lt_one (by norm_num)
  have e0 : 0 ≤ eS := fit.widths.1
  have : 0 < 1 - Common.Gauss.delta 2 := by linarith
  unfold stepFactor preFactor chi
  positivity

/-- **Many signers**, from the step of `Env` and the steps of the plan. -/
theorem bound_of (hR : Env.RealToIdeal) (hS : Starts) (hE : Embeds) (hC : Counts) (hEnd : Ends) : Many.Bound := by
  intro S W σ0 eS μ U fit split 𝒜 q w hq hw
  have hμ : 0 ≤ μ := fit.mass_nonneg
  have hf := stepFactor_nonneg fit
  have step : ∀ j < U, Pr (hyb S W U (j + 1) 𝒜) ≤
      (S.cap * (2 * calls S U q w + 4 * S.cap + 4) * μ + preFactor S eS * mlweG σ0 (toKeyG W σ0 U j 𝒜)) +
        stepFactor S eS * Pr (hyb S W U j 𝒜) := by
    intro j hj
    obtain ⟨e1, e2, e3⟩ := hE S W σ0 U j 𝒜 hj
    obtain ⟨c1, c2⟩ := hC S W U j q w 𝒜 hq hw
    have r := hR S W σ0 eS μ fit split (Told S) (test S j) (embed S W U j 𝒜) (q + U * (6 * S.cap + 2)) (8 * w + 4) c1
      (fun a => by
        unfold embed
        exact ShortLived.Steps.leaves_seq (leaves_serve_fst _ _ (hw a) _) fun r hr => fun t ss => c2 _ t ss hr)
    rw [e1, ← e3, ← e2]
    refine r.trans ?_
    have hcap : (0 : ℝ) ≤ S.cap := Nat.cast_nonneg _
    have key : (2 * ((q + U * (6 * S.cap + 2) : ℕ) : ℝ) + 4 * S.cap + ((8 * w + 4 : ℕ) : ℝ) + 4) ≤
        2 * (calls S U q w : ℝ) + 4 * S.cap + 4 := by
      simp only [calls]; push_cast; nlinarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key hcap) hμ
    push_cast at this ⊢
    linarith
  rw [hS S W U 𝒜]
  refine (chain _ hf (fun j => Pr (hyb S W U j 𝒜)) _ U step).trans ?_
  unfold side
  have e := hEnd S W U q w 𝒜 hq hw
  have := mul_le_mul_of_nonneg_left e (pow_nonneg hf U)
  linarith

/-- The bound, from the end alone. -/
theorem bound_of_ends (hEnd : Ends) : Many.Bound := bound_of Env.realToIdeal starts embeds counts hEnd

/-- The bound under the rules on oracles, from the end in the same form. -/
theorem boundRules_of (hEnd : ∀ (S : Signer) W U (𝒜 : Adversary S) (v : Rules), v.Bounds Move.isHash 𝒜 →
    Pr (hyb S W U 0 𝒜) ≤ World.rom.stmsis87 (toSisMany W U 𝒜) + U * Ladder.World.plantLoss World.rom + U ^ 2 / 2 ^ 15357 +
      v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512) + max 0 (v.search 1 (5 * U * S.cap + 2) (U / 2 ^ 512))) :
    Many.BoundRules := by
  intro S W σ0 eS μ U fit split 𝒜 w v hw hv
  have hf := stepFactor_nonneg fit
  have step : ∀ j < U, Pr (hyb S W U (j + 1) 𝒜) ≤
      (S.cap * (U * S.cap) * μ + v.set 1 (5 * U * S.cap + 4 * S.cap + 8 * w + 8) S.cap (S.cap * μ) +
        preFactor S eS * mlweG σ0 (toKeyG W σ0 U j 𝒜)) + stepFactor S eS * Pr (hyb S W U j 𝒜) := by
    intro j hj
    obtain ⟨e1, e2, e3⟩ := embeds S W σ0 U j 𝒜 hj
    have r := Env.realToIdealRules S W σ0 eS μ fit split (Told S) (test S j) (embed S W U j 𝒜) (U * S.cap) (8 * w + 4) _
      (fun a => ((embed_calls (q := 0) marks_write 𝒜 (.inl rfl)).mono (by nlinarith)).law)
      (fun a => ShortLived.Steps.leaves_seq (leaves_serve_fst _ _ (hw a) _) fun r hr t ss => calls_test _ t ss hr)
      (embed_rules Hop.rulesPass 𝒜 v hv)
    rw [e1, ← e3, ← e2]
    refine r.trans (le_of_eq ?_)
    simp only [Rules.under, id]
    rw [show 4 * S.cap + (8 * w + 4) + 4 + 1 * (5 * U * S.cap) = 5 * U * S.cap + 4 * S.cap + 8 * w + 8 by omega]
    push_cast; rfl
  rw [starts S W U 𝒜]
  refine (chain _ hf (fun j => Pr (hyb S W U j 𝒜)) _ U step).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hEnd S W U 𝒜 v hv) (pow_nonneg hf U)) _
end ShortLived.Many.Plan
