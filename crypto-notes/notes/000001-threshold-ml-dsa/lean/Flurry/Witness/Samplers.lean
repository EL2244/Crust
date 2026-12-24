import Flurry.Statement.Samplers
import Common.Tools.StatDist
import Flurry.Witness.Dyadic
/-! # Samplers that meet the premise -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical
open scoped ENNReal

/-- Exact samplers meet the premise at distance 0, and then both solvers are `toKeyGrid` and `Strong.toSis`. -/
def ExactSamplers : Prop := let f : Sampler := fun _ χ => χ
  f.Near 0 ∧ (∀ (G : Setting) Γ a1 a2 (E : Event G) 𝒜 τ, toKeyBy f Γ a1 a2 E 𝒜 τ = toKeyGrid Γ a1 a2 E 𝒜 τ) ∧
    ∀ (G : Setting) w (𝒜 : Player G (Strong.Many G w)) τ, toSisBy f 𝒜 τ = Strong.toSis 𝒜 τ
theorem redraw_exact {Q α : Type} {R : Q → Type} (p : Prog Q R α) : redraw (fun _ χ => χ) p = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem exactSamplers : ExactSamplers :=
  ⟨fun _ χ => ⟨(statDist_self χ).le, le_rfl⟩, fun _ _ _ _ _ _ _ => by simp only [toKeyBy, playBy, redraw_exact]; rfl,
    fun _ _ _ _ => by funext a t; simp only [toSisBy, playBy, redraw_exact]; rfl⟩
theorem finite_near (ε : ℝ) (h : 0 < ε) (β : Type) (χ : PMF β) : ∃ χ' : PMF β, (statDist χ χ' ≤ ε ∧ χ'.support ⊆ χ.support) ∧ χ'.support.Finite := by
  obtain ⟨x₀, h₀⟩ := χ.support_nonempty
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero (f := χ) (χ.tsum_coe ▸ ENNReal.one_ne_top)).eventually
    (eventually_le_nhds (ENNReal.ofReal_pos.2 h))).exists
  refine ⟨χ.map fun x => if x ∈ F then x else x₀, ⟨?_, ?_⟩, ?_⟩
  · rw [statDist_eq_excess]
    refine ENNReal.toReal_le_of_le_ofReal h.le (le_trans ?_ hF)
    rw [show (∑' b : {x // x ∉ F}, χ b) = ∑' x, ({x | x ∉ F} : Set β).indicator χ x from tsum_subtype {x | x ∉ F} χ]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ F
    · refine (tsub_eq_zero_of_le ?_).trans_le zero_le
      rw [PMF.map_apply]
      exact le_trans (by rw [if_pos (by rw [if_pos hx])]) (ENNReal.le_tsum x)
    · rw [Set.indicator_of_mem (show x ∈ {x | x ∉ F} from hx)]; exact tsub_le_self
  · rw [PMF.support_map]; rintro _ ⟨x, hx, rfl⟩; dsimp only; split_ifs; exacts [hx, h₀]
  · rw [PMF.support_map]
    refine (F.finite_toSet.insert x₀).subset ?_
    rintro _ ⟨x, -, rfl⟩; dsimp only; split_ifs with c; exacts [.inr c, .inl rfl]
/-- At each positive distance there are samplers that run on uniform bits: each distribution is replaced by the image of `k`
uniform bits, for a `k` of its own. -/
def FiniteSamplers : Prop := ∀ ε : ℝ, 0 < ε → ∃ f : Sampler, f.Near ε ∧
  ∀ β (χ : PMF β), ∃ (k : ℕ) (g : (Fin k → Bool) → β), f β χ = PMF.map g (unif _)
theorem bits_near (ε : ℝ) (h : 0 < ε) (β : Type) (χ : PMF β) : ∃ χ' : PMF β, (statDist χ χ' ≤ ε ∧ χ'.support ⊆ χ.support) ∧
    ∃ (k : ℕ) (g : (Fin k → Bool) → β), χ' = PMF.map g (unif _) := by
  obtain ⟨χ₁, ⟨d₁, s₁⟩, fin⟩ := finite_near (ε / 2) (by linarith) β χ
  let S := fin.toFinset
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (S.card : ℝ) * 2 / ε < 2 ^ k := pow_unbounded_of_one_lt _ (by norm_num)
  obtain ⟨w, p, ws, hp, ex⟩ := dyadic_near χ₁ S (fun x hx => fin.mem_toFinset.2 hx) k
  obtain ⟨g, hg⟩ := dyadic_map S w k ws p hp
  refine ⟨p, ⟨(statDist_triangle χ χ₁ p).trans ?_, fun x hx => s₁ ?_⟩, k, g, hg.symm⟩
  · have : statDist χ₁ p ≤ ε / 2 := by
      rw [statDist_le_iff (by linarith)]
      refine ex.trans ?_
      rw [ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.ofReal_natCast,
        show ((2 : ℝ≥0∞) ^ k) = ENNReal.ofReal (2 ^ k) by rw [ENNReal.ofReal_pow (by norm_num)]; simp,
        ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_lt_iff₀ h] at hk; nlinarith
    linarith
  · have : p x ≠ 0 := hx
    rw [hp] at this
    by_cases m : x ∈ S
    · exact fin.mem_toFinset.1 m
    · simp [m] at this
theorem finiteSamplers : FiniteSamplers := fun ε h => by
  choose f a b using bits_near ε h
  exact ⟨f, a, b⟩
end Flurry.Wit
