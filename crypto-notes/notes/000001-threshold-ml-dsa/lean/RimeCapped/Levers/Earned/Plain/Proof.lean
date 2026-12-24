import RimeCapped.Levers.Earned.Plain.Statement
import RimeCapped.Levers.Earned.Main
import RimeCapped.Levers.Earned.Any.Main
import RimeEarned.Plain.Proof
/-! # The wins with no condition on counts, with levers: proofs -/
noncomputable section
namespace RimeCapped.Levers.Earned
open Classical Finset Function Common RimeEarned

theorem plain : Plain := by
  intro ρ pr D U i w 𝒜 o cp c k
  refine pr_aside_le _ (.right _ fun a => .right _ fun y => ?_)
  rcases y with _ | ⟨x, checks⟩
  · rfl
  simp only [Option.elim_some]
  refine below_support (P := fun r => r.2.1.books.att ≤ ρ.K * o ∧ r.2.2.copies ≤ cp)
    (fun σ g t r hr => Main.rationed ρ pr D U i a x _ o cp (c _).1 (c _).2 σ g t r hr) fun ⟨f, s, p⟩ b => ?_
  dsimp only at b ⊢
  cases s.key with
  | none => rfl
  | some t => simpa using Prog.Below.map (forged (Code.hash D) (.of a t) f _) (A := id) fun _ z => ⟨⟨b.1.trans k, b.2⟩, z⟩
theorem plainFigures : PlainFigures := fun r hr t ht nonce finer hn D N U i w 𝒜 q n o c s k h1 h2 =>
  (plain (r.row t) r.price D U i w 𝒜 o 0 s k).trans (Main.figures r hr t ht nonce finer hn D N U i w 𝒜 q n c h1 h2)

open scoped ENNReal in
theorem before_le {ρ : Row} (D : Draws ρ) {c : ℝ≥0∞} : ∀ (n : ℕ) (H : List ρ.Samples → ℝ≥0∞), (∀ l, H l ≤ c) → D.before n H ≤ n * c
  | 0, _, _ => zero_le
  | n + 1, H, h => by
    rw [Draws.before, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add (mean_le _ fun b _ => (mul_le_of_le_one_left' (ind_le_one _)).trans (before_le D n _ fun _ => h _)) (h _)
theorem chance_le_rate (ρ : Row) (D : Draws ρ) (i w) (𝒜 : Adversary D) : Levers.chance D i w 𝒜 ≤ 64 * D.passRate := by
  have top : D.rate ≠ ⊤ := mean_ind_ne_top _ _
  rw [Levers.chance_eq, D.passRate_eq, show (64 : ℝ) = ((64 : ℕ) : ENNReal).toReal by simp, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) top) (mean_le _ fun a _ => ?_)
  rw [D.mean_search 64 fun x l => Levers.Mid.realWin D i a x w (𝒜 (a, l))]
  exact before_le D 64 _ fun l => mean_mono _ fun b _ => mul_le_of_le_one_right' (mean_ind_le_one _ _)
theorem root_le {c e X p : ℝ} (e0 : 0 ≤ e) (h : c ≤ 64 * p) (h' : c ≤ e + X / p) (p0 : 0 ≤ p) : c ≤ e + 8 * √X := by
  have s := Real.sqrt_nonneg X
  by_cases k : 8 * p ≤ √X
  · linarith
  have pp : 0 < p := by linarith
  refine h'.trans (add_le_add le_rfl ((div_le_iff₀ pp).2 ?_))
  rcases le_total X 0 with x | x
  · exact x.trans (by positivity)
  · nlinarith [Real.mul_self_sqrt x]
theorem anyRate : AnyRate := ⟨chance_le_rate, fun r hr t ht nonce finer hn D N U i w 𝒜 q n o c s k h1 h2 => by
  obtain ⟨F, P, -⟩ := Main.rows r hr t ht
  have F := (F nonce finer).shares
  exact root_le (by positivity) (((plain (r.row t) r.price D U i w 𝒜 o 0 s k).trans
    ((Main.toCounts _ _ _ P F.2.2.2.2.2.1 F.2.2.2.2.2.2 D U 𝒜).1 i w)).trans (chance_le_rate _ D i w _))
    (plainFigures r hr t ht nonce finer hn D N U i w 𝒜 q n o c s k h1 h2) ENNReal.toReal_nonneg⟩

namespace AnySet
theorem plain : Plain := by
  intro G pr D U w 𝒜 o cp c k
  refine pr_aside_le _ (.right _ fun a => .right _ fun key => .right _ fun checks => ?_)
  refine below_support (P := fun r => (∀ i, (r.2.1.books i).att ≤ G.ρ.K * o) ∧ r.2.2.copies ≤ cp) (fun σ g t r hr =>
    ⟨fun i => (Main.rationed G pr D U a key _ i o cp ((c _).1 i) (c _).2 σ g t r hr).1,
      (rises (I := fun v => Run.Inv pr v.1 v.2) (μ := fun v => v.2.copies) (fun m v t => RimeCapped.Counts.leaves_mono
        (Run.keep (D := D) (a := a) (key := key) m v t) fun _ h => ⟨h.1, h.2.2⟩) (c _).2 Run.inv_start rfl g t r hr).trans_eq
        (Nat.one_mul _)⟩) fun ⟨f, s, p⟩ b => ?_
  dsimp only at b ⊢
  cases s.key with
  | none => rfl
  | some t => exact Prog.Below.map _ fun _ z => ⟨⟨z.1, fun i => (b.1 i).trans k, b.2⟩, z.2⟩
theorem plainFigures : PlainFigures := fun r hr t ht C nonce finer hn D N U w 𝒜 q n o c s k h1 h2 =>
  (plain (r.sharing t C) r.price D U w 𝒜 o 0 s k).trans (Main.figures r hr t ht C nonce finer hn D N U w 𝒜 q n c h1 h2)
end AnySet
end RimeCapped.Levers.Earned
