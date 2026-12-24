import Common.Tools.ChallengeLaw
import Common.Hops.Proof.Basic
import Common.Laws
/-! # Rare values among the calls of a program -/
noncomputable section
namespace Refine.Glaze.Play
open Classical Function Common
open scoped ENNReal
variable {Z Z' α β σ : Type} {V : Z → Type} {V' : Z' → Type} {bad : (z : Z) → V z → Prop} {bad' : (z : Z') → V' z → Prop}

/-- A result meets E only after a call with a bad answer. -/
def Sights (bad : (z : Z) → V z → Prop) (E : α → Prop) : Prog Z V α → Prop
  | .ret a => ¬ E a
  | .draw _ k => ∀ b, Sights bad E (k b)
  | .ask z k => ∀ v, bad z v ∨ Sights bad E (k v)
theorem Sights.never {E : α → Prop} (h : ∀ a, ¬ E a) (p : Prog Z V α) : Sights bad E p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask z k ih => exact fun v => .inr (ih v)
theorem Sights.bind {E : α → Prop} {F : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Sights bad E p)
    (hf : ∀ a, ¬ E a → Sights bad F (f a)) : Sights bad F (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => (h v).imp_right (ih v)
theorem Sights.map {E : α → Prop} {F : β → Prop} {p : Prog Z V α} {f : α → β} (h : Sights bad E p) (hf : ∀ a, F (f a) → E a) :
    Sights bad F (f <$> p) := h.bind fun a n c => n (hf a c)
theorem Sights.call (z : Z) : Sights bad (bad z) (call z : Prog Z V (V z)) := fun v => Classical.em (bad z v)
theorem Sights.each {E : α → Prop} : ∀ {n} {f : Fin n → Prog Z V α}, (∀ j, Sights bad E (f j)) → Sights bad (fun v => ∃ j, E (v j)) (each n f)
  | 0, _, _ => fun ⟨j, _⟩ => j.elim0
  | _ + 1, _, h => (h 0).bind fun a na => (Sights.each fun j => h j.succ).bind fun v nv ⟨j, e⟩ =>
    Fin.cases (motive := fun j => E (Fin.cons (α := fun _ => α) a v j) → False) na (fun j e => nv ⟨j, e⟩) j e
/-- A handler that shows a bad answer only after a bad answer below. -/
theorem Sights.serve {H : (x : Z) → σ → Prog Z' V' (V x × σ)} (hH : ∀ x s, Sights bad' (fun r => bad x r.1) (H x s)) {E : α → Prop}
    {p : Prog Z V α} (h : Sights bad E p) : ∀ s, Sights bad' (fun r => E r.1) (p.serve H s) := by
  induction p with
  | ret a => exact fun _ => h
  | draw l k ih => exact fun s b => ih b (h b) s
  | ask x k ih => exact fun s => (hH x s).bind fun r n => ih r.1 ((h r.1).resolve_left n) r.2
/-- A handler that raises its flag only after a bad answer. -/
theorem Sights.flag {Q : Type} {R : Q → Type} {H : (x : Q) → σ → Prog Z V (R x × σ)} {F : σ → Prop}
    (hH : ∀ x s, ¬ F s → Sights bad (fun r => F r.2) (H x s)) (p : Prog Q R α) : ∀ s, ¬ F s → Sights bad (fun r => F r.2) (p.serve H s) := by
  induction p with
  | ret a => exact fun _ n => n
  | draw l k ih => exact fun s n b => ih b s n
  | ask x k ih => exact fun s n => (hH x s n).bind fun r n => ih r.1 r.2 n
theorem rare_le {ν : (z : Z) → PMF (V z)} {o : Z → Bool} {ε : ℝ≥0∞} (hν : ∀ z, mean (ν z) (fun v => ind (bad z v)) ≤ ε * (o z).toNat)
    (p : Prog Z V Prop) : ∀ (n : ℕ) (T : (z : Z) → Option (V z)), (∀ z, ∀ v ∈ T z, ¬ bad z v) → Sights bad id p → Law.Calls o p n →
      lazy ν p T True ≤ ε * n := by
  have below {γ : Type} (l : PMF γ) (f : γ → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ b ∈ l.support, f b ≤ c) : ∑' b, l b * f b ≤ c := by
    refine (ENNReal.tsum_le_tsum fun b => ?_).trans (by rw [ENNReal.tsum_mul_right, l.tsum_coe, one_mul] : ∑' b, l b * c ≤ c)
    by_cases z : l b = 0
    · simp [z]
    · exact mul_le_mul_right (h b z) _
  induction p with
  | ret a =>
    intro n T _ h _
    rw [lazy, PMF.pure_apply, if_neg fun e : True = a => h (e ▸ trivial)]
    exact zero_le
  | draw l k ih => exact fun n T hT h c => by rw [lazy, PMF.bind_apply]; exact below l _ _ fun b hb => ih b n T hT (h b) (c b hb)
  | ask z k ih =>
    intro n T hT h c
    rw [lazy]
    cases e : T z with
    | some v => exact (ih v _ T hT ((h v).resolve_left (hT z v e)) (c.2 v)).trans (by gcongr; exact Nat.sub_le _ _)
    | none =>
      dsimp only
      rw [PMF.bind_apply]
      calc _ ≤ ∑' v, ν z v * (ind (bad z v) + ε * (n - (o z).toNat : ℕ)) := ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
        _ ≤ ε * (o z).toNat + ε * (n - (o z).toNat : ℕ) := by
          simp only [mul_add, ENNReal.tsum_add]
          exact add_le_add (hν z) (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
        _ = _ := by rw [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' c.1]
      unfold ind
      split
      · exact (PMF.coe_le_one _ _).trans le_self_add
      · rw [zero_add]
        refine ih v _ _ (fun y w hw => ?_) ((h v).resolve_left ‹_›) (c.2 v)
        by_cases d : y = z
        · subst d; rw [update_self] at hw; cases hw; assumption
        · rw [update_of_ne d] at hw; exact hT y w hw
attribute [local irreducible] Ball sampleInBall Challenge.Suffices in
/-- SampleInBall runs out on few answers. -/
theorem short_mass : mean (unif Out) (fun v => ind (sampleInBall v ∉ Ball)) ≤ 1 / 2 ^ 400 :=
  (mean_mono _ fun _ _ => ind_mono (mt Challenge.Suffices.mem)).trans runs_out

end Refine.Glaze.Play
