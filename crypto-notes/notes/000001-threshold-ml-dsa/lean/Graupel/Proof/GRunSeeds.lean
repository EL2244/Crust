import Graupel.Proof.GRunEnv
import Graupel.Proof.Gauss.Core.LoopBase
noncomputable section
namespace Graupel.Proof.Run
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Core
open scoped ENNReal
variable {Ω β : Type} {n : ℕ}

def seeds (l : List Ω) (ω : Fin n → Ω) (B : Fin n) : Ω := l[B.val]?.getD (ω B)
theorem seeds_lt {l : List Ω} (ω : Fin n → Ω) {B : Fin n} (h : B.val < l.length) : seeds l ω B = l[B.val] := by
  rw [seeds, List.getElem?_eq_getElem h, Option.getD_some]
theorem seeds_append {l : List Ω} (h : l.length < n) (a : Ω) (ω : Fin n → Ω) :
    seeds (l ++ [a]) ω = seeds l (update ω ⟨l.length, h⟩ a) := by
  funext B
  rcases lt_trichotomy B.val l.length with c | c | c
  · rw [seeds_lt _ c, seeds, List.getElem?_append_left c, List.getElem?_eq_getElem c, Option.getD_some]
  · obtain rfl : B = ⟨l.length, h⟩ := Fin.ext c
    simp [seeds]
  · rw [seeds, seeds, List.getElem?_eq_none (by simpa using c), List.getElem?_eq_none c.le,
      update_of_ne fun e => c.ne' (congrArg Fin.val e)]

theorem each_succ (p : PMF β) : each (n + 1) (fun _ => p) =
    p.bind fun a => (each n fun _ => p).bind fun v => .pure (Fin.cons a v) := rfl

variable [Fintype Ω] [Nonempty Ω]
theorem avg_more (blk : Ω → β) (k : ℕ) (l : List Ω) (h : l.length + k ≤ n) {G : List β → ℝ≥0∞} {φ : (Fin n → Ω) → ℝ≥0∞}
    (hG : ∀ l' : List Ω, l'.length = l.length + k → G (l'.map blk) = avg (unif (Fin n → Ω)) fun ω => φ (seeds l' ω)) :
    avg (each k fun _ => (unif Ω).map blk) (fun b => G (l.map blk ++ List.ofFn b)) =
      avg (unif (Fin n → Ω)) fun ω => φ (seeds l ω) := by
  induction k generalizing l with
  | zero => exact (avg_pure _ _).trans (by rw [List.ofFn_zero, List.append_nil, hG l rfl])
  | succ k ih =>
    have c : l.length < n := by omega
    rw [each_succ, avg_bind', avg_map, ← avg_update ⟨l.length, c⟩ fun ω => φ (seeds l ω)]
    refine congrArg _ (funext fun a => ?_)
    have := ih (l ++ [a]) (by simp; omega) fun l' e => hG l' (by simp at e; omega)
    simp only [seeds_append c] at this
    rw [avg_bind', ← this]
    refine congrArg _ (funext fun v => (avg_pure _ _).trans ?_)
    simp [List.ofFn_succ]

variable {Ξ ι : Type} [Fintype Ξ]
theorem drawn_eq (S : Rejection.Abstract.Source Ξ ι) {π : Ω → Ξ} (hw : ∀ ξ, ENNReal.ofReal (S.w ξ) = (unif Ω).map π ξ) (f : (Fin n → Ξ) → ℝ≥0∞) :
    drawn S (Fin n) f = avg (unif (Fin n → Ω)) fun ω => f (π ∘ ω) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have := avg_more (n := n) π n [] (by simp) (G := fun l => f (seeds l fun _ => π ω₀)) (φ := fun ω => f (π ∘ ω))
    fun l e => by
      refine .symm ((congrArg _ (funext fun ω => congrArg f (funext fun B => ?_))).trans (avg_const _ _))
      have c : B.val < l.length := by simp [e]
      rw [comp_apply, seeds_lt _ c, seeds_lt _ (by simpa using c), List.getElem_map]
  refine .trans ?_ this
  rw [drawn, avg, tsum_fintype]
  refine Finset.sum_congr rfl fun ξ _ => congrArg₂ _ ?_ (congrArg f (funext fun B => ?_))
  · rw [each_apply, ENNReal.ofReal_prod_of_nonneg fun B _ => S.w_nonneg _]
    exact Finset.prod_congr rfl fun B _ => hw _
  · simp [seeds]
end Graupel.Proof.Run
