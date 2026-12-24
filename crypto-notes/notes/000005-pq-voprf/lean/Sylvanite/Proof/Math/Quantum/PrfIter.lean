import Sylvanite.Spec.Math.Quantum.PrfIter
import Sylvanite.Proof.Math.Quantum.Window
/-! Independent runs of one program: any one of them may be made first. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure
variable {Q β α : Type} {R : Q → Type}

theorem iter_length {mk : Comp Q R β} {H u ks} (h : ks ∈ ((iter mk u).eval H).support) :
    ks.length = u := by
  induction u generalizing ks with
  | zero => simpa [iter] using h
  | succ n ih =>
    simp only [iter, eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨a, h1, b, -, h2⟩ := h
    simp at h2; simp [h2, ih h1]

theorem iter_cost {mk : Comp Q R β} {w c} (h : mk.Cost w c) (u : ℕ) : (iter mk u).Cost w (u * c) := by
  induction u with
  | zero => exact .pure _ _
  | succ n ih => exact (ih.bind fun _ => h.bind (m := 0) fun _ => .pure _ _).mono (by simp [add_mul])

theorem iter_subst {Q' : Type} {R' : Q' → Type} (mk : Comp Q R β) (f : ∀ q, Comp Q' R' (R q)) (u : ℕ) :
    (iter mk u).subst f = iter (mk.subst f) u := by
  induction u with
  | zero => rfl
  | succ n ih => simp [iter, ih]

theorem ins_append (l : List β) (k k' : β) {n} (h : n ≤ l.length) :
    (l ++ [k']).insertIdx n k = l.insertIdx n k ++ [k'] := by
  induction l generalizing n with
  | nil => obtain rfl : n = 0 := by simpa using h
           rfl
  | cons a l ih => cases n with
    | zero => rfl
    | succ n => simp [List.insertIdx_succ_cons, ih (by simpa using h)]

theorem eval_iter_insert (mk : Comp Q R β) (H) {u n : ℕ} (hn : n ≤ u) :
    (iter mk (u + 1)).eval H =
      (mk.eval H).bind fun k => ((iter mk u).eval H).map (·.insertIdx n k) := by
  have e : ∀ v, (iter mk (v + 1)).eval H =
      ((iter mk v).eval H).bind fun ks => (mk.eval H).map (ks ++ [·]) := fun v => by
    simp [iter, PMF.map, Function.comp_def]
  induction u with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [iter, PMF.map, Function.comp_def]
  | succ v ih =>
    rcases hn.lt_or_eq with h | rfl
    · conv_lhs => rw [e, ih (by omega), PMF.bind_bind]
      rw [e]
      refine congrArg _ (funext fun k => ?_)
      rw [PMF.bind_map, PMF.map_bind]
      refine bind_congr_support _ fun ks hk => ?_
      rw [Function.comp_apply, PMF.map_comp]
      congr 1; funext k'
      exact (ins_append _ _ _ (by rw [iter_length hk]; omega)).symm
    · rw [e (v + 1)]
      simp only [PMF.map]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun k => bind_congr_support _ fun ks hk => ?_)
      simp only [Function.comp_apply]
      rw [← iter_length hk, List.insertIdx_length_self]

end Sylvanite
