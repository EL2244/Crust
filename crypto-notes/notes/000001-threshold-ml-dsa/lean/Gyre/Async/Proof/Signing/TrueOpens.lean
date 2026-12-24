import Gyre.Async.Proof.Forms.AnnexChain
import Gyre.Async.Proof.Forms.Shape
import Gyre.Async.Proof.Runs.Cut
import Gyre.Async.Statement.Game.Values
open Gyre.Async.Arith Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical

section General
variable {S α : Type} (H : Bytes → Common.Out) (sup : ℕ → S)
theorem opens_done : ∀ (c : Arith.Circ S α) (u : ℕ) (X Y : List (List Fq)), (opens H sup c u X).length ≤ X.length →
    opens H sup c u (X ++ Y) = opens H sup c u X ∧ (Y ≠ [] → ends H sup c u (X ++ Y) = none) := by
  intro c
  induction c with
  | ret a =>
    intro u X Y _
    refine ⟨by simp [opens], fun hY => ?_⟩
    cases hX : X ++ Y with
    | nil => simp_all
    | cons => rfl
  | coin n k _ => intro u X Y _; exact ⟨by simp [opens], fun _ => by simp [ends]⟩
  | ask x k ih =>
    intro u X Y h
    cases x with
    | fresh n => exact ih _ (u + n) X Y h
    | hash x => exact ih _ u X Y h
    | reveal n v =>
      cases X with
      | nil => simp [opens] at h
      | cons a X =>
        have := ih (fun i => a.getD i 0) u X Y (by simpa [opens] using h)
        exact ⟨congrArg (_ :: ·) this.1, this.2⟩
    | multiply n x y l =>
      cases X with
      | nil => simp [opens] at h
      | cons a X =>
        have := ih (fun i => a.getD i 0) u X Y (by simpa [opens] using h)
        exact ⟨congrArg (_ :: ·) this.1, this.2⟩
theorem opens_read : ∀ (c : Arith.Circ S α) (u : ℕ) (X Y : List (List Fq)), X.length = Y.length →
    (∀ i op, (opens H sup c u Y)[i]? = some op → ∀ n < Forms.size op, (X.getD i []).getD n 0 = (Y.getD i []).getD n 0) →
    opens H sup c u X = opens H sup c u Y := by
  intro c
  induction c with
  | ret a => intro u X Y _ _; simp [opens]
  | coin n k _ => intro u X Y _ _; simp [opens]
  | ask x k ih =>
    intro u X Y hl h
    cases x with
    | fresh n => exact ih _ (u + n) X Y hl h
    | hash x => exact ih _ u X Y hl h
    | reveal n v =>
      cases X <;> cases Y <;> simp only [List.length_cons, List.length_nil] at hl
      · rfl
      · omega
      · omega
      rename_i a X b Y
      have e : (fun i : Fin n => a.getD i 0) = fun i : Fin n => b.getD i 0 := funext fun i => h 0 _ rfl i i.2
      simp only [opens, e]
      exact congrArg (_ :: ·) (ih _ u X Y (by omega) fun i op hi => h (i + 1) op hi)
    | multiply n x y l =>
      cases X <;> cases Y <;> simp only [List.length_cons, List.length_nil] at hl
      · rfl
      · omega
      · omega
      rename_i a X b Y
      have e : (fun i : Fin n => a.getD i 0) = fun i : Fin n => b.getD i 0 := funext fun i => h 0 _ rfl i i.2
      simp only [opens, e]
      exact congrArg (_ :: ·) (ih _ u X Y (by omega) fun i op hi => h (i + 1) op hi)

variable [AddCommGroup S] [Module Fq S] (φ : S →ₗ[Fq] Fq) (c : Arith.Circ S α) (u : ℕ)
theorem opens_true {i n : ℕ} (h : i ≤ n) :
    (opens H sup c u (trueAns φ H sup c u n))[i]? = (opens H sup c u (trueAns φ H sup c u i))[i]? := by
  have ht := trueAns_take φ H sup c u h
  rcases Nat.lt_or_ge (trueAns φ H sup c u n).length i with hl | hl
  · rw [← ht, List.take_of_length_le hl.le]
  · rw [← ht, ← List.take_append_drop i (trueAns φ H sup c u n), opens_append H sup c u _ _ i (by simp; omega),
      List.take_append_drop]
theorem getD_true {i n : ℕ} (h : i < n) : (trueAns φ H sup c u n).getD i [] =
    ((opens H sup c u (trueAns φ H sup c u n))[i]?.map (value φ)).getD [] := by
  rw [opens_true H sup φ c u h.le, ← trueAns_get φ H sup c u h, List.getD_eq_getElem?_getD]
theorem opens_short {n : ℕ} (h : (trueAns φ H sup c u n).length < n) :
    (opens H sup c u (trueAns φ H sup c u n)).length ≤ (trueAns φ H sup c u n).length := by
  have := trueAns_get φ H sup c u h
  rw [List.getElem?_eq_none le_rfl, ← opens_true H sup φ c u h.le] at this
  simpa using this.symm
theorem fill_true (T : List (List Fq)) (i : ℕ) : (List.range i).map (T.getD · []) =
    T.take i ++ List.replicate (i - T.length) [] := by
  refine List.ext_getElem (by simp; omega) fun n h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_take, List.length_map,
    List.length_range] at h1 ⊢
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < T.length by omega)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show T.length ≤ n by omega)]
theorem opens_fill {i n : ℕ} (h : i < n) :
    (opens H sup c u ((List.range i).map ((trueAns φ H sup c u n).getD · [])))[i]? =
      (opens H sup c u (trueAns φ H sup c u n))[i]? := by
  rw [fill_true]
  rcases Nat.lt_or_ge (trueAns φ H sup c u n).length i with hl | hl
  · rw [List.take_of_length_le hl.le, (opens_done H sup c u _ _ (opens_short H sup φ c u (by omega))).1]
  · rw [Nat.sub_eq_zero_of_le hl, List.replicate_zero, List.append_nil, trueAns_take φ H sup c u h.le,
      opens_true H sup φ c u h.le]
end General

def need (j : ℕ) : ℕ := if j = 4 then 3 else j

theorem split_true (φ : Sv →ₗ[Fq] Fq) : ∀ (cs : List ((ℕ × ℕ) × Op Sv)) (rest : List Fq) (a : ℕ × ℕ → List Fq) (x : ℕ × ℕ)
    (v : List Fq), (∀ c ∈ cs, c.1 = x → value φ c.2 = v) →
    split cs ((cs.flatMap fun c => value φ c.2) ++ rest) a x = if x ∈ cs.map (·.1) then v else a x
  | [], _, _, _, _, _ => rfl
  | (y, op) :: cs, rest, a, x, v, h => by
    simp only [List.flatMap_cons, List.append_assoc, split]
    rw [← value_length φ op, List.take_left, List.drop_left,
      split_true φ cs rest _ x v fun c hc => h c (List.mem_cons_of_mem _ hc)]
    by_cases hx : x ∈ cs.map (·.1)
    · rw [if_pos hx, if_pos (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hx)]
    · rw [if_neg hx]
      by_cases e : x = y
      · subst e
        rw [Function.update_self, if_pos (by simp), h _ List.mem_cons_self rfl]
      · rw [Function.update_of_ne e, if_neg (by simpa [e] using hx)]
theorem split_other : ∀ (cs : List ((ℕ × ℕ) × Op Sv)) (xs : List Fq) (a : ℕ × ℕ → List Fq) (x : ℕ × ℕ),
    (∀ c ∈ cs, c.1 ≠ x) → split cs xs a x = a x
  | [], _, _, _, _ => rfl
  | (y, op) :: cs, xs, a, x, h => by
    rw [split, split_other cs _ _ x fun c hc => h c (List.mem_cons_of_mem _ hc),
      Function.update_of_ne (h _ List.mem_cons_self).symm]
end Gyre.Async.Base
