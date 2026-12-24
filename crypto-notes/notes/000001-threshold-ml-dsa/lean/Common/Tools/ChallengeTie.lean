import Common.Tools.ChallengeCountAll
import Common.Hardness

/-! # The model's SampleInBall agrees with the algorithm on streams wherever the stream suffices

The model reads the 248 bytes after the first 8, and keeps a lighter `c` when they run out. The algorithm on streams
returns nothing then. The two agree whenever the algorithm on streams returns a value. -/

open Finset

namespace Common.Challenge

/-- One step of the model's fold, for the sign bits h. -/
def foldStep (h : ℕ → Bool) (st : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if st.2 < 256 ∧ j.val ≤ st.2 then
    (Function.update (Function.update st.1 st.2 (st.1 j)) j (if h (st.2 - 207) then -1 else 1), st.2 + 1)
  else st

theorem foldl_tie (h hb : ℕ → Bool) (hh : ∀ k < 49, hb k = h k) (r : List Byte) :
    ∀ (n a : ℕ) (c c' : Fin 256 → ℤ) (e : ℕ → ℤ), a + n = 256 → 207 ≤ a → (∀ k : Fin 256, e k = c k) →
      sibLoop hb (steps a n) c r = some c' →
      ∀ k : Fin 256, (r.foldl (foldStep h) (e, a)).1 k = c' k := by
  induction r with
  | nil =>
    intro n a c c' e han ha he hs k
    cases n with
    | zero => simp [steps, sibLoop] at hs; subst hs; exact he k
    | succ n => rw [steps_succ, sibLoop_nil_stream] at hs; cases hs
  | cons j r ih =>
    intro n a c c' e han ha he hs k
    cases n with
    | zero =>
      simp only [steps, List.range'_zero, List.map_nil, sibLoop] at hs
      cases hs
      have hfix : ∀ (l : List Byte) (e' : ℕ → ℤ), (l.foldl (foldStep h) (e', 256)) = (e', 256) := by
        intro l; induction l with
        | nil => intro e'; rfl
        | cons x l ihl =>
          intro e'; rw [List.foldl_cons]; simp only [foldStep, lt_irrefl, false_and, if_false]; exact ihl e'
      rw [List.foldl_cons]
      have ha' : a = 256 := by omega
      subst ha'
      simp only [foldStep, lt_irrefl, false_and, if_false]
      rw [hfix]; exact he k
    | succ n =>
      have hal : a < 256 := by omega
      have hia : (idx a).val = a := idx_val hal
      rw [steps_succ, sibLoop_cons_stream] at hs
      rw [List.foldl_cons]
      by_cases hj : j ≤ idx a
      · rw [if_pos hj] at hs
        have hj' : j.val ≤ a := by rw [← hia]; exact hj
        have hstep : foldStep h (e, a) j = (Function.update (Function.update e a (e j)) j
            (if h (a - 207) then -1 else 1), a + 1) := by
          simp [foldStep, hal, hj']
        rw [hstep]
        refine ih n (a + 1) _ c' _ (by omega) (by omega) ?_ hs k
        intro k'
        have hτ : (idx a).val + τ - 256 = a - 207 := by rw [hia]; unfold τ; omega
        simp only [swapIn_apply, hτ, sgn]
        by_cases h1 : k' = j
        · subst h1; simp [hh (a - 207) (by omega)]
        · have h1' : (k' : ℕ) ≠ j := fun e' => h1 (Fin.ext e')
          rw [Function.update_of_ne h1', if_neg h1]
          by_cases h2 : k' = idx a
          · subst h2; rw [hia, Function.update_self, if_pos rfl, he]
          · have h2' : (k' : ℕ) ≠ a := fun e' => h2 (Fin.ext (by rw [hia]; exact e'))
            rw [Function.update_of_ne h2', if_neg h2, he]
      · rw [if_neg hj] at hs
        have hj' : ¬ j.val ≤ a := by rw [← hia]; exact hj
        have hstep : foldStep h (e, a) j = (e, a) := by simp [foldStep, hj']
        rw [hstep, ← steps_succ] at *
        exact ih (n + 1) a c c' e han ha he hs k

/-- The model's fold, with the sign bits of o. -/
theorem sib_eq_fold (o : Out) (k : Fin 256) : Common.sampleInBall o k =
    (((List.ofFn o).drop 8).foldl (foldStep fun k => (o (.ofNat _ (k / 8))).val.testBit (k % 8))
      (fun _ => 0, 207)).1 k := by
  unfold Common.sampleInBall
  rw [List.foldl_ext _ (foldStep fun k => (o (.ofNat _ (k / 8))).val.testBit (k % 8)) _
    (fun st j _ => by rcases st with ⟨c, i⟩; rfl)]

theorem tie {o : Out} {c : Fin 256 → ℤ} (hs : sampleInBall (List.ofFn o) = some c) : Common.sampleInBall o = c := by
  unfold sampleInBall at hs
  rw [if_pos (by rw [List.length_ofFn]; omega)] at hs
  have e7 : steps (256 - τ) τ = steps 207 49 := by unfold τ; rfl
  rw [e7] at hs
  funext k
  have hb : ∀ k < 49, bytesToBits ((List.ofFn o).take 8) k =
      (fun k => (o (.ofNat _ (k / 8))).val.testBit (k % 8)) k := by
    intro k hk
    simp only [bytesToBits]
    have h8 : k / 8 < 8 := by omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_ofFn]; omega)]
    simp only [List.getElem_take, List.getElem_ofFn]
    congr 3
    ext
    simp only [Fin.val_ofNat]
    omega
  rw [sib_eq_fold]
  generalize List.drop 8 (List.ofFn o) = l at hs ⊢
  exact foldl_tie _ _ hb _ 49 207 0 c (fun _ => 0) rfl le_rfl (fun _ => rfl) hs k

end Common.Challenge
