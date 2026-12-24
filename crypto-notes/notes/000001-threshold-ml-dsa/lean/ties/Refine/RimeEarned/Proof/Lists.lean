import Refine.RimeEarned.Proof.Base
/-! # Small facts on lists and loops -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Basics
open ControlFlow
section
variable {T : Type} [Inhabited T]
omit [rime_earned.Ext]
theorem get_set (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with e
  · rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
theorem ext_get {a b : List T} (hl : a.length = b.length) (h : ∀ j < a.length, a[j]! = b[j]!) : a = b :=
  List.ext_getElem hl fun j h1 h2 => by have := h j h1; rwa [getElem!_pos a j h1, getElem!_pos b j h2] at this
theorem get_mem {l : List T} {j : ℕ} (h : j < l.length) : l[j]! ∈ l := by rw [getElem!_pos l j h]; exact List.getElem_mem h
theorem take_succ_get (l : List T) (j : ℕ) (h : j < l.length) : l.take (j + 1) = l.take j ++ [l[j]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos l j h]; rfl
theorem array_index {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem slice_index (a : Slice T) (i : Usize) (h : i.val < a.val.length) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem vec_index (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
/-- A loop that writes place i of a list at turn i, with a value that meets P i, in any holder of lists. -/
theorem fill_list {σ : Type} (v : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    (P : ℕ → T → Prop) (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (hb : b.val ≤ (v s).length)
    (hs : ∀ (i : Usize) it it' (x : σ), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      (v x).length = (v s).length → (∀ j, a.val ≤ j → j < i.val → P j (v x)[j]!) →
      (∀ j, j < a.val ∨ i.val ≤ j → (v x)[j]! = (v s)[j]!) →
      body (it, x) ⦃ r => ∃ y u, P i.val u ∧ v y = (v x).set i.val u ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => (v r).length = (v s).length ∧ (∀ j, a.val ≤ j → j < b.val → P j (v r)[j]!) ∧
      ∀ j, j < a.val ∨ b.val ≤ j → (v r)[j]! = (v s)[j]! ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ (v x).length = (v s).length ∧ (∀ j, a.val ≤ j → j < k → P j (v x)[j]!) ∧
    ∀ j, j < a.val ∨ k ≤ j → (v x)[j]! = (v s)[j]!) _ a b s hab ⟨le_rfl, rfl, fun j h h' => by omega, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, hl, h1, h2⟩
    refine spec_mono (hs i it it' x h0 hi e hl h1 h2) ?_
    rintro _ ⟨y, u, hu, hy, rfl⟩
    refine ⟨_, rfl, by omega, by rw [hy, List.length_set, hl], fun j hj hj' => ?_, fun j hj => ?_⟩
    · rw [hy, get_set _ _ _ _ (by omega)]
      split_ifs with c
      exacts [c ▸ hu, h1 j hj (by omega)]
    · rw [hy, get_set _ _ _ _ (by omega), if_neg (by omega), h2 j (by omega)]
  · rintro it it' x e ⟨-, hl, h1, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, hl, h1, h2⟩
theorem bytes_get (l : List U8) (j : ℕ) : (bytes l)[j]! = byte l[j]! := by
  simp only [bytes, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl
theorem bytes_part (l : List U8) (i n : ℕ) : bytes (part l i n) = part (bytes l) i n := by
  simp only [part, bytes_take, bytes_drop]
theorem vec_setSlice_val {α : Type} (v : alloc.vec.Vec α) (i : ℕ) (s : List α) : (v.setSlice! i s).val = v.val.setSlice! i s := by
  simp only [alloc.vec.Vec.setSlice!]
  exact Slice.setSlice!_val _ _ _
theorem setSlice_fit {α : Type} (l s : List α) (i : ℕ) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  simp only [List.setSlice!, Nat.min_eq_left (by omega : s.length ≤ l.length - i), List.take_length]
theorem ascii_length (s : String) : (ascii s).length = s.length := by simp [ascii, String.length_toList]
theorem ascii_append (a b : String) : ascii (a ++ b) = ascii a ++ ascii b := by simp [ascii, String.toList_append]
end
end Basics
end Refine.RimeEarned
