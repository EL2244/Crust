import Refine.Ogive.Proof.Bytes
import Refine.Ogive.Proof.Desk.Tools
/-! # Searches and sweeps over vectors -/
noncomputable section
namespace Refine.Ogive.Blocks
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (read)
variable {α β T : Type}

/-- A loop that walks up to the first place that meets p, or to n. -/
theorem search (body : Usize → Result (ControlFlow Usize β)) (n : ℕ) (p : ℕ → Prop) (f : Usize → β)
    (hs : ∀ i : Usize, i.val ≤ n → body i ⦃ r =>
      (i.val < n ∧ ¬ p i.val) ∧ (∃ j, r = cont j ∧ j.val = i.val + 1) ∨ ¬ (i.val < n ∧ ¬ p i.val) ∧ r = done (f i) ⦄) :
    loop body 0#usize ⦃ r => ∃ i, r = f i ∧ i.val ≤ n ∧ (∀ j < i.val, ¬ p j) ∧ (i.val < n → p i.val) ⦄ := by
  refine loop.spec_decr_nat (fun i => n - i.val) (fun i => i.val ≤ n ∧ ∀ j < i.val, ¬ p j) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro i ⟨h1, h2⟩
  refine spec_mono (hs i h1) fun r hr => ?_
  rcases hr with ⟨c, j, rfl, hj⟩ | ⟨c, rfl⟩
  · refine ⟨⟨by omega, fun k hk => ?_⟩, by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (hj ▸ hk) with d | rfl
    exacts [h2 k d, c.2]
  · exact ⟨i, rfl, h1, h2, fun d => by_contra fun e => c ⟨d, e⟩⟩
/-- Place j of the list holds an entry that meets P. -/
def Meets (l : List α) (P : α → Prop) (j : ℕ) : Prop := ∃ y, l[j]? = some y ∧ P y
theorem first_found (l : List α) (P : α → Prop) [DecidablePred P] (i : ℕ) (h1 : ∀ j < i, ¬ Meets l P j) (h2 : Meets l P i) :
    l.findIdx? (P ·) = some i ∧ ∃ y, l[i]? = some y ∧ P y ∧ l.find? (P ·) = some y ∧ l.eraseP (P ·) = l.eraseIdx i := by
  induction l generalizing i with
  | nil => obtain ⟨y, e, -⟩ := h2; simp at e
  | cons a l ih =>
    cases i with
    | zero =>
      obtain ⟨y, e, hy⟩ := h2
      obtain rfl : a = y := by simpa using e
      simp [List.findIdx?_cons, hy]
    | succ i =>
      have na : ¬ P a := fun c => h1 0 (by omega) ⟨a, rfl, c⟩
      obtain ⟨e1, y, e2, e3, e4, e5⟩ := ih i (fun j hj ⟨y, e, c⟩ => h1 (j + 1) (by omega) ⟨y, by simpa using e, c⟩)
        (by obtain ⟨y, e, c⟩ := h2; exact ⟨y, by simpa using e, c⟩)
      exact ⟨by simp [List.findIdx?_cons, na, e1], y, by simpa using e2, e3, by simp [na, e4], by simp [na, e5]⟩
theorem none_found (l : List α) (P : α → Prop) [DecidablePred P] (h : ∀ j < l.length, ¬ Meets l P j) :
    l.findIdx? (P ·) = none ∧ l.find? (P ·) = none ∧ l.eraseP (P ·) = l := by
  have k : ∀ y ∈ l, ¬ P y := fun y hy c => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact h j hj ⟨_, List.getElem?_eq_getElem hj, c⟩
  exact ⟨by simpa [List.findIdx?_eq_none_iff] using k, by simpa using k, List.eraseP_of_forall_not (by simpa using k)⟩
theorem takeOut_found (l : List α) (P : α → Prop) (i : ℕ) (h1 : ∀ j < i, ¬ Meets l P j) (h2 : Meets l P i) :
    ∃ y, l[i]? = some y ∧ P y ∧ takeOut l P = some (y, l.eraseIdx i) := by
  obtain ⟨-, y, e1, e2, e3, e4⟩ := @first_found _ l P (fun _ => propDecidable _) i h1 h2
  exact ⟨y, e1, e2, by unfold takeOut; rw [e3, e4]; rfl⟩
theorem takeOut_none (l : List α) (P : α → Prop) (h : ∀ j < l.length, ¬ Meets l P j) : takeOut l P = none := by
  unfold takeOut; rw [(@none_found _ l P (fun _ => propDecidable _) h).2.1]; rfl
theorem takeOut_rest (l : List α) (P : α → Prop) [DecidablePred P] : l.eraseP (P ·) = ((takeOut l P).map (·.2)).getD l := by
  unfold takeOut
  have e : (fun x => decide (P x)) = fun x => @decide (P x) (propDecidable _) := by funext x; congr
  rw [e]
  cases c : l.find? fun x => @decide (P x) (propDecidable _) with
  | none => exact List.eraseP_of_forall_not (by simpa using c)
  | some y => rfl
theorem rel_at {R : T → α → Prop} {a : List T} {b : List α} (h : List.Forall₂ R a b) {i : ℕ} {x : T} (hx : a[i]? = some x) :
    ∃ y, b[i]? = some y ∧ R x y := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have hj : i < b.length := h.length_eq ▸ hi
  exact ⟨b[i], List.getElem?_eq_getElem hj, List.forall₂_iff_get.1 h |>.2 i hi hj⟩
/-- A loop that walks down a vector and removes the entries that meet q. -/
theorem sweep (body : alloc.vec.Vec T × Usize → Result (ControlFlow (alloc.vec.Vec T × Usize) (alloc.vec.Vec T))) (q : T → Prop)
    (v₀ : alloc.vec.Vec T) (n : Usize) (hn : n.val = v₀.val.length)
    (hs : ∀ v (i : Usize) y, 0 < i.val → v.val[i.val - 1]? = some y → body (v, i) ⦃ r => ∃ v' j, r = cont (v', j) ∧ j.val = i.val - 1 ∧
      v'.val = if q y then v.val.eraseIdx (i.val - 1) else v.val ⦄)
    (hd : ∀ v (i : Usize), i.val = 0 → body (v, i) = ok (done v)) :
    loop body (v₀, n) ⦃ r => r.val = v₀.val.filter (¬ q ·) ⦄ := by
  refine loop.spec_decr_nat (fun s => s.2.val)
    (fun s => s.2.val ≤ v₀.val.length ∧ s.1.val = v₀.val.take s.2.val ++ (v₀.val.drop s.2.val).filter (¬ q ·)) _ _ _ ?_
    ⟨hn.le, by simp [hn]⟩
  rintro ⟨v, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  rcases Nat.eq_zero_or_pos i.val with c | c
  · rw [hd v i c]; exact (spec_ok _).2 (by simpa [c] using h2)
  obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
  have lt : k < v₀.val.length := by omega
  have e1 : v₀.val.take (k + 1) = v₀.val.take k ++ [v₀.val[k]] := List.take_succ_eq_append_getElem lt
  have e2 : v₀.val.drop k = v₀.val[k] :: v₀.val.drop (k + 1) := List.drop_eq_getElem_cons lt
  have lk : (v₀.val.take k).length = k := by simp; omega
  rw [hk, e1] at h2
  refine spec_mono (hs v i v₀.val[k] c (by rw [h2, hk, Nat.add_sub_cancel, List.append_assoc, List.getElem?_append_right lk.le, lk, Nat.sub_self]; rfl)) ?_
  rintro _ ⟨v', j, rfl, hj, hv⟩
  have hj : j.val = k := by omega
  refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
  dsimp only
  rw [hv, hj, e2, h2, hk, Nat.add_sub_cancel, List.filter_cons]
  by_cases d : q v₀.val[k]
  · rw [if_pos d, if_neg (by simpa using d), List.append_assoc, List.eraseIdx_append_of_length_le lk.le, lk, Nat.sub_self]; rfl
  · rw [if_neg d, if_pos (by simpa using d), List.append_assoc]; rfl
theorem rel_filter {R : T → α → Prop} {a : List T} {b : List α} (h : List.Forall₂ R a b) (p : T → Bool) (q : α → Bool)
    (k : ∀ x y, R x y → (p x = true ↔ q y = true)) : List.Forall₂ R (a.filter p) (b.filter q) := List.rel_filter k h
theorem sum_filter_le (l : List α) (p : α → Bool) (f : α → ℕ) : ((l.filter p).map f).sum ≤ (l.map f).sum :=
  ((List.filter_sublist).map f).sum_le_sum (by simp)
theorem sum_eraseIdx (l : List α) (f : α → ℕ) {i : ℕ} {y : α} (h : l[i]? = some y) : ((l.eraseIdx i).map f).sum + f y = (l.map f).sum := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih => cases i with
    | zero => obtain rfl : a = y := by simpa using h
              simp [Nat.add_comm]
    | succ i => have := ih (i := i) (by simpa using h); simp; omega
theorem length_eraseIdx (l : List α) {i : ℕ} {y : α} (h : l[i]? = some y) : (l.eraseIdx i).length + 1 = l.length := by
  simpa using sum_eraseIdx l (fun _ => 1) h
theorem steps_succ {f : ℕ → Step α} {i : ℕ} {l : List α} {y : α} (h : (List.range i).mapM f = .ok l) (e : f i = .ok y) :
    (List.range (i + 1)).mapM f = .ok (l ++ [y]) := by
  rw [List.range_succ, List.mapM_append, h, List.mapM_cons, e]; rfl
theorem steps_error {f : ℕ → Step α} {i n : ℕ} {l : List α} {w : Why} (h : (List.range i).mapM f = .ok l) (e : f i = .error w)
    (hi : i < n) : (List.range n).mapM f = .error w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [Nat.add_assoc, Nat.add_comm m, List.range_add, List.mapM_append, h, Nat.add_comm 1, List.range_succ_eq_map, List.map_cons,
    List.mapM_cons, Nat.add_zero, e]; rfl
theorem steps_length {f : β → Step α} : ∀ {a : List β} {l : List α}, a.mapM f = .ok l → l.length = a.length
  | [], l, e => by cases e; rfl
  | b :: a, l, e => by
    rw [List.mapM_cons] at e
    cases c : f b with
    | error w => rw [c] at e; cases e
    | ok y => cases d : a.mapM f with
      | error w => rw [c, d] at e; cases e
      | ok r => rw [c, d] at e; cases e; simp [steps_length d]
theorem somes_succ {f : ℕ → Option α} {i : ℕ} {l : List α} {y : α} (h : (List.range i).mapM f = some l) (e : f i = some y) :
    (List.range (i + 1)).mapM f = some (l ++ [y]) := by
  rw [List.range_succ, List.mapM_append, h, List.mapM_cons, e]; rfl
theorem somes_none {f : ℕ → Option α} {i n : ℕ} {l : List α} (h : (List.range i).mapM f = some l) (e : f i = none)
    (hi : i < n) : (List.range n).mapM f = none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [Nat.add_assoc, Nat.add_comm m, List.range_add, List.mapM_append, h, Nat.add_comm 1, List.range_succ_eq_map, List.map_cons,
    List.mapM_cons, Nat.add_zero, e]; rfl
theorem zip_get {γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ] (f : α → β → γ) (a : List α) (b : List β) {p : ℕ}
    (ha : p < a.length) (hb : p < b.length) : (List.zipWith f a b)[p]! = f a[p]! b[p]! := by
  rw [getElem!_pos _ p (by simp; omega), getElem!_pos a p ha, getElem!_pos b p hb, List.getElem_zipWith]
theorem append_left [Inhabited α] (a b : List α) {p : ℕ} (h : p < a.length) : (a ++ b)[p]! = a[p]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
theorem append_right [Inhabited α] (a b : List α) {p : ℕ} (h : a.length ≤ p) : (a ++ b)[p]! = b[p - a.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]
theorem flatten_length {n : ℕ} {l : List (List α)} (h : ∀ v ∈ l, v.length = n) : l.flatten.length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatten_cons, List.length_append, ih fun v hv => h v (.tail _ hv), h a (.head _), List.length_cons]; ring
theorem flatten_part {n : ℕ} {l : List (List α)} (h : ∀ v ∈ l, v.length = n) {j : ℕ} (hj : j < l.length) :
    part l.flatten (n * j) n = l[j]! := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    have ha := h a (.head _)
    cases j with
    | zero => simp [part, ← ha]
    | succ j =>
      have := ih (fun v hv => h v (.tail _ hv)) (j := j) (by simpa using hj)
      rw [List.flatten_cons, part, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' ha]
      simpa [part] using this
theorem self_upTo [Inhabited α] (l : List α) : upTo l.length (l[·]!) = l :=
  List.ext_getElem (by simp [upTo]) fun j h1 h2 => by simp [upTo, h2]
theorem mapM_places [Inhabited α] (l : List α) (f : α → Option β) : l.mapM f = (List.range l.length).mapM fun m => f l[m]! := by
  conv_lhs => rw [← self_upTo l, upTo, List.mapM_map]
  rfl
theorem full {N : Usize} (a : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]
theorem full_mut {N : Usize} (a : Array T N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok (a.to_slice, fun o => a.from_slice o) := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
theorem cast16 (k : Usize) (h : k.val < 2 ^ 16) : (UScalar.cast .U16 k).val = k.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem cast16' (k : U32) (h : k.val < 2 ^ 16) : (UScalar.cast .U16 k).val = k.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
end Refine.Ogive.Blocks
