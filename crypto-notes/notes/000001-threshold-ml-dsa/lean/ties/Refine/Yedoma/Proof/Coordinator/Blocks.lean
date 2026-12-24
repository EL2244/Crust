import Refine.Yedoma.Proof.Coordinator.Fair
/-! # Lists that are made class by class -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Rust yedoma Classical
variable {α : Type}

/-- For each class c, the items f c 0 to f c (m c - 1). -/
def blocks (m : List ℕ) (f : ℕ → ℕ → α) : List α := (List.range m.length).flatMap fun c => (List.range m[c]!).map (f c)
theorem blocks_cons (a : ℕ) (m : List ℕ) (f : ℕ → ℕ → α) :
    blocks (a :: m) f = (List.range a).map (f 0) ++ blocks m fun c => f (c + 1) := by
  simp [blocks, List.range_succ_eq_map, List.flatMap_map]
theorem blocks_length (m : List ℕ) (f : ℕ → ℕ → α) : (blocks m f).length = m.sum := by
  induction m generalizing f with
  | nil => rfl
  | cons a m ih => simp [blocks_cons, ih]
theorem blocks_at (m : List ℕ) (f : ℕ → ℕ → α) {c r : ℕ} (hc : c < m.length) (hr : r < m[c]!) :
    (blocks m f)[(m.take c).sum + r]? = some (f c r) := by
  induction m generalizing f c with
  | nil => simp at hc
  | cons a m ih =>
    rw [blocks_cons]
    cases c with
    | zero =>
      have : r < a := by simpa using hr
      rw [List.getElem?_append_left (by simpa using this)]; simp [this]
    | succ c =>
      rw [List.getElem?_append_right (by simp; omega)]
      have := ih (fun c => f (c + 1)) (c := c) (by simpa using hc) (by simpa using hr)
      simpa [Nat.add_assoc] using this
theorem blocks_place (m : List ℕ) {k : ℕ} (h : k < m.sum) : ∃ c < m.length, ∃ r < m[c]!, k = (m.take c).sum + r := by
  induction m generalizing k with
  | nil => simp at h
  | cons a m ih =>
    by_cases hk : k < a
    · exact ⟨0, by simp, k, by simpa using hk, by simp⟩
    · obtain ⟨c, hc, r, hr, e⟩ := ih (k := k - a) (by simp at h; omega)
      exact ⟨c + 1, by simpa using hc, r, by simpa using hr, by simp; omega⟩
theorem place_lt (m : List ℕ) {c r : ℕ} (hc : c < m.length) (hr : r < m[c]!) : (m.take c).sum + r < m.sum := by
  have := List.getElem?_eq_some_iff.1 (blocks_at m (fun _ _ => ()) hc hr)
  simpa [blocks_length] using this.1
theorem place_inj (m : List ℕ) {c r c' r' : ℕ} (hc : c < m.length) (hr : r < m[c]!) (hc' : c' < m.length) (hr' : r' < m[c']!)
    (e : (m.take c).sum + r = (m.take c').sum + r') : c = c' ∧ r = r' := by
  have a := blocks_at m Prod.mk hc hr
  rw [e, blocks_at m Prod.mk hc' hr'] at a
  simpa [eq_comm] using a
theorem mem_blocks {m : List ℕ} {f : ℕ → ℕ → α} {x : α} : x ∈ blocks m f ↔ ∃ c < m.length, ∃ r < m[c]!, f c r = x := by
  simp only [blocks, List.mem_flatMap, List.mem_range, List.mem_map]
theorem blocks_nodup (m : List ℕ) : (blocks m Prod.mk).Nodup := by
  refine List.nodup_iff_getElem?_ne_getElem?.2 fun i j hij hj e => ?_
  rw [blocks_length] at hj
  obtain ⟨c, hc, r, hr, rfl⟩ := blocks_place m (k := i) (by omega)
  obtain ⟨c', hc', r', hr', rfl⟩ := blocks_place m hj
  rw [blocks_at _ _ hc hr, blocks_at _ _ hc' hr'] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  omega
theorem blocks_map {β : Type} (m : List ℕ) (f : ℕ → ℕ → α) (g : α → β) : (blocks m f).map g = blocks m fun c r => g (f c r) := by
  simp [blocks, List.map_flatMap, Function.comp_def]
theorem replicate_blocks (m : List ℕ) (f : ℕ → α) :
    ((List.range m.length).flatMap fun c => List.replicate m[c]! (f c)) = blocks m fun c _ => f c := by
  simp [blocks]
theorem pair_at {β : Type} (l : List α) (f g : α → β) {k : ℕ} {x : α} (h : l[k]? = some x) :
    (l.flatMap fun a => [f a, g a])[2 * k]? = some (f x) ∧ (l.flatMap fun a => [f a, g a])[2 * k + 1]? = some (g x) := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simpa [Nat.mul_succ] using ih (k := k) (by simpa using h)
theorem and_eq_of_none {a b : U32} (h : a &&& ~~~b = 0#u32) : a &&& b = a := by
  have h' : a.bv &&& ~~~b.bv = 0#32 := congrArg (·.bv) h
  apply UScalar.eq_of_val_eq
  show (a.bv &&& b.bv).toNat = a.bv.toNat
  congr 1
  ext i hi
  have := congrArg (·[i]) h'
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at this ⊢
  revert this
  cases a.bv[i] <;> cases b.bv[i] <;> simp

end Refine.Yedoma.Proof.Coordinator
