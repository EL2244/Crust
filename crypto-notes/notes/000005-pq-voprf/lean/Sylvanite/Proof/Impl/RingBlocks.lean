import Sylvanite.Proof.Impl.RingDefs
import Sylvanite.Proof.Impl.Zq
/-! The loops of ring.rs, on blocks of residues. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

/-- `l` is `k` reduced blocks of `N` entries; entry `c` of block `i` is `g i c`. -/
structure Blocks (q N k : ℕ) (l : List U64) (g : ℕ → ℕ → ZMod q) : Prop where
  len : l.length = k * N
  red : Bd q l
  eq : ∀ i < k, ∀ c < N, vw q l (i * N + c) = g i c

theorem blk_le {i k N : ℕ} (h : i < k) : i * N + N ≤ k * N := by nlinarith

theorem vw_slice (q : ℕ) {l : List U64} {s e c : ℕ} (he : e ≤ l.length) (hc : s + c < e) :
    vw q (l.slice s e) c = vw q l (s + c) := by
  unfold vw; rw [List.getElem!_slice _ _ _ _ ⟨he, hc⟩]

theorem Bd.slice {B : ℕ} {l : List U64} (h : Bd B l) {s e : ℕ} (he : e ≤ l.length) :
    Bd B (l.slice s e) := by
  intro i hi
  rw [List.slice_length] at hi
  rw [List.getElem!_slice _ _ _ _ ⟨he, by omega⟩]; exact h _ (by omega)

theorem extend_slice_spec (v : alloc.vec.Vec U64) (s : Slice U64)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := s) (fun _ _ => rfl))
  rw [dif_pos h]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all

theorem extend_spec (v y : alloc.vec.Vec U64) (h : v.val.length + y.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v y.deref ⦃ r => r.val = v.val ++ y.val ⦄ := by
  have e : y.deref.val = y.val := by simp [alloc.vec.Vec.deref]
  exact e ▸ extend_slice_spec v y.deref (e ▸ h)

theorem Blocks.append {q N k : ℕ} {l r : List U64} {g} (h : Blocks q N k l g) (hl : r.length = N)
    (hr : Bd q r) (he : ∀ c < N, vw q r c = g k c) : Blocks q N (k + 1) (l ++ r) g := by
  have lo : ∀ t < l.length, (l ++ r)[t]! = l[t]! := fun t ht => by simp_lists
  have hi : ∀ c, (l ++ r)[l.length + c]! = r[c]! := fun c => by simp_lists
  refine ⟨by rw [List.length_append, h.len, hl]; ring, fun t ht => ?_, fun i hi' c hc => ?_⟩
  · rw [List.length_append] at ht
    by_cases c : t < l.length
    · rw [lo t c]; exact h.red t c
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      rw [hi]; exact hr u (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h1 | rfl
    · have := blk_le (N := N) h1
      rw [← h.eq i h1 c hc]; unfold vw; rw [lo _ (by rw [h.len]; omega)]
    · rw [← he c hc]; unfold vw; rw [← h.len, hi]

theorem Blocks.nil (q N : ℕ) (g) : Blocks q N 0 [] g :=
  ⟨by simp, fun i hi => by simp at hi, fun i hi => by omega⟩

/-- The loop body that replaces block `i` by its image under `f`. -/
def mapBody (f : Slice U64 → Result (Slice U64)) (n k : Usize) (v : Slice U64) (i : Usize) :
    Result (ControlFlow (Slice U64 × Usize) (Slice U64)) := do
  if i < k then
    let s ← i * n
    let e ← s + n
    let (s1, back) ← core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U64) v { start := s, «end» := e }
    let s2 ← f s1
    let i1 ← i + 1#usize
    .ok (.cont (back s2, i1))
  else .ok (.done v)

theorem map_blocks {q : ℕ} (f : Slice U64 → Result (Slice U64)) (n k : Usize) (v : Slice U64)
    (g : ℕ → ℕ → ZMod q) (hl : v.val.length = k.val * n.val) (hv : Bd q v.val)
    (hf : ∀ i < k.val, ∀ s : Slice U64, s.val.length = n.val → Bd q s.val →
      (∀ c < n.val, vw q s.val c = vw q v.val (i * n.val + c)) →
      f s ⦃ r => r.val.length = n.val ∧ Bd q r.val ∧ ∀ c < n.val, vw q r.val c = g i c ⦄) :
    loop (fun p : Slice U64 × Usize => mapBody f n k p.1 p.2) (v, 0#usize)
      ⦃ r => Blocks q n.val k.val r.val g ⦄ := by
  apply loop.spec_decr_nat (fun p : Slice U64 × Usize => k.val - p.2.val)
    (fun p => p.2.val ≤ k.val ∧ p.1.val.length = v.val.length ∧ Bd q p.1.val ∧
      (∀ i < p.2.val, ∀ c < n.val, vw q p.1.val (i * n.val + c) = g i c) ∧
      ∀ t, p.2.val * n.val ≤ t → p.1.val[t]! = v.val[t]!)
  · rintro ⟨x, j⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold mapBody
    split
    · have hj : j.val < k.val := by scalar_tac
      have b := blk_le (N := n.val) hj
      have := x.property
      step as ⟨s, hs⟩
      step as ⟨e, he⟩
      step as ⟨s1, back, a1, a2, a3⟩
      have := hf j.val hj s1 (by scalar_tac) (a1 ▸ h3.slice (by scalar_tac)) (fun c hc => by
        rw [a1, vw_slice q (by scalar_tac) (by scalar_tac), hs]; unfold vw; rw [h5 _ (by omega)])
      step with this as ⟨s2, c1, c2, c3⟩
      step as ⟨j1, hj1⟩
      rw [a3, Slice.setSlice!_val, hs, hj1]
      refine ⟨by omega, by rw [List.length_setSlice!, h2], fun t ht => ?_, fun i hi c hc => ?_,
        fun t ht => ?_, by omega⟩
      · rw [List.length_setSlice!] at ht
        by_cases c : t < j.val * n.val ∨ j.val * n.val + s2.val.length ≤ t
        · rw [List.getElem!_setSlice!_same _ _ _ _ c]; exact h3 t ht
        · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]; exact c2 _ (by omega)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h6 | rfl
        · have := blk_le (N := n.val) h6
          rw [← h4 i h6 c hc]; unfold vw; rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
        · rw [← c3 c hc]; unfold vw
          rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      · rw [add_mul, one_mul] at ht
        rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), h5 t (by omega)]
    · have : j.val = k.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h2.trans hl, h3, this ▸ h4⟩
  · exact ⟨by simp, rfl, hv, by simp, fun _ _ => rfl⟩

end Sylvanite.Impl
