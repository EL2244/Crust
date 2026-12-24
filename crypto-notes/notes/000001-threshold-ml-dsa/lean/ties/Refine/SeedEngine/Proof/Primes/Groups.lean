import Refine.SeedEngine.Proof.Primes.Base
/-! # The entries of groups modulo P -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Words.Primes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blend)
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

theorem getD_lanes {α : Type} (l : List α) (f : α → ℕ → Six) {n a : ℕ} (ha : a < 6) :
    (l.flatMap fun e => (List.range 6).map (f e)).getD (6 * n + a) 0 = if h : n < l.length then f l[n] a else 0 := by
  induction l generalizing n with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons]
    cases n with
    | zero => rw [List.getD_append _ _ _ _ (by simpa using ha), getD_range_map]; simp [ha]
    | succ n =>
      rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range, show 6 * (n + 1) + a - 6 = 6 * n + a by omega, ih]
      simp
variable {s : store.Store} {g : check.Groups prime.Six}
theorem left_past {n a : ℕ} (ha : a < 6) (h : g.entries.val.length ≤ n) : (leftP s g).getD (6 * n + a) 0 = 0 := by
  rw [leftP, getD_lanes _ _ ha, dif_neg (by omega)]
theorem right_past {n a : ℕ} (ha : a < 6) (h : g.entries.val.length ≤ n) : (rightP s g).getD (6 * n + a) 0 = 0 := by
  rw [rightP, getD_lanes _ _ ha, dif_neg (by omega)]
theorem lt_here {n s i m : ℕ} (hs : 0 < s) : m < upto (n - i) s ↔ m * s < n - i := by
  have h1 := le_mul_upto (n - i) hs
  have h2 := mul_upto_lt (n - i) hs
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : s * (m + 1) ≤ s * upto (n - i) s := Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ, Nat.mul_comm s m] at this; omega
  · exact Nat.lt_of_mul_lt_mul_left (a := s) (by rw [Nat.mul_comm s m]; omega)

/-- What the loops read of entry number n: the lanes of its two groups and its weight. -/
structure Read (s : store.Store) (g : check.Groups prime.Six) (n : ℕ) (e : check.Entry) : Prop where
  weight : e.weight.val < g.weights.val.length
  left : check.primes.lanes s e.left e.group ⦃ r => RedP r.val ∧ ∀ a < 6,
    (elsSix g.weights.val).getD e.weight.val 0 * genS ^ a * inSix (resP r.val[a]!) = (leftP s g).getD (6 * n + a) 0 ⦄
  right : check.primes.lanes s e.right e.group ⦃ r => RedP r.val ∧ ∀ a < 6, inSix (resP r.val[a]!) = (rightP s g).getD (6 * n + a) 0 ⦄
theorem entry_at {β : Type} (h : GroupsP s g) (m i : Usize) (hn : m.val * g.size.val + i.val < g.entries.val.length)
    {f : check.Entry → Result β} {post : β → Prop} (hf : ∀ e, Read s g (m.val * g.size.val + i.val) e → f e ⦃ post ⦄) :
    (do let a ← m * g.size; let b ← a + i
        let e ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) g.entries b; f e) ⦃ post ⦄ := by
  have := g.entries.property
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [e2] at e3
  refine spec_bind (alloc.vec.Vec.index_usize_spec _ i3 (by show _ < g.entries.val.length; omega)) fun y ey => hf y ?_
  have ey : y = g.entries.val[m.val * g.size.val + i.val] := by simp only [ey, e3]
  obtain ⟨⟨_, -, g1, g1'⟩, ⟨_, -, g2, g2'⟩, g3⟩ := h.entries y (ey ▸ List.getElem_mem hn)
  refine ⟨g3, spec_mono (lanes_spec _ _ g1 g1'.le) fun r hr => ⟨hr.1, fun a ha => ?_⟩,
    spec_mono (lanes_spec _ _ g2 g2'.le) fun r hr => ⟨hr.1, fun a ha => ?_⟩⟩
  · rw [leftP, getD_lanes _ _ ha, dif_pos hn, ← ey, hr.2 a ha]; rfl
  · rw [rightP, getD_lanes _ _ ha, dif_pos hn, ← ey, hr.2 a ha]; rfl
/-- The entries at place i of the blocks. -/
theorem here_spec {β : Type} (h : GroupsP s g) (i : Usize) (hi : i.val < g.size.val) {f : Usize → Result β} {post : β → Prop}
    (hf : ∀ here : Usize, here.val ≤ 8 → (∀ m, m < here.val ↔ m * g.size.val + i.val < g.entries.val.length) → f here ⦃ post ⦄) :
    (do let a ← g.entries.len - i; let here ← core.num.Usize.div_ceil a g.size; f here) ⦃ post ⦄ := by
  have k1 := upto_le g.entries.val.length (b := 8) (by omega)
  have k2 := le_mul_upto g.entries.val.length (b := 8) (by omega)
  rw [← h.size.1] at k1 k2
  have le : g.entries.len.val = g.entries.val.length := by simp
  step as ⟨a, ea⟩
  refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by omega)) fun here eh => ?_
  have eh : here.val = upto (g.entries.val.length - i.val) g.size.val := by rw [eh, ea, le]; rfl
  exact hf here (eh ▸ upto_le_of (by omega) (by omega)) fun m => by rw [eh, lt_here (by omega)]; omega

end Refine.SeedEngine.Batch.Words.Primes
