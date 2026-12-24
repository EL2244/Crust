import Refine.LargeEngine.Proof.Keys.Base
/-! # The groups of a holder -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The place of x among the holders other than j. -/
def rank (j x : ℕ) : ℕ := if j < x then x - 1 else x
theorem groupsOf_succ (n j : ℕ) : groupsOf (n + 1) j = groupsOf n j ++ if n = j then [] else (others n j).map fun a => triple3 a n j := by
  rw [groupsOf, others_succ, List.flatMap_append]; split <;> simp [groupsOf]
theorem groups_twice (n j : ℕ) : 2 * (groupsOf n j).length = rank j n * (rank j n - 1) := by
  induction n with
  | zero => simp [groupsOf, rank]
  | succ n ih =>
    rw [groupsOf_succ, List.length_append, Nat.mul_add, ih]
    split <;> rename_i c
    · simp [rank, c]
    · rw [List.length_map, others_length, show rank j (n + 1) = rank j n + 1 by unfold rank; split_ifs <;> omega, ← rank]
      cases rank j n <;> simp; ring
theorem groups_count {n j : ℕ} (h : j < n) : 2 * (groupsOf n j).length = (n - 1) * (n - 2) := by rw [groups_twice, rank, if_pos h]; rfl
theorem mem_groups {n j : ℕ} {G : List ℕ} : G ∈ groupsOf n j ↔ ∃ a b, a < b ∧ b < n ∧ a ≠ j ∧ b ≠ j ∧ G = triple3 a b j := by
  simp only [groupsOf, List.mem_flatMap, List.mem_map, mem_others]
  exact ⟨fun ⟨b, ⟨h1, h2⟩, a, ⟨h3, h4⟩, e⟩ => ⟨a, b, h3, h1, h4, h2, e.symm⟩, fun ⟨a, b, h3, h1, h4, h2, e⟩ => ⟨b, ⟨h1, h2⟩, a, ⟨h3, h4⟩, e.symm⟩⟩
theorem triple_inj {a b a' b' j : ℕ} (h : a < b) (h' : a' < b') (e : triple3 a b j = triple3 a' b' j) : a = a' ∧ b = b' := by
  simp only [triple3, List.cons.injEq, and_true] at e; omega
theorem others_split {a b j : ℕ} (h : a < b) (ne : a ≠ j) : ∃ s, others b j = others a j ++ a :: s := by
  induction h with
  | refl => exact ⟨[], by rw [others_succ, if_neg ne]⟩
  | step _ ih => obtain ⟨s, e⟩ := ih; exact ⟨_, by rw [others_succ, e, List.append_assoc, List.cons_append]⟩
/-- The place of a group in the list. -/
theorem groups_place {n j a b : ℕ} (h : a < b) (hb : b < n) (ha : a ≠ j) (hb' : b ≠ j) :
    (groupsOf n j).idxOf (triple3 a b j) = rank j b * (rank j b - 1) / 2 + rank j a := by
  obtain ⟨s, e⟩ := others_split hb hb'
  obtain ⟨s', e'⟩ := others_split h ha
  have no : triple3 a b j ∉ groupsOf b j ++ (others a j).map fun a => triple3 a b j := by
    simp only [List.mem_append, mem_groups, List.mem_map, mem_others, not_or]
    exact ⟨fun ⟨x, y, h1, h2, _, _, e⟩ => by have := triple_inj h h1 e; omega, fun ⟨x, ⟨h1, _⟩, e⟩ => by have := triple_inj (h1.trans h) h e; omega⟩
  have : groupsOf n j = (groupsOf b j ++ (others a j).map fun a => triple3 a b j) ++ triple3 a b j ::
      ((s'.map fun a => triple3 a b j) ++ s.flatMap fun b => (others b j).map fun a => triple3 a b j) := by
    rw [groupsOf, e, List.flatMap_append, List.flatMap_cons, ← groupsOf, e']; simp
  rw [this, List.idxOf_append_of_notMem no, List.idxOf_cons_self, List.length_append, List.length_map, others_length, ← groups_twice, ← rank]
  omega

variable [W : Fact Words64]
theorem of_inner (j b e : Usize) (out : alloc.vec.Vec (Array U8 3#usize)) (hj : j.val < 256) (hb : b.val < 256) (he : e.val ≤ b.val)
    (ho : out.val.length < 2 ^ 20) : groups.of_loop0_loop0 ⟨0#usize, e⟩ j out b ⦃ r => r.val.length ≤ out.val.length + e.val ∧
      r.val.map (fun g => nats g.val) = out.val.map (fun g => nats g.val) ++ (others e.val j.val).map fun a => triple3 a b.val j.val ⦄ := by
  have := umax
  unfold groups.of_loop0_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec (Array U8 3#usize)) => x.val.length ≤ out.val.length + i ∧
    x.val.map (fun g => nats g.val) = out.val.map (fun g => nats g.val) ++ (others i j.val).map fun a => triple3 a b.val j.val) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro a it it' x ha e' ⟨h1, h2⟩
    simp only [groups.of_loop0_loop0.body, e', bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨low, hl⟩
    step as ⟨high, hh⟩
    have hl : low.val = min a.val j.val := by rw [hl]; simp
    have hh : high.val = max b.val j.val := by rw [hh]; simp
    split <;> rename_i c
    · have c : a.val ≠ j.val := by scalar_tac
      step as ⟨i1, h1'⟩
      step as ⟨i2, h2'⟩
      step with Usize.sub_spec (x := i2) (y := low) (by omega) as ⟨i3, h3'⟩
      step with Usize.sub_spec (x := i3) (y := high) (by omega) as ⟨i4, h4'⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, by simp [hy]; omega, ?_⟩
      have cast (z : Usize) (h : z.val < 256) : (UScalar.cast .U8 z).val = z.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
      rw [hy, List.map_append, h2, others_succ, if_neg c, List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, Array.make, nats, Array.from_val, triple3, cast low (by omega), cast i4 (by omega), cast high (by omega)]
      rw [h4', h3', h2', h1', hl, hh]
    · have c : a.val = j.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [h2, others_succ, if_pos c, List.append_nil]⟩
  · rintro it it' x e' h
    simp only [groups.of_loop0_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem of_spec (n j : Usize) (h : 2 ≤ n.val) (h' : n.val ≤ 256) (hj : j.val < n.val) : groups.of n j ⦃ r =>
    r.val.map (fun g => nats g.val) = groupsOf n.val j.val ∧ 2 * r.val.length = (n.val - 1) * (n.val - 2) ⦄ := by
  have := umax
  unfold groups.of
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with Usize.mul_spec (x := a) (y := b) (by have := Nat.mul_le_mul (show a.val ≤ 256 by omega) (show b.val ≤ 256 by omega); scalar_tac) as ⟨c, hc⟩
  step as ⟨d, hd⟩
  unfold groups.of_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec (Array U8 3#usize)) => x.val.length ≤ 256 * i ∧
    x.val.map (fun g => nats g.val) = groupsOf i j.val) _ _ _ _ (by simp) (by simp [groupsOf]) ?_ ?_
  · rintro b it it' x hb e ⟨h1, h2⟩
    simp only [groups.of_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    split <;> rename_i c <;> simp only [bind_tc_ok]
    · step with of_inner j b 0#usize x (by omega) (by omega) (by simp) (by omega) as ⟨y, y1, y2⟩
      exact ⟨_, rfl, by simp at y1; omega, by rw [y2, h2, groupsOf_succ, if_pos (congrArg _ c)]; simp⟩
    · step with of_inner j b b x (by omega) (by omega) le_rfl (by omega) as ⟨y, y1, y2⟩
      exact ⟨_, rfl, by omega, by rw [y2, h2, groupsOf_succ, if_neg (by scalar_tac)]⟩
  · rintro it it' x e ⟨-, h2⟩
    simp only [groups.of_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2, by rw [← groups_count hj, ← h2, List.length_map]⟩

end Refine.LargeEngine.Proof.Pairs
