import Refine.Yedoma.Proof.Coordinator.Needs
/-! # Small loops of the coordinator -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)
variable {α β : Type}

theorem wide (hw : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, hw]
theorem lastWith_concat (p : α → Prop) (l : List α) (x : α) : lastWith p (l ++ [x]) = if p x then some l.length else lastWith p l := by
  have e : (List.range l.length).filter (fun i => ∃ y ∈ (l ++ [x])[i]?, p y) = (List.range l.length).filter fun i => ∃ y ∈ l[i]?, p y :=
    List.filter_congr fun i hi => by rw [List.getElem?_append_left (List.mem_range.1 hi)]
  simp only [lastWith, List.length_append, List.length_singleton, List.range_succ, List.filter_append, e]
  by_cases h : p x <;> simp [h]
theorem take_map_succ (f : α → β) {l : List α} {i : ℕ} (h : i < l.length) : (l.map f).take (i + 1) = (l.map f).take i ++ [f l[i]] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]; simp
theorem swapOut_map (f : α → β) (l : List α) (i : ℕ) : swapOut (l.map f) i = (swapOut l i).map f := by
  unfold swapOut
  rw [List.getLast?_map]
  cases l.getLast? <;> simp [List.map_dropLast, List.map_set]
theorem swap_remove_spec (A : Type) (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.swap_remove A v i ⦃ x w => x = v.val[i.val] ∧ w.val = swapOut v.val i.val ⦄ := by
  have : v.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp [alloc.vec.Vec.swap_remove, h, swapOut, List.getLast?_eq_some_getLast this]
theorem swapOut_le (l : List α) (i : ℕ) : (swapOut l i).length ≤ l.length := by
  unfold swapOut; cases l.getLast? <;> simp
theorem take_vec [Engine] (v : alloc.vec.Vec α) :
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault α) v = ok (v, alloc.vec.Vec.new α) := by
  simp [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
theorem low_bit {x a b : U32} {j : ℕ} (ha : a.val = x.val >>> j) (hb : b.val = (a &&& 1#u32).val) :
    b.val = (x.val.testBit j).toNat := by
  rw [hb, UScalar.val_and, ha]
  simp [Nat.testBit, Nat.and_comm, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x.val >>> j) with h | h <;> simp [h]
theorem bit_one {x a b : U32} {j : ℕ} (ha : a.val = x.val >>> j) (hb : b.val = (a &&& 1#u32).val) : b = 1#u32 ↔ x.val.testBit j := by
  rw [UScalar.eq_equiv, low_bit ha hb]; cases x.val.testBit j <;> simp

theorem within_eq (x : items.Name) (g : Option Tag) : coordinator.within x g = ok (decide (g = some x.batch)) := by
  cases g <;> simp [coordinator.within, array_eq, eq_comm]
theorem carries_spec (l : Slice (items.Name × profile.Kind)) (x : coordinator.Known) :
    coordinator.carries l x ⦃ r => (r = true ↔ (Name.of x.name, x.kind) ∈ l.val.map fun a => (Name.of a.1, a.2)) ⦄ := by
  unfold coordinator.carries coordinator.carries_loop
  refine index_loop _ (fun j b => b = true ↔ (Name.of x.name, x.kind) ∈ (l.val.map fun a => (Name.of a.1, a.2)).take j) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro j it it' b hj e h
    have hj : j.val < l.val.length := by simpa using hj
    simp only [coordinator.carries_loop.body, e, bind_tc_ok]
    step as ⟨n, k, hn⟩
    step as ⟨b0, h0⟩
    step as ⟨n', k', hn'⟩
    step as ⟨b1, h1⟩
    refine ⟨_, rfl, ?_⟩
    rw [take_map_succ _ hj, ← hn]
    obtain ⟨-, rfl⟩ := Prod.mk.inj (hn.trans hn'.symm)
    simp only [Bool.or_eq_true, Bool.and_eq_true, h, h0, h1, List.mem_append, List.mem_singleton, Prod.mk.injEq]
    exact or_congr .rfl (and_congr eq_comm eq_comm)
  · intro it it' b e h
    simp only [coordinator.carries_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by simpa [← List.map_take] using h⟩
theorem ahead_of_spec (hw : Words64) (k : core.marker.Copy α) (hk : ∀ x, k.cloneInst.clone x = ok x) (a b : Slice α)
    (h : a.val.length + b.val.length < 2 ^ 60) : coordinator.ahead_of k a b ⦃ r => r.val = a.val.reverse ++ b.val ⦄ := by
  have M := wide hw
  unfold coordinator.ahead_of coordinator.ahead_of_loop
  step as ⟨n, hn⟩
  have : loop (fun (x : Span × alloc.vec.Vec α) => coordinator.ahead_of_loop.body a x.1 x.2)
      (⟨0#usize, a.len⟩, alloc.vec.Vec.with_capacity α n) ⦃ r => r.val = a.val.reverse ⦄ := by
    refine index_loop _ (fun j v => v.val = a.val.reverse.take j) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' v hj e hv
      have hj : j.val < a.val.length := by simpa using hj
      have : v.val.length ≤ j.val := by rw [hv]; simp
      simp only [coordinator.ahead_of_loop.body, e, bind_tc_ok]
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨t, ht⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by simpa using hj), hw, hv, ht, List.getElem_reverse]
      congr 3; scalar_tac
    · intro it it' v e hv
      simp only [coordinator.ahead_of_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩
  step with this as ⟨v, hv⟩
  exact spec_mono (extend_spec' _ hk v b (by rw [hv]; simp; omega)) fun r hr => by rw [hr, hv]
theorem listed_spec (hw : Words64) (stale : Slice (items.Name × U32)) (n j : Usize) (hn : n.val ≤ stale.val.length) (h : n.val ≤ 4096)
    (hj : j.val < 32) : coordinator.listed stale n j ⦃ r => bytes r.val =
      (((stale.val.map fun x => (Name.of x.1, x.2)).take n.val).filter (·.2.val.testBit j.val)).flatMap (·.1.short) ⦄ := by
  unfold coordinator.listed coordinator.listed_loop
  refine index_loop _ (fun i v => v.val.length ≤ 10 * i ∧ bytes v.val =
    (((stale.val.map fun x => (Name.of x.1, x.2)).take i).filter (·.2.val.testBit j.val)).flatMap (·.1.short)) _ _ _ _
    (by simp) (by simp [bytes]) ?_ ?_
  · rintro i it it' v hi e ⟨hl, hv⟩
    simp only [coordinator.listed_loop.body, e, bind_tc_ok]
    step as ⟨x, U, hx⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [take_map_succ _ (by omega), ← hx, List.filter_append, List.flatMap_append, ← hv]
    split
    · next q =>
      have q := (bit_one ha hb).1 q
      step as ⟨x', U', hx'⟩
      obtain ⟨rfl, -⟩ := Prod.mk.inj (hx.trans hx'.symm)
      step with (poolReads hw).2.2.1 v x (by omega) as ⟨w, hw⟩
      refine ⟨_, rfl, ?_, by simp [hw, q]⟩
      have := congrArg List.length hw
      simp [bytes, Name.short] at this
      omega
    · next q =>
      rw [bit_one ha hb] at q
      exact spec_of_eq rfl ⟨_, rfl, by omega, by simp [q]⟩
  · rintro it it' v e ⟨-, hv⟩
    simp only [coordinator.listed_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, hv⟩

end Refine.Yedoma.Proof.Coordinator
