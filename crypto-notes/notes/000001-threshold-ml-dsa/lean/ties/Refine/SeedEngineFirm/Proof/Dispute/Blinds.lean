import Refine.SeedEngineFirm.Proof.Dispute.Base
import Refine.SeedEngineFirm.Proof.Slots.Steps
/-! # The blinds of a test, in the order of the claims -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Field R T} {P : Plan} {t : Test}

/-- The wires of a list by slot, with their slots, and their blinds from a place on. -/
def cellsOf (l : List (Option Wire)) : List (ℕ × ℕ) := l.zipIdx.filterMap fun a => a.1.map (·.val, a.2)
def onBlinds (l : List (Option Wire)) (i first : ℕ) (parts : Prop) : List Blind := (cellsOf l).mapIdx fun k a =>
  if parts then (⟨a.1, i, a.2, first + 2 * k, some (first + 2 * k + 1)⟩ : Blind) else ⟨a.1, i, a.2, first + k, none⟩
def lastBlinds (t : Test) (l : List Last) : List Blind :=
  l.mapIdx fun k a => ⟨a.blind.val, k, a.slot.val, 1 + tested t + 2 * k + 1, some (1 + tested t + 2 * k)⟩
/-- The places at which the blinds of rows and of the gap start, and the number of all claims. -/
def rowsFrom (t : Test) : ℕ := 1 + tested t + 2 * t.lasts.val.length
def gapFrom (t : Test) : ℕ := rowsFrom t + (if t.levels.val = [] then 1 else 2) * (cellsOf t.rows.val).length
def claimsOf (t : Test) : ℕ := 1 + tested t + ((blinds t).map fun b => if b.part = none then 1 else 2).sum
theorem onBlinds_length (l i first parts) : (onBlinds l i first parts).length = (cellsOf l).length := by simp [onBlinds]
theorem blinds_eq (t : Test) : blinds t = lastBlinds t t.lasts.val ++ onBlinds t.rows.val t.lasts.val.length (rowsFrom t) (t.levels.val ≠ []) ++
    onBlinds t.gap.val (tested t - 1) (gapFrom t) True := by
  rw [gapFrom, ← onBlinds_length _ t.lasts.val.length (rowsFrom t) (t.levels.val ≠ [])]; rfl
theorem cells_succ {l : List (Option Wire)} {k : ℕ} (h : k < l.length) :
    cellsOf (l.take (k + 1)) = cellsOf (l.take k) ++ l[k].toList.map (·.val, k) := by
  rw [List.take_succ_eq_append_getElem h, cellsOf, List.zipIdx_append, List.filterMap_append]
  congr 1
  cases l[k] <;> simp [Nat.min_eq_left h.le]
theorem cells_le (l : List (Option Wire)) : (cellsOf l).length ≤ l.length := (List.length_filterMap_le ..).trans (by simp)
theorem mem_cells {l : List (Option Wire)} {a} (m : a ∈ cellsOf l) : a.2 < l.length ∧ ∃ w, some w ∈ l ∧ w.val = a.1 := by
  obtain ⟨⟨o, k⟩, m', e⟩ := List.mem_filterMap.1 m
  obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨h, e⟩ := List.mem_zipIdx' m'
  exact ⟨h, w, e ▸ List.getElem_mem h, rfl⟩
theorem cells_rise (l : List (Option Wire)) : (cellsOf l).Pairwise (·.2 < ·.2) := by
  refine List.Pairwise.filterMap (R := (·.2 < ·.2)) _ (fun a b h x ex y ey => ?_) ?_
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ex
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ey
    exact h
  · exact List.pairwise_iff_getElem.2 fun i j _ _ h => by simpa using h
theorem mem_on {l i first parts b} (m : b ∈ onBlinds l i first parts) : ∃ k < (cellsOf l).length, ∃ a ∈ cellsOf l, b.wire = a.1 ∧ b.tested = i ∧
    b.slot = a.2 ∧ if parts then b.place = first + 2 * k ∧ b.part = some (first + 2 * k + 1) else b.place = first + k ∧ b.part = none := by
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 m
  refine ⟨k, hk, _, List.getElem_mem hk, ?_⟩
  by_cases p : parts <;> simp [p]
theorem mem_last {l : List Last} {b} (m : b ∈ lastBlinds t l) : ∃ k, ∃ h : k < l.length,
    b = ⟨l[k].blind.val, k, l[k].slot.val, 1 + tested t + 2 * k + 1, some (1 + tested t + 2 * k)⟩ := by
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 m
  exact ⟨k, hk, rfl⟩
theorem sum_same {α : Type} {l : List α} {f : α → ℕ} {n : ℕ} (h : ∀ a ∈ l, f a = n) : (l.map f).sum = n * l.length := by
  rw [List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
theorem claims_eq (t : Test) : claimsOf t = gapFrom t + 2 * (cellsOf t.gap.val).length := by
  rw [claimsOf, blinds_eq, List.map_append, List.map_append, List.sum_append, List.sum_append,
    sum_same (n := 2) fun b m => by obtain ⟨k, _, rfl⟩ := mem_last m; rfl,
    sum_same (n := if t.levels.val = [] then 1 else 2) fun b m => by
      obtain ⟨_, -, _, -, -, -, -, e⟩ := mem_on m
      by_cases c : t.levels.val = [] <;> simp_all,
    sum_same (n := 2) fun b m => by obtain ⟨_, -, _, -, -, -, -, e⟩ := mem_on m; simp_all, onBlinds_length, onBlinds_length, gapFrom, rowsFrom]
  simp [lastBlinds]; omega
theorem tested_le (ht : Slots.TestOk C P t) : tested t ≤ 34 := by
  have := ht.lasts_le
  unfold tested; split <;> split <;> omega
theorem lists_le (ht : Slots.TestOk C P t) : t.rows.val.length ≤ P.terms.slots.val ∧ t.gap.val.length ≤ P.terms.slots.val ∧ P.terms.slots.val ≤ 31 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := ht.plan.1
  refine ⟨?_, ?_, by omega⟩
  · rcases (ht.blinds t.rows.val (by simp)).1 with e | e <;> simp [e]
  · rcases (ht.blinds t.gap.val (by simp)).1 with e | e <;> simp [e]
theorem claims_le (ht : Slots.TestOk C P t) : claimsOf t ≤ 300 := by
  have := tested_le ht; have := ht.lasts_le; have := lists_le ht
  have := cells_le t.rows.val; have := cells_le t.gap.val
  rw [claims_eq, gapFrom, rowsFrom]; split <;> omega
/-- Each blind has its places among the claims, and is one whole value in a slot. -/
theorem blinds_ok (ht : Slots.TestOk C P t) {b} (m : b ∈ blinds t) : b.place < claimsOf t ∧ (∀ k ∈ b.part, k < claimsOf t) ∧ b.tested < tested t ∧
    b.slot < P.terms.slots.val ∧ IsWire P b.wire C.whole 1 := by
  obtain ⟨l1, l2, -⟩ := lists_le ht
  rw [claims_eq, gapFrom, rowsFrom]
  rw [blinds_eq, List.mem_append, List.mem_append] at m
  rcases m with (m | m) | m
  · obtain ⟨k, hk, rfl⟩ := mem_last m
    obtain ⟨h1, -, h2, -⟩ := ht.lasts.2.2.2 _ (List.getElem_mem hk)
    exact ⟨by simp only; omega, fun j e => by obtain rfl := Option.some.inj e; omega, by simp only [tested]; omega, h1, h2⟩
  · obtain ⟨k, hk, a, ma, e1, e2, e3, e⟩ := mem_on m
    obtain ⟨h1, w, mw, ew⟩ := mem_cells ma
    have ne : t.rows.val ≠ [] := List.ne_nil_of_mem mw
    refine ⟨?_, fun j ej => ?_, by simp only [e2, tested, if_neg ne]; omega, by omega, e1 ▸ ew ▸ (ht.blinds t.rows.val (by simp)).2 w mw⟩ <;>
      by_cases c : t.levels.val = [] <;> simp only [c, rowsFrom, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false] at e ⊢
    exacts [by omega, by omega, by simp [e.2] at ej, by rw [e.2] at ej; obtain rfl := Option.some.inj ej; omega]
  · obtain ⟨k, hk, a, ma, e1, e2, e3, e⟩ := mem_on m
    obtain ⟨h1, w, mw, ew⟩ := mem_cells ma
    have ne : t.gap.val ≠ [] := List.ne_nil_of_mem mw
    simp only [if_true, gapFrom, rowsFrom] at e
    exact ⟨by omega, fun j ej => by rw [e.2] at ej; obtain rfl := Option.some.inj ej; omega, by simp only [e2, tested, if_neg ne]; omega, by omega,
      e1 ▸ ew ▸ (ht.blinds t.gap.val (by simp)).2 w mw⟩
theorem on_apart (l i first parts) : (onBlinds l i first parts).Pairwise fun a b => ¬ (a.tested = b.tested ∧ a.slot = b.slot) := by
  refine List.pairwise_iff_getElem.2 fun j k hj hk h => ?_
  have := List.pairwise_iff_getElem.1 (cells_rise l) j k (by simpa [onBlinds] using hj) (by simpa [onBlinds] using hk) h
  by_cases p : parts <;> simp [onBlinds, p] <;> omega
/-- No two blinds share their tested wire and their slot. -/
theorem blinds_apart (t : Test) : (blinds t).Pairwise fun a b => ¬ (a.tested = b.tested ∧ a.slot = b.slot) := by
  have gap : ∀ b ∈ onBlinds t.gap.val (tested t - 1) (gapFrom t) True, b.tested = t.lasts.val.length + if t.rows.val = [] then 0 else 1 := fun b m => by
    obtain ⟨k, hk, a, ma, -, e2, -⟩ := mem_on m
    obtain ⟨-, w, mw, -⟩ := mem_cells ma
    rw [e2, tested, if_neg (List.ne_nil_of_mem mw)]; omega
  rw [blinds_eq, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨List.pairwise_iff_getElem.2 fun j k _ _ h => by simp [lastBlinds]; omega, on_apart .., fun a ma b mb => ?_⟩, on_apart .., fun a ma b mb => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_last ma
    obtain ⟨_, -, _, -, -, e, -⟩ := mem_on mb
    simp only [e]; omega
  · rw [gap b mb]
    rcases List.mem_append.1 ma with ma | ma
    · obtain ⟨k, hk, rfl⟩ := mem_last ma
      simp only; omega
    · obtain ⟨k, hk, c, mc, -, e, -⟩ := mem_on ma
      obtain ⟨-, w, mw, -⟩ := mem_cells mc
      rw [e, if_neg (List.ne_nil_of_mem mw)]; omega
/-- The places of the left sides. -/
theorem lefts_eq (t : Test) : ((blinds t).flatMap fun b => if b.tested < t.lasts.val.length then b.part.toList else []) =
    (List.range t.lasts.val.length).map fun k => 1 + tested t + 2 * k := by
  have none : ∀ l i first parts, (∀ a ∈ cellsOf l, t.lasts.val.length ≤ i) →
      ((onBlinds l i first parts).flatMap fun b => if b.tested < t.lasts.val.length then b.part.toList else []) = [] := fun l i first parts h =>
    List.flatMap_eq_nil_iff.2 fun b m => by
      obtain ⟨_, -, a, ma, -, e, -⟩ := mem_on m
      rw [e, if_neg (not_lt.2 (h a ma))]
  rw [blinds_eq, List.flatMap_append, List.flatMap_append, none _ _ _ _ fun _ _ => le_rfl, none _ _ _ _ fun a ma => by
    obtain ⟨-, w, mw, -⟩ := mem_cells ma
    rw [tested, if_neg (List.ne_nil_of_mem mw)]; omega, List.append_nil, List.append_nil,
    List.flatMap_congr (g := fun b => [1 + tested t + 2 * b.tested]) fun b m => by obtain ⟨k, hk, rfl⟩ := mem_last m; simp [hk], ← List.map_eq_flatMap]
  exact List.ext_getElem (by simp [lastBlinds]) fun k _ _ => by simp [lastBlinds]

/-! ## The code -/
def blindOf (b : walk.start.Blind) : Blind := ⟨b.wire.val, b.tested.val, b.slot.val, b.at.val, b.part.map (·.val)⟩
theorem cast_not (l : List (Option Wire)) : (UScalar.cast_fromBool .Usize (decide ¬ l.isEmpty = true)).val = if l = [] then 0 else 1 := by
  cases l <;> simp
theorem tested_spec (W : Words64) (ht : Slots.TestOk C P t) : walk.start.tested t ⦃ r => r.val = tested t ⦄ := by
  have := umax W
  have := ht.lasts_le
  have a := cast_not t.rows.val
  have b := cast_not t.gap.val
  unfold walk.start.tested tested
  simp only [alloc.vec.Vec.is_empty, lift, bind_tc_ok]
  refine spec_bind (Usize.add_spec (by rw [a, vec_len_val]; split <;> omega)) fun i ei => ?_
  rw [a, vec_len_val] at ei
  refine spec_mono (Usize.add_spec (by rw [b, ei]; split <;> split <;> omega)) fun r er => by rw [er, b, ei]
theorem add_blinds_spec (W : Words64) (out : alloc.vec.Vec walk.start.Blind) (l : Slice (Option Wire)) (i : Usize) (parts : Bool) {p : Prop}
    (hp : parts = true ↔ p) (a : Usize) (hl : l.val.length ≤ 32) (ho : out.val.length ≤ 100) (ha : a.val ≤ 300) :
    walk.start.add_blinds out l i parts a ⦃ a' out' => out'.val.map blindOf = out.val.map blindOf ++ onBlinds l.val i.val a.val p ∧
      a'.val = a.val + (if p then 2 else 1) * (cellsOf l.val).length ⦄ := by
  have := umax W
  unfold walk.start.add_blinds walk.start.add_blinds_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec walk.start.Blind × Usize) => s.1.val.map blindOf = out.val.map blindOf ++
    onBlinds (l.val.take k) i.val a.val p ∧ s.2.val = a.val + (if p then 2 else 1) * (cellsOf (l.val.take k)).length) _ _ _ _ (by simp)
    ⟨by simp [onBlinds, cellsOf], by simp [cellsOf]⟩ ?_ ?_
  · rintro k it it' ⟨u, z⟩ hk e ⟨h1, h2⟩
    have hk : k.val < l.val.length := by simpa using hk
    dsimp only at h1 h2
    have lc : (cellsOf (l.val.take k.val)).length ≤ 32 := (cells_le _).trans (by simp; omega)
    have lu : u.val.length ≤ 132 := by have := congrArg List.length h1; simp [onBlinds_length] at this; omega
    have lz : z.val ≤ 364 := by rw [h2]; split <;> omega
    simp only [walk.start.add_blinds_loop.body, e, bind_tc_ok]
    step as ⟨c, ec⟩
    simp only [onBlinds, cells_succ hk, ← ec, walk.start.add_blind, uncurry_apply_pair]
    cases c with
    | none => simp only [bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, by simpa [onBlinds] using h1, by simpa using h2⟩
    | some w =>
      simp only [bind_assoc, lift, bind_tc_ok]
      refine spec_bind (Pₘ := fun q : Option Usize => q.map (·.val) = if p then some (z.val + 1) else none) ?_ fun q eq => ?_
      · cases parts
        · exact (spec_ok _).2 (by simp [show ¬ p by simpa using hp])
        · simp only [if_true]
          step as ⟨j, ej⟩
          simp [show p by simpa using hp, ej]
      step as ⟨u', eu⟩
      step as ⟨j, ej⟩
      have ep : (UScalar.cast_fromBool .Usize parts).val = if p then 1 else 0 := by cases parts <;> simp_all
      refine spec_bind (Usize.add_spec (by rw [ep]; split <;> omega)) fun z' ez => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · simp only [eu, List.map_append, h1, onBlinds, Option.toList_some, List.map_cons, List.map_nil, List.mapIdx_concat, List.append_assoc, blindOf, eq, h2]
        by_cases c : p <;> simp [c]
      · simp only [ez, ej, ep, h2, Option.toList_some, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
        by_cases c : p <;> simp [c] <;> omega
  · rintro it it' ⟨u, z⟩ e h
    simp only [walk.start.add_blinds_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem blinds_spec (W : Words64) (ht : Slots.TestOk C P t) :
    walk.start.blinds t ⦃ l n => l.val.map blindOf = blinds t ∧ n.val = claimsOf t ⦄ := by
  have := umax W
  have := tested_le ht
  have ll := ht.lasts_le
  obtain ⟨l1, l2, l3⟩ := lists_le ht
  have := cells_le t.rows.val
  unfold walk.start.blinds walk.start.blinds_loop
  refine spec_bind (tested_spec W ht) fun n en => ?_
  step as ⟨a, ea⟩
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec walk.start.Blind × Usize) => s.1.val.map blindOf = lastBlinds t (t.lasts.val.take k) ∧
    s.2.val = 1 + tested t + 2 * k) (fun s => s.1.val.map blindOf = lastBlinds t t.lasts.val ∧ s.2.val = rowsFrom t) _ _ _ (by simp)
    ⟨rfl, by simp [ea, en]⟩ ?_ ?_) ?_
  · rintro k it it' ⟨u, z⟩ hk e ⟨h1, h2⟩
    have hk : k.val < t.lasts.val.length := by simpa using hk
    dsimp only at h1 h2
    have lu : u.val.length ≤ 32 := by have := congrArg List.length h1; simp [lastBlinds] at this; omega
    simp only [walk.start.blinds_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨j, ej⟩
    step as ⟨u', eu⟩
    step as ⟨z', ez⟩
    refine ⟨_, rfl, ?_, by simp only; omega⟩
    rw [eu, List.map_append, h1, List.take_succ_eq_append_getElem hk, lastBlinds, lastBlinds, List.mapIdx_concat]
    simp [blindOf, ex, ey, ej, h2, Nat.min_eq_left hk.le]
  · rintro it it' ⟨u, z⟩ e h
    simp only [walk.start.blinds_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [rowsFrom] using h⟩
  rintro ⟨u, z⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  have lu : u.val.length ≤ 32 := by have := congrArg List.length h1; simp [lastBlinds] at this; omega
  simp only [alloc.vec.Vec.is_empty, lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (add_blinds_spec W u _ _ _ (p := t.levels.val ≠ []) (by simp) z (by simp; omega) (by omega) (by rw [h2, rowsFrom]; omega)) ?_
  rintro ⟨z1, u1⟩ ⟨g1, g2⟩
  simp only [deref_val, vec_len_val, h1, h2, ne_eq, ite_not] at g1 g2
  have lu1 : u1.val.length ≤ 100 := by have := congrArg List.length g1; simp [lastBlinds, onBlinds_length] at this; omega
  have c := cast_not t.rows.val
  refine spec_bind (Usize.add_spec (by rw [c, vec_len_val]; split <;> omega)) fun i ei => ?_
  rw [c, vec_len_val] at ei
  refine spec_bind (add_blinds_spec W u1 _ i true (p := True) (by simp) z1 (by simp; omega) lu1 (by rw [g2, rowsFrom]; split <;> omega)) ?_
  rintro ⟨z2, u2⟩ ⟨f1, f2⟩
  refine (spec_ok _).2 ⟨?_, by simpa [claims_eq, gapFrom, g2] using f2⟩
  rw [f1, g1, blinds_eq, deref_val, g2]
  by_cases e : t.gap.val = []
  · simp [e, onBlinds, cellsOf]
  · rw [ei, tested, if_neg e, Nat.add_sub_cancel, gapFrom]
    by_cases c : t.levels.val = [] <;> simp [c]

end Refine.SeedEngineFirm.Dispute
