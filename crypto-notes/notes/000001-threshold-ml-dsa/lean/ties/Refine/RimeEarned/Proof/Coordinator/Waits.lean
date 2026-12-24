import Refine.RimeEarned.Proof.Coordinator.Base
/-! # Waits, open places and blocks -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

theorem stage_eq (a b : coordinator.Stage) : coordinator.Stage.Insts.CoreCmpPartialEqStage.eq a b = ok (decide (a = b)) := by
  unfold coordinator.Stage.Insts.CoreCmpPartialEqStage.eq
  cases a <;> cases b <;> simp [read_discriminant, coordinator.Stage.read_discriminant]
theorem is_wait_spec (h : u.waits.val.map (bytes ·.val) = t.waits) (a : Usize) (b : Slice U8) :
    coordinator.Session.is_wait u a b ⦃ r => r = true ↔ t.Waits a.val (bytes b.val) ⦄ := by
  have le : u.waits.val.length = t.waits.length := by rw [← h, List.length_map]
  unfold coordinator.Session.is_wait Desk.Waits
  dsimp only
  split <;> rename_i c
  · have c : a.val < u.waits.val.length := by scalar_tac
    refine spec_bind (vec_index u.waits a c) fun e he => ?_
    rw [Slice.Insts.CoreCmpPartialEqArray.eq, same_list, spec_ok, ← le, ← h, getElem!_pos (List.map _ _) _ (by simpa using c),
      List.getElem_map, he, getElem!_pos u.waits.val _ c, bytes_inj, decide_eq_true_iff]
    exact (and_iff_right c).symm
  · exact (spec_ok _).2 ⟨by simp, fun z => absurd z.1 (by scalar_tac)⟩
theorem open_places_spec (u : coordinator.Session) : coordinator.Session.open_places u
    ⦃ r => nats r.val = (List.range (owned u.given.val).length).filter ((owned u.given.val)[·]! = []) ⦄ := by
  unfold coordinator.Session.open_places coordinator.Session.open_places_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = (List.range k).filter ((owned u.given.val)[·]! = []))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro l it it' r hl e h
    have hl : l.val < u.given.val.length := by simpa using hl
    have lr : r.val.length ≤ l.val := by rw [← nats_length, h]; exact (List.length_filter_le _ _).trans (by simp)
    have := u.given.property
    unfold coordinator.Session.open_places_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index u.given l hl) fun c hc => ?_
    have ec : (owned u.given.val)[l.val]! = [] ↔ c.val = [] := by rw [owned_get _ hl, ← hc]; simp [bytes]
    step as ⟨d, hd⟩
    rw [List.range_succ, List.filter_append, ← h]
    split <;> rename_i z
    · refine spec_bind (alloc.vec.Vec.push_spec r l (by omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hw, List.filter_cons_of_pos (by rw [decide_eq_true_iff, ec]; simpa [hd] using z)]; simp [nats]
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.filter_cons_of_neg (by rw [decide_eq_true_iff, ec]; simpa [hd] using z)]; simp
  · intro it it' r e h
    unfold coordinator.Session.open_places_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [owned_length] using h⟩
theorem pending_spec (h : owned u.given.val = t.given) : coordinator.Session.open_places u ⦃ r => nats r.val = t.pending ⦄ := by
  unfold Desk.pending; rw [← h]; exact open_places_spec u
/-- The reads of block j of a vector of K blocks. -/
theorem block_bind (hρ : ρ.Sizes) (v : alloc.vec.Vec T) (hv : v.val.length = ρ.nP * ρ.K) (n j : Usize) (hn : n.val = ρ.nP) (hj : j.val < ρ.K)
    {β : Type} {k : Slice T → Result β} {Q : β → Prop}
    (hk : ∀ w : Slice T, w.val = part v.val (ρ.nP * j.val) ρ.nP → w.val.length = ρ.nP → k w ⦃ Q ⦄) :
    (do let a ← n * j; let b ← j + 1#usize; let c ← n * b
        let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, c⟩; k w) ⦃ Q ⦄ := by
  have := v.property; have := hρ.K; have := usize_big
  have m : ρ.nP * (j.val + 1) ≤ ρ.nP * ρ.K := Nat.mul_le_mul_left _ hj
  have m' : ρ.nP * (j.val + 1) = ρ.nP * j.val + ρ.nP := Nat.mul_succ _ _
  refine spec_bind (Usize.mul_spec (x := n) (y := j) (by rw [hn]; omega)) fun a ha => ?_
  refine spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega)) fun b hb => ?_
  replace hb : b.val = j.val + 1 := by simpa using hb
  refine spec_bind (Usize.mul_spec (x := n) (y := b) (by rw [hn, hb]; omega)) fun c hc => ?_
  rw [hn] at ha; rw [hn, hb] at hc
  refine spec_bind (vec_part v a c ρ.nP (by omega) (by omega)) fun w hw => hk w (ha ▸ hw) ?_
  rw [hw, part_length _ _ _ (by omega)]
end Refine.RimeEarned.Co
