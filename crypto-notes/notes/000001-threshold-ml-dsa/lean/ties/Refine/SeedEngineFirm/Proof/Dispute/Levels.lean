import Refine.SeedEngineFirm.Proof.Dispute.Nodes
import Refine.SeedEngineFirm.Proof.Dispute.Turns
/-! # Step 2 of the search -/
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
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}

variable {s : Slice (alloc.vec.Vec (sums.Value T))} {c : List (List R)}
theorem rows_pos (h : OnTest C I u v) (h0 : v.t.levels.val ≠ []) : 0 < (rows v).length := by
  obtain ⟨i, t, e⟩ := List.exists_cons_of_ne_nil (h.test.parts.1 (h.test.parts.2.1 h0))
  have := (h.test.test.2.1.lines i (by simp [e])).1
  simp [rows, e]; omega
theorem after_levels_spec [X : Ext] {aes} (A : Aes X aes) (h : OnTest C I u v) (ha : Idle C a v W) (hk : IsCache cache v.toSeen) (ho : IsOuter J o v.toSeen)
    (h0 : v.t.levels.val ≠ []) (hs : AreClaims C (.replicate (nodeAt v v.t.levels.val.length 0) True) s.val c) (hc : ByRank v.P c) (i : Usize)
    (hi : i.val = v.t.lasts.val.length + v.P.terms.slots.val) : walk.levels.Walk.after_levels I J a u cache o (v.t, i) s ⦃ r a' c' => Moves C v
      (match (v.t.levels.val.zipIdx.flatMap (nodesOf v)).find? (Off C v c) with
      | none => onRows v W 0 (rows v).length (column c (v.t.lasts.val.length + v.P.terms.slots.val))
      | some e => if Fits C v (column c e.2.2) then toPads v W e.1 e.2.1 (c.mapIdx fun j y => y.getD (e.2.2 + 1) 0 - cell W.factors j 0 * y.getD e.2.2 0)
        else descend C v W (.lane ((step v.P e.1).mask.elim 0 (·.val)) e.2.1) (column c e.2.2)) r a' c' ⦄ := by
  have um := umax h.words
  have ht := h.test.test.2.1
  have n0 : nodeAt v 0 0 = v.t.lasts.val.length + v.P.terms.slots.val + 1 := by simp [nodeAt]
  have n1 := nodeAt_le (v := v) (Nat.zero_le _) ht.levels.1.le
  have n2 := nodeAt_lt h _ ht.levels.1.le
  have lb := ht.counts.1
  have ll := ht.levels.1
  have wh : IsWhole C.whole := h.laws.shape.2.2.2.2.2.2.2.1
  unfold walk.levels.Walk.after_levels
  simp only [uncurry_apply_pair]
  refine spec_bind (Usize.add_spec (by simp; omega)) fun j ej => spec_bind (false_node_spec h ha hs hc j (by simp at ej; omega)) fun r hr => ?_
  cases f : (v.t.levels.val.zipIdx.flatMap (nodesOf v)).find? (Off C v c) with
  | none =>
    rw [f] at hr
    obtain rfl : r = none := hr
    refine spec_bind (rows_len h ha.1.1) fun n en => spec_bind (column_spec hs i (by simp; omega)) fun p hp => ?_
    refine spec_bind (rows_move h ha hk 0#usize n (by simpa [en] using rows_pos h h0) en.le hp ((column_length ..).trans hc)) ?_
    rintro ⟨r, a'⟩ hm
    exact (spec_ok _).2 (by rw [en, hi] at hm; exact hm)
  | some e =>
    rw [f] at hr
    obtain ⟨⟨p, m, t, mask⟩, rfl, rfl, em, lt, pl, hm, w, ew, hw⟩ := hr
    dsimp only at em lt pl hm ew hw ⊢
    split at em
    · next q =>
      subst em
      rw [if_pos q, h.plan]
      refine spec_bind (node_terms_spec h ha hs hc t lt (by omega)) fun z hz => ?_
      refine spec_bind (pads_move h ha hk p m pl.1 hm (by rw [pl.2.2.1]; rfl) (by rw [pl.2.2.1, eq_true wh]; exact hz) (by simpa [ByRank] using hc)) ?_
      rintro ⟨r, a'⟩ g
      exact (spec_ok _).2 g
    · next q =>
      rw [Option.mem_def.1 ew] at em
      subst em
      rw [if_neg q, Option.mem_def.1 ew]
      exact descend_move A h ha hk ho (.Lane w m) ⟨hw.1, hw.2.2 ▸ hm, by rw [hw.2.1]; rfl⟩ hs hc t (by simp; omega)
        (by rw [List.getD_eq_getElem _ _ (by simp; omega)]; simpa [atOf, WholeAt, hw.2.1] using wh)

theorem levels_step [X : Ext] {aes} (A : Aes X aes) (h : Turn C I d v a W cache x y) (ho : IsOuter J o v.toSeen) {left sums l s}
    (hw : W.wait = .levels left sums) (hl : AllAre C l left) (hs : AllAre C s sums) :
    walk.levels.Walk.levels I J a d.v cache o (v.t, l.deref, s.deref) x ⦃ r a' c => Moves C v (onLevelsOf C v W left sums y) (either r) a' c ⦄ := by
  have H := h.toOnTest
  have um := umax h.words
  have ht := H.test.test.2.1
  have ha := h.idle
  have ok := h.ok.wait
  simp only [hw] at ok
  obtain ⟨all, h0, ll, ls, hr⟩ := ok
  have n0 : nodeAt v 0 0 = v.t.lasts.val.length + v.P.terms.slots.val + 1 := by simp [nodeAt]
  have n1 := nodeAt_lt H 0 (Nat.zero_le _)
  have n2 := nodeAt_lt H _ ht.levels.1.le
  have lb := ht.counts.1
  have lv := ht.levels.1
  have hr' : ∀ z ∈ left, ByRank v.P z := fun z m => hr z (List.mem_append_left _ m)
  obtain ⟨i, qi, ei⟩ := spec_imp_exists (Usize.add_spec (x := v.t.lasts.len) (y := v.P.terms.slots) (by simp; omega))
  have ei : i.val = v.t.lasts.val.length + v.P.terms.slots.val := by simpa using ei
  unfold walk.levels.Walk.levels onLevelsOf reading
  simp only [uncurry_apply_pair, H.plan, qi, H.laws.rings.1, bind_tc_ok]
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i1 e1 => spec_bind (nodes_spec H) fun i2 e2 => spec_bind (Usize.add_spec (by simp at e1; omega)) fun i3 e3 => ?_
  have e3 : i3.val = nodeAt v v.t.levels.val.length 0 := by simp at e1; omega
  refine spec_bind (fromElem_spec _ true rfl i3) fun wh ew => spec_bind (H.plan ▸ H.base) fun base hb => ?_
  refine spec_bind (read_spec H ha hb h.answers.1 h.answers.2 wh.deref (forms := .replicate (nodeAt v v.t.levels.val.length 0) True) (by
    rw [deref_val, ew, e3]; exact List.forall₂_iff_get.2 ⟨by simp, fun _ _ _ => by simp⟩)) fun r hr1 => ?_
  cases r with
  | Err e =>
    obtain ⟨ne, U, rfl, eU⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, naming, if_neg ne,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 (ha.stop h.cache eU)
  | Ok val =>
  obtain ⟨z, hc⟩ := hr1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, naming, if_pos z]
  generalize ec : (y.map fun z => (C.takeAll (.replicate (nodeAt v v.t.levels.val.length 0) True) z).getD []) = c at hc ⊢
  have rc : ByRank v.P c := by rw [← ec, ByRank, List.length_map, h.answers.2, all]
  replace hc : AreClaims C (.replicate (nodeAt v v.t.levels.val.length 0) True) val.deref.val c := by rw [deref_val]; exact hc
  refine spec_bind (false_levels_spec H ha h0 hl hs ll ls hr hc rc) fun bad eb => spec_bind (named_spec bad) ?_
  rintro _ rfl
  rw [← eb]
  by_cases b0 : bad.val = 0
  swap
  · simp only [if_neg b0, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 (ha.stop h.cache rfl)
  simp only [if_pos b0, bind_tc_ok]
  refine spec_bind (mul_ok h.words _ _ (by simp; omega)) fun i5 e5 => spec_bind (Usize.add_spec (by simp at e5; omega)) fun i6 e6 => ?_
  refine spec_bind (unfit_side_spec H ha hl ll hr' hc rc i6 (by rw [sidesOf_length]; simp at e5; omega)) fun r hr2 => ?_
  change _ ⦃ r a' c' => Moves C v (match (sidesOf v left c).find? fun e => ¬ Fits C v e.2.2 with | some e => _ | none => _) (either r) a' c' ⦄
  cases f : (sidesOf v left c).find? fun e => ¬ Fits C v e.2.2 with
  | some e =>
    rw [f] at hr2
    obtain ⟨k, rfl, hk, rfl⟩ := hr2
    refine spec_bind (side_at H hl ll hr' hc rc k hk) ?_
    rintro ⟨n, p⟩ ⟨en, hp, rp⟩
    refine spec_bind (cut_move A H ha h.cache ho n en (x := p.deref) (by rw [deref_val]; exact hp) rp) ?_
    rintro ⟨r, a', c'⟩ g
    exact (spec_ok _).2 g
  | none =>
  rw [f] at hr2
  obtain rfl : r = none := hr2
  refine spec_bind (false_open_spec H ha hl ll hr') fun r hr3 => ?_
  cases f' : v.t.lasts.val.zipIdx.find? fun e => valueAt C v (left.getD e.2 []) e.1.slot.val ≠ Slots.opened C.toField v.P v.x e.1 with
  | none =>
    rw [f'] at hr3
    obtain rfl : r = none := hr3
    refine spec_bind (after_levels_spec A H ha h.cache ho h0 hc rc i ei) ?_
    rintro ⟨r, a', c'⟩ g
    exact (spec_ok _).2 g
  | some e =>
    rw [f'] at hr3
    obtain ⟨k, rfl, hk, rfl⟩ := hr3
    have m := List.getElem_mem hk
    obtain ⟨pl, -⟩ := H.test.places.2 _ m
    have sub := (H.framed.steps _ pl.1).2.2.2.2.2.2.1
    step as ⟨q, eq⟩
    subst eq
    refine spec_bind (step_at _ pl.1) ?_
    rintro _ rfl
    step as ⟨q, eq⟩
    subst eq
    refine spec_bind (row_at hl k (by omega)) fun p hp => spec_bind (open_terms_spec H ha _ (sub ▸ Nat.and_le_right.trans_lt H.staffed.2.2.2.1) _
      (ht.lasts.2.2.2 _ m).1 hp (row_rank hr' (by omega))) fun z hz => ?_
    refine spec_bind (pads_move H ha h.cache _ 0#usize pl.1 (by simp [pl.2.2.2]) (by rw [pl.2.2.1]; rfl)
      (by rw [pl.2.2.1, eq_true H.laws.shape.2.2.2.2.2.2.2.1]; exact hz) (by simpa [ByRank] using H.few)) ?_
    rintro ⟨r, a'⟩ g
    exact (spec_ok _).2 g

end Refine.SeedEngineFirm.Dispute
