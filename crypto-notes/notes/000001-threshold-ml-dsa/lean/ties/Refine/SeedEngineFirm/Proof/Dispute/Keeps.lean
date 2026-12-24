import Refine.SeedEngineFirm.Proof.Dispute.Chain
/-! # The parties whose claims break an identity of the levels -/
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
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O}

theorem zipIdx_take {α : Type} (l : List α) {k : ℕ} (h : k < l.length) : l.zipIdx.take (k + 1) = l.zipIdx.take k ++ [(l[k], k)] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]; simp
theorem wholes_spec {s : Slice (sums.Value T)} {y n} (h : WholeRow C s.val y n) (e : s.val.length = n) (hn : n < 2 ^ 32) (W64 : Words64) :
    walk.levels.wholes I s ⦃ r => Tally C.good C.el r.val n y ⦄ := by
  have um := umax W64
  unfold walk.levels.wholes walk.levels.wholes_loop
  refine spec_mono (SeedEngineFirm.Proof.list_loop _ C.el y C.good _ _ rfl ?_ ?_) fun r hr =>
    ⟨by simpa [e] using congrArg List.length hr.1, hr.2, fun k hk => by rw [hr.1, getD_range_map, if_pos (by simpa [e] using hk)]⟩
  · intro k it it' x hk e' lx
    have hk : k.val < n := by simpa [e] using hk
    simp only [walk.levels.wholes_loop.body, e', bind_tc_ok]
    refine spec_bind (h.read k hk) fun z hz => ?_
    step as ⟨x', ex⟩
    exact ⟨x', _, rfl, ex, hz.2, hz.1⟩
  · intro it it' x e'
    simp [walk.levels.wholes_loop.body, e']
/-- An entry of the claims by rank. -/
theorem cell_spec {l : alloc.vec.Vec (alloc.vec.Vec T)} {y} (h : AllAre C l y) (i j : Usize) (hi : i.val < y.length) (hj : j.val < (y.getD i.val []).length) :
    Slice.index_usize l.deref i ⦃ x => Batch.Proof.cell x j ⦃ t => C.Is t (cell y i.val j.val) ⦄ ⦄ := by
  have e := List.Forall₂.length_eq h
  refine spec_mono (Slice.index_usize_spec _ i (by simpa [e] using hi)) fun x ex => ?_
  have := h.at (e ▸ hi)
  simp only [deref_val] at ex
  rw [← ex] at this
  exact vec_is this j (by rw [Are.length this]; exact hj)
theorem less_products_spec (h : OnTest C I u v) {f : Slice T} {φ} (hf : C.Are f.val φ) (lf : φ.length = v.P.terms.slots.val) {l left} (hl : AllAre C l left)
    (ll : left.length = v.t.lasts.val.length) (j : Usize) (hj : ∀ y ∈ left, j.val < y.length) {s : Slice (sums.Value T)} {y n} (hs : WholeRow C s.val y n)
    (hn : v.t.lasts.val.length ≤ n) {claim γ} (hc : C.Is claim γ) : walk.levels.less_products I v.t.lasts.deref f (l.deref, j) s claim ⦃ r =>
      C.Is r (γ - (v.t.lasts.val.zipIdx.map fun a => φ.getD a.1.slot.val 0 * cell left a.2 j.val * y a.2).sum) ⦄ := by
  have L := h.laws.whole
  unfold walk.levels.less_products walk.levels.less_products_loop
  refine index_loop _ (fun k r => C.Is r (γ - ((v.t.lasts.val.zipIdx.take k).map fun a => φ.getD a.1.slot.val 0 * cell left a.2 j.val * y a.2).sum))
    _ _ _ _ (by simp) (by simpa using hc) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < v.t.lasts.val.length := by simpa using hk
    have sl := (h.test.test.2.1.lasts.2.2.2 _ (List.getElem_mem hk)).1
    simp only [walk.levels.less_products_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    simp only [deref_val] at ex
    subst ex
    refine spec_bind (slice_is hf _ (by rw [Are.length hf]; omega)) fun t ht => spec_bind (cell_spec hl k j (by omega) (hj _ (by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))) fun _ q => spec_bind q fun t1 h1 => spec_bind (L.times' ht h1) fun t2 h2 => ?_
    refine spec_bind (hs.read k (by omega)) fun z hz => spec_bind (L.times' h2 hz) fun t3 h3 => spec_bind (L.minus' hr h3) fun r' hr' => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [zipIdx_take _ hk, List.map_append, List.sum_append, ← sub_sub, List.map_singleton, List.sum_singleton]; exact hr'⟩
  · intro it it' r e hr
    simp only [walk.levels.less_products_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hr⟩
theorem less_opened_spec (h : OnTest C I u v) {s : Slice (sums.Value T)} {y n} (hs : WholeRow C s.val y n) (hn : v.t.lasts.val.length ≤ n) {z : Slice T} {ζ}
    (hz : Tally C.good C.el z.val v.P.terms.slots.val ζ) : walk.levels.less_opened I v.P u.store v.t.lasts.deref s z ⦃ r =>
      Tally C.good C.el r.val v.P.terms.slots.val fun k => ζ k - ((v.t.lasts.val.zipIdx.filter (·.1.slot.val = k)).map fun a =>
        Slots.opened C.toField v.P v.x a.1 * y a.2).sum ⦄ := by
  have L := h.laws.whole
  unfold walk.levels.less_opened walk.levels.less_opened_loop
  refine index_loop _ (fun i (r : Slice T) => Tally C.good C.el r.val v.P.terms.slots.val fun k => ζ k -
    (((v.t.lasts.val.zipIdx.take i).filter (·.1.slot.val = k)).map fun a => Slots.opened C.toField v.P v.x a.1 * y a.2).sum)
    _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < v.t.lasts.val.length := by simpa using hk
    have m := List.getElem_mem hk
    have sl := (h.test.test.2.1.lasts.2.2.2 _ m).1
    simp only [walk.levels.less_opened_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    simp only [deref_val] at ex
    subst ex
    refine spec_bind (hr.read _ sl) fun t ht => ?_
    step as ⟨x, ex⟩
    simp only [deref_val] at ex
    subst ex
    refine spec_bind (opened_spec h m) fun t1 h1 => spec_bind (hs.read k (by omega)) fun w hw => spec_bind (L.times' h1 hw) fun t2 h2 => ?_
    refine spec_bind (L.minus' ht h2) fun t3 h3 => spec_bind (set_spec hr _ sl h3) fun r' hr' => (spec_ok _).2 ⟨_, rfl, hr'.congr fun q _ => ?_⟩
    rw [zipIdx_take _ hk, List.filter_append, List.map_append, List.sum_append, ← sub_sub]
    split
    · next c => subst c; simp
    · next c => simp [c]
  · intro it it' r e hr
    simp only [walk.levels.less_opened_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hr⟩
theorem cancel_spec (h : OnTest C I u v) (h0 : v.t.levels.val ≠ []) {z : Slice T} {ζ} (hz : Tally C.good C.el z.val v.P.terms.slots.val ζ) {l parts}
    (hl : AllAre C l parts) (ll : parts.length = v.P.terms.slots.val) (j : Usize) (hj : ∀ y ∈ parts, j.val < y.length) :
    walk.levels.cancel I v.t z l.deref j ⦃ r => (r = true ↔ ∀ s < v.P.terms.slots.val, v.t.rows.val.getD s none = none ∨ ζ s + cell parts s j.val = 0) ⦄ := by
  have lr : v.t.rows.val.length = v.P.terms.slots.val :=
    (h.test.test.2.1.blinds _ (List.mem_cons_self ..)).1.resolve_left (h.test.parts.2.1 h0)
  unfold walk.levels.cancel walk.levels.cancel_loop
  refine spec_mono (all_loop _ (fun s => v.t.rows.val.getD s none = none ∨ ζ s + cell parts s j.val = 0) _ _ _ (by simp) ?_ ?_) fun r hr => by
    simpa [hz.1] using hr
  · intro s it it' g _ hs e
    have hs : s.val < v.P.terms.slots.val := by simpa [hz.1] using hs
    simp only [walk.levels.cancel_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    rw [List.getD_eq_getElem _ _ (by omega), ← ex]
    refine spec_bind (Pₘ := fun b => b = true ↔ x = none ∨ ζ s.val + cell parts s.val j.val = 0) ?_ fun b hb => (spec_ok _).2 ⟨_, rfl, by simp [hb]⟩
    cases x with
    | none => exact (spec_ok _).2 (by simp)
    | some w =>
      refine spec_bind (hz.read s hs) fun t ht => spec_bind (cell_spec hl s j (by omega) (hj _ (by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))) fun _ q => spec_bind q fun t1 h1 => ?_
      exact spec_bind (h.laws.whole.plus' ht h1) fun t2 h2 => spec_mono (h.laws.is_zero _ h2.1) fun b hb => by simpa [h2.2] using hb
  · intro it it' g e
    simp [walk.levels.cancel_loop.body, e]
/-- The factors of rank j. -/
theorem rank_factors (ha : Idle C a v W) (j : Usize) (hj : j.val < (members (preparers v.P)).card) :
    Batch.Proof.cell a.factors j ⦃ f => C.Are f.val (W.factors.getD j.val []) ∧ (W.factors.getD j.val []).length = v.P.terms.slots.val ⦄ := by
  have hf : AllAre C a.factors W.factors := ha.1.2.2.2.1
  have l : W.factors.length = (members (preparers v.P)).card := ha.2.factors.1
  have e := List.Forall₂.length_eq hf
  refine spec_mono (alloc.vec.Vec.index_usize_spec _ j (by scalar_tac)) fun f ef => ⟨ef ▸ hf.at _, ha.2.factors.2 _ ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
theorem keeps_spec (h : OnTest C I u v) (ha : Idle C a v W) (h0 : v.t.levels.val ≠ []) {l p left parts} (hl : AllAre C l left) (hp : AllAre C p parts)
    (ll : left.length = v.t.lasts.val.length) (lp : parts.length = v.P.terms.slots.val) (hr : ∀ y ∈ left ++ parts, ByRank v.P y) (j : Usize)
    (hj : j.val < (members (preparers v.P)).card) {s : Slice (sums.Value T)} {y : List R} (hs : WholeRow C s.val (y.getD · 0) (nodeAt v v.t.levels.val.length 0)) :
    walk.levels.Walk.keeps I a u (v.t, l.deref, p.deref) j s ⦃ r => (r = true ↔ Keeps C v W left parts y j.val) ⦄ := by
  have um := umax h.words
  have L := h.laws.whole
  have ht := h.test.test.2.1
  have n0 : nodeAt v 0 0 = v.t.lasts.val.length + v.P.terms.slots.val + 1 := by simp [nodeAt]
  have n1 := nodeAt_le (v := v) (Nat.zero_le _) ht.levels.1.le
  have n2 := nodeAt_lt h 0 (Nat.zero_le _)
  have ls := hs.1
  obtain ⟨i, qi, ei⟩ := spec_imp_exists (Usize.add_spec (x := v.t.lasts.len) (y := v.P.terms.slots) (by simp; omega))
  have ei : i.val = v.t.lasts.val.length + v.P.terms.slots.val := by simpa using ei
  obtain ⟨f, qf, hf, lf⟩ := spec_imp_exists (rank_factors ha j hj)
  unfold walk.levels.Walk.keeps
  simp only [uncurry_apply_pair, h.plan, qi, alloc.vec.Vec.index_slice_index, show a.factors.index_usize j = ok f from qf, bind_tc_ok]
  step as ⟨s1, es, _⟩
  have e1 : s1.val = (s.val.drop v.t.lasts.val.length).take v.P.terms.slots.val := by rw [es, ei]; simp [List.slice]
  have w1 : WholeRow C s1.val (fun k => y.getD (v.t.lasts.val.length + k) 0) v.P.terms.slots.val :=
    ⟨by rw [e1]; simp; omega, fun k hk lt => by simpa only [e1, List.getElem_take, List.getElem_drop] using hs.2 _ _ (by omega)⟩
  refine spec_bind (wholes_spec w1 (by rw [e1]; simp; omega) (by omega) h.words) fun z hz => ?_
  refine spec_bind (hs.read i (by omega)) fun v1 h1 => ?_
  refine spec_bind (L.dot' (show Are C.good C.el f.deref.val _ by rw [deref_val]; exact hf) (show Are C.good C.el z.deref.val _ by rw [deref_val]; exact are_self hz.2.1)
    (by rw [deref_val, deref_val, Are.length hf, lf, hz.1])) fun t1 ht1 => spec_bind (L.plus' h1 ht1) fun claim hc => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i3 e3 => ?_
  have e3 : i3.val = nodeAt v 0 0 := by simp at e3; omega
  step as ⟨s3, es3⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (fold_spec h ha.1.1 (f := W.factors.getD j.val []) (y := y) (by rw [es3, ← e3]; exact hs.drop _) (z := z.slice) hz ⟨hc.1, hc.2.trans ?_⟩) ?_
  · rw [ei, dot_getD _ _ (n := v.P.terms.slots.val) ((min_le_left ..).trans lf.le)]
    exact congrArg _ (sum_congr rfl fun k hk => by rw [hz.2.2 k (mem_range.1 hk)])
  rintro ⟨c1, z1⟩ ⟨g1, g2⟩
  refine spec_bind (less_products_spec h (f := f.deref) (by simpa using hf) lf hl ll j (fun x m => hr x (by simp [m]) ▸ hj) hs (by omega) g1) fun c2 hc2 => ?_
  refine spec_bind (less_opened_spec h hs (by omega) g2) fun z2 g3 => spec_bind (h.laws.is_zero _ hc2.1) fun b hb => ?_
  refine spec_bind (Pₘ := fun _ => True) (by unfold firm.rule.ONE_PANEL; step*) fun _ _ => ?_
  step as ⟨off, eo⟩
  refine spec_bind (cancel_spec h h0 (z := (⟨z2⟩ : alloc.vec.Vec T).deref) (by rw [deref_val]; exact g3) hp lp j fun x m => hr x (by simp [m]) ▸ hj) fun b2 hb2 => ?_
  refine (spec_ok _).2 ?_
  rw [eo, Bool.or_false, Bool.and_eq_true, hb, hb2, hc2.2, sub_eq_zero, Keeps]
  exact and_congr Iff.rfl (forall₂_congr fun k _ => or_congr Iff.rfl ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩)
theorem false_levels_spec (h : OnTest C I u v) (ha : Idle C a v W) (h0 : v.t.levels.val ≠ []) {l p left parts} (hl : AllAre C l left) (hp : AllAre C p parts)
    (ll : left.length = v.t.lasts.val.length) (lp : parts.length = v.P.terms.slots.val) (hr : ∀ y ∈ left ++ parts, ByRank v.P y)
    {s : Slice (alloc.vec.Vec (sums.Value T))} {y} (hs : AreClaims C (.replicate (nodeAt v v.t.levels.val.length 0) True) s.val y) (hy : ByRank v.P y) :
    walk.levels.Walk.false_levels I a u (v.t, l.deref, p.deref) s ⦃ r =>
      r.val = names (preparers v.P) fun j => ¬ Keeps C v W left parts (y.getD j []) j ⦄ := by
  have few := h.few
  have ls : s.val.length = (members (preparers v.P)).card := hs.length_eq.trans hy
  unfold walk.levels.Walk.false_levels walk.levels.Walk.false_levels_loop
  refine index_loop _ (fun k (r : U32) => r.val = namesTo (preparers v.P) (fun j => ¬ Keeps C v W left parts (y.getD j []) j) k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' r hk e g
    have hk : k.val < s.val.length := by simpa using hk
    simp only [walk.levels.Walk.false_levels_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, ex⟩
    refine spec_bind (keeps_spec h ha h0 hl hp ll lp hr k (by omega) (s := x.deref) (y := y.getD k.val []) (by rw [deref_val, ex]; exact hs.wholeRow hk)) fun b hb => ?_
    refine spec_bind (listed_at ha.all k (by omega)) fun j ej => spec_bind (mark (by omega) _ (by simpa using not_congr hb) j ej r g) fun w hw => ?_
    exact (spec_ok _).2 ⟨_, rfl, hw⟩
  · intro it it' r e g
    simp only [walk.levels.Walk.false_levels_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.trans (namesTo_all _ (by simp; omega))⟩

end Refine.SeedEngineFirm.Dispute
