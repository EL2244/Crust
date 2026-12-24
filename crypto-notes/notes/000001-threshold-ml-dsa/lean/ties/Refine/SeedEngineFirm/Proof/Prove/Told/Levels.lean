import Refine.SeedEngineFirm.Proof.Prove.Told.Level
import Refine.SeedEngineFirm.Proof.Coins
import Refine.SeedEngineFirm.Proof.Slots.Steps
/-! # The weights of the sender and the rows of all levels -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Told
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
variable {P : Plan} {t : Test} {x : Mem}

/-- The claims after l levels have no groups and few entries. -/
def Bare (C : Field R T) (P : Plan) (t : Test) (l : ℕ) (c : List (check.Side T)) (σ : Slots.Claims R) : Prop :=
  Slots.Sides C P t l c σ ∧ ∀ d ∈ c, d.groups.entries.val = [] ∧ d.x.val.length < 2 ^ 34
theorem Bare.flat {l c σ} (h : Bare C P t l c σ) (x : Mem) : List.Forall₂ (fun d p => Flat C d (p x.points)) c σ := by
  refine (List.forall₂_and_left _ _).2 ⟨h.2, h.1.2.1⟩ |>.imp fun d p ⟨⟨e, s⟩, hp⟩ => ?_
  obtain ⟨a, b, z, -⟩ := hp.main x.points
  obtain ⟨gz, gx, gy, -⟩ := hp.goods
  have := ((hp.parts x.points).1 (List.eq_nil_of_length_eq_zero (by simpa [e] using hp.first))).1
  exact ⟨⟨gx, a.symm⟩, ⟨gy, b.symm⟩, ⟨gz, z.symm⟩, by simp [this, leftLanes, e], by simp [a, b, hp.lengths.1], by simpa [a] using s⟩
theorem slots_le (ht : Slots.TestOk C P t) : 0 < P.terms.slots.val ∧ P.terms.slots.val ≤ 32 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := ht.plan.1; omega

theorem senders_spec (W : Words64) {I : check.slots.Weighed T} (L : Weighs C P I) (ht : Slots.TestOk C P t) (c : Slice (check.Side T))
    (hc : c.val.length = P.terms.slots.val) (j : Usize) (hj : j.val < P.terms.n.val) : check.prove.senders I c P j ⦃ r =>
      if ∃ d ∈ c.val, d.groups.entries.val ≠ [] then r = .Err .Order
      else ∃ w, r = .Ok w ∧ Are C.good C.el w.val ((List.range P.terms.slots.val).map (at' C P j.val)) ⦄ := by
  have := slots_le ht
  have um := umax W
  unfold check.prove.senders check.prove.senders_loop
  refine span_loop stepsSize _ (fun k (w : alloc.vec.Vec T) => Are C.good C.el w.val ((List.range k).map (at' C P j.val)) ∧
    ∀ d ∈ c.val.take k, d.groups.entries.val = []) _ _ _ _ ⟨are_nil, by simp⟩ ?_ ?_
  · rintro i it it' w - hi e ⟨a1, h1⟩
    have hi : i.val < c.val.length := by simpa using hi
    have lw : w.val.length = i.val := by simpa using a1.length
    simp only [check.prove.senders_loop.body, e, bind_tc_ok]
    refine spec_bind (L.weight _ j i ht.plan.1 ht.plan.2.1 hj (by omega)) fun v hv => ?_
    refine spec_bind (alloc.vec.Vec.push_spec w v (by omega)) fun w1 e1 => spec_bind (Slice.index_usize_spec c i hi) fun d ed => ?_
    refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b eb => ?_
    split
    · next k =>
      refine (spec_ok _).2 (.inl ⟨_, rfl, by rw [e1, List.range_succ, List.map_append]; exact a1.push hv, fun d' m => ?_⟩)
      rw [List.take_succ_eq_append_getElem hi] at m
      rcases List.mem_append.1 m with m | m
      · exact h1 _ m
      · rw [List.mem_singleton.1 m, ← ed]; simpa [eb] using k
    · next k => exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [if_pos ⟨d, ed ▸ List.getElem_mem hi, by simpa [eb] using k⟩]⟩)
  · rintro it it' w e ⟨a1, h1⟩
    simp only [check.prove.senders_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [if_neg fun ⟨d, m, k⟩ => k (h1 d (by simpa using m))]
    exact ⟨w, rfl, by simpa [hc] using a1⟩

/-- The coin of level l, from 0. -/
def coin (C : Field R T) (u : check.prove.Told) (l : ℕ) : Option R :=
  (C.draw (Slots.coins u.test u.views u.check.val (l + 1)) 1 0).map (·.1.getD 0 0)
/-- The first m levels pass and lead to the claims σ. -/
def Passes (C : Field R T) (u : check.prove.Told) (x : Mem) (σ : ℕ → Slots.Claims R) (m : ℕ) : Prop := ∀ l < m, ∃ z ∈ coin C u l,
  ¬ Meets C.nodes z ∧ σ (l + 1) = Slots.next C (σ l) x (Slots.blocks u.test l) (u.test.split && l == 0)
    (C.values (keptAt u.plan x (nats u.test.levels.val)[l]!)) z
theorem passes {u : check.prove.Told} {σ m} (h : ∀ k ≤ m, Slots.after C u.plan u.test x u.views u.check.val true k = some (σ k))
    (h' : ∀ k < m, ∀ z ∈ coin C u k, ¬ Meets C.nodes z) : Passes C u x σ m := fun l hl => by
  have e := h (l + 1) hl
  rw [Slots.after, h l hl.le, Option.bind_some, Slots.fold, Option.map_map] at e
  obtain ⟨a, ea, e⟩ := Option.map_eq_some_iff.1 e
  have m : a.1.getD 0 0 ∈ coin C u l := by simp [coin, ea]
  refine ⟨_, m, h' l hl _ m, ?_⟩
  rw [← e, Function.comp, if_neg (h' l hl _ m)]; rfl
theorem levels_succ (j : ℕ) (σ : ℕ → Slots.Claims R) (rest : ℕ → List R) (l : ℕ) (y : Rows R) : levels C P t x j σ rest (l + 1) y =
    (levelOf C (σ l) (· x.points) (at' C P j) (Slots.blocks t l) (rest l)
      ((step P (nats t.levels.val)[l]!).mask.elim [] fun a => C.values (x.points a.val))).foldl Rows.append (levels C P t x j σ rest l y) := by
  rw [levels, List.range_succ, List.flatMap_append, List.foldl_append, List.flatMap_singleton]; rfl

theorem levels_spec (W : Words64) {u : check.prove.Told} (L : Laws C u.plan B) (ht : Slots.TestOk C u.plan u.test) (hs : Stands u.plan u.store x)
    (hg : ∀ l < u.test.levels.val.length, Slots.GroupsThere u.plan u.test x l)
    (hv : u.test.weighed.val + u.test.levels.val.length < u.views.val.length) {rest : ℕ → List R}
    (hk : ∀ l < u.test.levels.val.length, Slots.KeptThere u.plan u.test x l ∧ (∃ a ∈ (step u.plan (nats u.test.levels.val)[l]!).mask,
      IsWire u.plan a.val C.whole (2 * Slots.blocks u.test l - 2) ∧ (x.points a.val).There) ∧ (rest l).length = 2 * Slots.blocks u.test l - 2)
    (hr : ∀ i < u.test.levels.val.length, ∃ d, u.rest.val[i]? = some d ∧ C.Holds d (rest i)) {σ m} (hm : m ≤ u.test.levels.val.length)
    (hp : Passes C u x σ m) (hz : m < u.test.levels.val.length → ∃ z ∈ coin C u m, Meets C.nodes z) {r y} (h : Has C r y (2 ^ 30))
    {c w : Slice _} (hc : Bare C u.plan u.test 0 c.val (σ 0))
    (hw : Are C.good C.el w.val ((List.range u.plan.terms.slots.val).map (at' C u.plan u.j.val))) :
    check.prove.levels B r c w u ⦃ e r' c' => if m < u.test.levels.val.length then
      e = .Err .Test ∧ IsRows C r' (levels C u.plan u.test x u.j.val σ rest (m + 1) y)
      else e = .Ok () ∧ Has C r' (levels C u.plan u.test x u.j.val σ rest m y) (2 ^ 52) ∧ Bare C u.plan u.test m c'.val (σ m) ⦄ := by
  have sl := slots_le ht
  have n64 : u.test.levels.val.length ≤ 64 := ht.levels.1 ▸ ht.counts.1
  have vm := u.views.property
  unfold check.prove.levels check.prove.levels_loop
  refine span_loop stepsSize _ (fun l (s : check.prove.Rows T × Slice (check.Side T)) => l ≤ m ∧
    Has C s.1 (levels C u.plan u.test x u.j.val σ rest l y) (2 ^ 30 + 2 ^ 44 * l) ∧ Bare C u.plan u.test l s.2.val (σ l)) _ _ _ _
    ⟨by simp, h.mono (by simp), hc⟩ ?_ ?_
  · rintro l it it' ⟨r, c⟩ - hl e ⟨lm, h, hc⟩
    have hl : l.val < u.test.levels.val.length := by simpa using hl
    have hb : l.val < u.test.blocks.val.length := ht.levels.1 ▸ hl
    obtain ⟨b2, b8⟩ := ht.at hb
    obtain ⟨kt, ⟨a, ea, wa, ta⟩, lr⟩ := hk _ hl
    obtain ⟨pl, o, eo, wo⟩ := ht.levels.2 _ hb
    obtain ⟨d, ed, hd⟩ := hr _ hl
    obtain ⟨l0, rfl⟩ := List.getElem?_eq_some_iff.1 ed
    have ep : (nats u.test.levels.val)[l.val]! = (u.test.levels.val[l.val] : Usize).val := by
      rw [getElem!_pos _ _ (by simpa using hl)]; simp [nats]
    have eb : Slots.blocks u.test l.val = (u.test.blocks.val[l.val]).val := by
      rw [Slots.blocks, getElem!_pos _ _ (by simpa using hb)]; simp [nats]
    have ls : (σ l.val).length = u.plan.terms.slots.val := hc.1.length
    dsimp only at h hc
    simp only [check.prove.levels_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_cell _ l rfl hl) fun p1 e1 => ?_
    rw [alloc.vec.Vec.index_slice_index]
    refine spec_bind (step_at p1 (by rw [e1, ← ep]; exact pl)) fun st est => ?_
    rw [e1, ← ep] at est
    simp only [est, Option.mem_def.1 ea, Option.mem_def.1 eo]
    refine spec_bind (vec_cell _ l rfl hb) fun b e2 => spec_bind (Slice.index_usize_spec u.rest l l0) fun d e3 => ?_
    have e2 : b.val = Slots.blocks u.test l.val := by rw [e2, eb]
    refine spec_bind (of_holds L.toLevels (e3 ▸ hd)) fun s3 h3 => points_of L.toLevels hs wa ta fun s4 h4 l4 => ?_
    refine spec_bind (level_spec W L.toLevels (b := b) (by omega) (by omega) (hc.flat x) (by omega) (ls ▸ hw) h (by omega) h3 h4
      (by omega) (by rw [← h4.length]; omega)) fun r1 h1 => ?_
    have h1 : Has C r1 (levels C u.plan u.test x u.j.val σ rest (l.val + 1) y) (2 ^ 30 + 2 ^ 44 * (l.val + 1)) := by
      rw [levels_succ, Option.mem_def.1 ea, ← e2]; exact h1.mono (by omega)
    refine spec_bind (Usize.add_spec (by simp; omega)) fun i3 e4 => spec_bind (Usize.add_spec (by simp at e4; omega)) fun i4 e5 => ?_
    have e5 : i4.val = u.test.weighed.val + (l.val + 1) := by simp at e4; omega
    refine Slots.view_coins _ i4 _ _ (by omega) fun s5 g5 => ?_
    obtain ⟨z, mz, hz'⟩ : ∃ z ∈ coin C u l.val, if Meets C.nodes z then l.val = m else l.val < m ∧ σ (l.val + 1) = Slots.next C (σ l.val) x
        (Slots.blocks u.test l.val) (u.test.split && l.val == 0) (C.values (keptAt u.plan x (nats u.test.levels.val)[l.val]!)) z := by
      rcases lm.eq_or_lt with k | k
      · obtain ⟨z, mz, hz⟩ := hz (k ▸ hl); exact ⟨z, k ▸ mz, by rw [if_pos hz]; exact k⟩
      · obtain ⟨z, mz, h1, h2⟩ := hp _ k; exact ⟨z, mz, by rw [if_neg h1]; exact ⟨k, h2⟩⟩
    obtain ⟨⟨v, j⟩, ev, rfl⟩ := Option.map_eq_some_iff.1 mz
    refine spec_bind (draw_new L.toLevels 1#usize (by simp) (by rwa [e5] at g5) ev) ?_
    rintro ⟨_, cv⟩ ⟨a6, l6, -⟩
    rw [Slots.KeptThere, keptAt, Option.mem_def.1 eo] at kt
    refine points_of L.toLevels hs wo kt fun s6 h6 l7 => spec_bind (vec_at a6 0#usize (by simp [l6])) fun z hz1 => ?_
    replace hz1 : Is C.good C.el z (v.getD 0 0) := hz1
    refine spec_bind (Slots.fold_spec W L ht hs hc.1 hb (hg _ hl) false (.inr fun d m => (hc.2 d m).1) h6 l7 hz1) ?_
    rintro ⟨f, c'⟩ hf
    dsimp only [uncurry'] at hf hz' ⊢
    by_cases k : Meets C.nodes (v.getD 0 0)
    · rw [if_pos k] at hz' hf
      rw [hf.1]
      exact (spec_ok _).2 (.inr ⟨_, rfl, by dsimp only [uncurry']; rw [if_pos (hz' ▸ hl)]; exact ⟨rfl, hz' ▸ h1.is⟩⟩)
    · rw [if_neg k] at hz' hf
      obtain ⟨rfl, f1, f2⟩ := hf
      refine (spec_ok _).2 (.inl ⟨_, rfl, hz'.1, h1, ?_, f2 _ hc.2⟩)
      rwa [hz'.2, keptAt, Option.mem_def.1 eo]
  · rintro it it' ⟨r, c⟩ e ⟨lm, h, hc⟩
    simp only [check.prove.levels_loop.body, e, bind_tc_ok]
    obtain rfl : m = u.test.levels.val.length := by simp at lm; omega
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only [uncurry']
    rw [if_neg (by omega)]
    exact ⟨rfl, (by simpa using h : Has C r _ (2 ^ 30 + 2 ^ 44 * _)).mono (by omega), by simpa using hc⟩

end Refine.SeedEngineFirm.Prove.Told
