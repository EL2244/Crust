import Refine.GlazeLevers.Proof.Session.Erase
import Refine.GlazeLevers.Proof.Check.Run
/-! # The weights of the early test -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val messages_loop message fails tests_loop upload uploaded project projected early testEarly crossed multiply multiplied commit others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec
open GlazeSamples (Loaded Macs IsLoaded IsWrite IsOn Packed.Laws Load.Laws hashed blank dot modQ onQ)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open Finset
open Glaze (cshake draws)
open Mldsa (Gives)
open GlazeLasting.Check (PowersAre timesX joined rel_get rel_push range_at vec_at vec_mut vec_mut' slice_at set_z deref_z powers_length)
open GlazeSamples.Session (go_bind holds_of dot_take dot_is tossed_val)

theorem claims_val : session.CLAIMS.val = 3 := by simp [session.CLAIMS]
/-- The lengths of the weights. -/
def Shaped (r n h : ℕ) (w : Early) : Prop := w.chi.map List.length = .replicate 3 r ∧ w.back.map List.length = .replicate 3 n ∧
  w.lasting.map List.length = .replicate 3 8192 ∧ w.beta.length = 3 ∧ w.lanes.map List.length = .replicate 2 (r + h)
theorem row_at {v : List (List ZQ)} {c n} (e : v.map List.length = .replicate c n) : v.length = c ∧ ∀ l < c, v[l]!.length = n := by
  have len : v.length = c := by simpa using congrArg List.length e
  refine ⟨len, fun l hl => ?_⟩
  have := List.getElem_of_eq e (i := l) (by simp; omega)
  rw [getElem!_pos v _ (by omega)]; simpa only [List.getElem_map, List.getElem_replicate] using this
theorem row_is {x v c n} (h : Rows x v) (e : v.map List.length = .replicate c n) (l : Usize) (hl : l.val < c) :
    ∃ y, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec zq.Zq)) x l = ok y ∧ AreZ y.val v[l.val]! ∧ v[l.val]!.length = n := by
  have lt : l.val < x.val.length := by rw [h.length_eq, (row_at e).1]; exact hl
  exact ⟨_, vec_at x l lt, rel_get h lt, (row_at e).2 _ hl⟩
theorem lanes_of {e w r n h} (he : EarlyIs e w) (s : Shaped r n h w) : GlazeSamples.Tags.Lanes IsZ e.lanes.deref.val 2 (r + h) fun l i => (w.lanes[l]!)[i]! := by
  have l2 := he.2.2.2.2.length_eq; have := row_at s.2.2.2.2
  rw [deref_val]
  exact ⟨by omega, fun i hi => this.2 i (by omega) ▸ holds_of (rel_get he.2.2.2.2 hi)⟩
theorem powers_three {p : List (alloc.vec.Vec zq.Zq)} {beta : List ZQ} (three : beta.length = 3) :
    List.Forall₂ (AreZ ·.val ·) p ((List.range 3).map (timesX^[·] beta)) ↔ PowersAre p beta := by
  refine ⟨fun h => ?_, fun h => List.forall₂_of_length_eq_of_get (by simp [h.1, three]) fun i a b => ?_⟩
  · have l : p.length = 3 := by simpa using h.length_eq
    refine ⟨l.trans three.symm, fun m hm => ?_⟩
    have := rel_get h (i := m) (by omega)
    rwa [range_at _ (by omega), ← getElem!_pos p m (by omega)] at this
  · have := h.2 i (h.1 ▸ a)
    rw [getElem!_pos p i a] at this; simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_range] using this

variable [Arith.Laws]
/-- The join reads the front of a longer list. -/
theorem joined_long (p : Slice (alloc.vec.Vec zq.Zq)) {beta} (hp : PowersAre p.val beta) (b : Slice zq.Zq) {both} (hb : AreZ b.val both)
    (hl : 2 * beta.length ≤ both.length) (l : Usize) (lt : l.val < beta.length) : check.joined p b l ⦃ r => IsZ r (joined beta both l.val) ⦄ := by
  have := hb.length
  have := hp.1
  unfold check.joined check.joined_loop joined
  simp only [slice_at b l (by omega), bind_tc_ok]
  refine index_loop _ (fun k r => IsZ r (both[l.val]! + ∑ m ∈ range k, (timesX^[m] beta)[l.val]! * both[beta.length + m]!)) _ _ _ _ (by simp)
    (by simpa using hb.get (by omega)) ?_ ?_
  · rintro i it it' y hi e h
    have hi' : i.val < beta.length := by simpa [hp.1] using hi
    have hp' : i.val < p.val.length := by omega
    have t := hp.2 i.val hi'
    rw [getElem!_pos p.val _ (by omega)] at t
    have := t.length
    rw [powers_length] at this
    simp only [check.joined_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at p i hp']
    simp only [vec_at p.val[i.val] l (by omega), bind_tc_ok]
    step as ⟨j, hj⟩
    have ej : j.val = beta.length + i.val := by simpa [hp.1] using hj
    simp only [slice_at b j (by omega), bind_tc_ok]
    refine spec_bind (Arith.Laws.mul (t.get (by omega)) (hb.get (by omega))) fun z hz => spec_bind (Arith.Laws.add_assign h hz) fun o ho => ?_
    exact (spec_ok _).2 ⟨_, rfl, ho.congr (by rw [sum_range_succ, ej, add_assoc])⟩
  · rintro it it' y e h
    simp only [check.joined_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [hp.1] using h⟩
theorem fresh_spec {e w r n h} (he : EarlyIs e w) (s : Shaped r n h w) (few : r ≤ 99) (l : Usize) (hl : l.val < 3) (x : Slice zq.Zq) {F} (hx : AreZ x.val F) (lx : r + 6 ≤ F.length) :
    e.fresh l x ⦃ z => IsZ z (fresh w l.val F) ⦄ := by
  have := hx.length
  obtain ⟨c, ec, hc, lc⟩ := row_is he.1 s.1 l hl
  have lv : c.val.length = r := hc.length.trans lc
  unfold session.Early.fresh fresh
  simp only [ec, bind_tc_ok]
  step as ⟨t, ht, _⟩
  refine spec_bind (dot_is _ t (deref_z hc) (v := F.take r) (by simpa [ht, lv, List.slice] using hx.take r) (by rw [List.length_take]; omega) (by omega)) fun a ha => ?_
  step as ⟨u, hu, _⟩
  refine spec_bind (joined_long _ (by rw [deref_val]; exact (powers_three s.2.2.2.1).1 he.2.2.2.1) u (both := F.drop r) (by simpa [hu, lv] using hx.drop r)
    (by rw [s.2.2.2.1, List.length_drop]; omega) l (s.2.2.2.1 ▸ hl)) fun b hb => spec_mono (Arith.Laws.add ha hb) fun z hz => hz.congr ?_
  rw [dot_take lc.le, lc]
theorem claim_spec {e w r n h} (he : EarlyIs e w) (s : Shaped r n h w) (few : r ≤ 99) (l : Usize) (hl : l.val < 3) (x : Slice zq.Zq) {F} (hx : AreZ x.val F) (lx : r + 6 ≤ F.length)
    {c C} (hc : IsZ c C) (y : Slice zq.Zq) {G} (hy : AreZ y.val G) (ly : G.length = 8192) : e.claim l x c y ⦃ z => IsZ z (claimed w l.val F C G) ⦄ := by
  obtain ⟨a, ea, ha, la⟩ := row_is he.2.2.1 s.2.2.1 l hl
  unfold session.Early.claim
  refine spec_bind (fresh_spec he s few l hl x hx lx) fun d hd => ?_
  simp only [ea, bind_tc_ok]
  exact spec_bind (dot_is _ y (deref_z ha) hy (by omega) (by omega)) fun u hu => spec_bind (Arith.Laws.mul hc hu) fun v hv => Arith.Laws.add hd hv
theorem masks_loop' (rows : Usize) (few : rows.val ≤ 99) (v : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) (l : Usize) (hl : l.val < 2) (lv : v.val.length = 2) {V} (hv : AreZ v.val[l.val]!.val V) (lV : rows.val + 8 ≤ V.length) :
    session.Session.weigh_loop1_loop0 ⟨0#usize, glaze_lasting_samples.params.TOSSED⟩ rows v l ⦃ r => r.val.length = 2 ∧ (∀ j ≠ l.val, r.val[j]! = v.val[j]!) ∧
      AreZ r.val[l.val]!.val ((V.set (rows.val + 6 + l.val) 1).set (rows.val + 7 - l.val) 0) ⦄ := by
  have := tossed_val; have := claims_val; have := big_size
  unfold session.Session.weigh_loop1_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) => r.val.length = 2 ∧ (∀ j ≠ l.val, r.val[j]! = v.val[j]!) ∧
    AreZ r.val[l.val]!.val (V.mapIdx fun i x => if rows.val + 6 ≤ i ∧ i < rows.val + 6 + k then (if i = rows.val + 6 + l.val then 1 else 0) else x)) _ _ _ _ (by simp)
    ⟨lv, fun _ _ => rfl, hv.congr (List.ext_getElem (by simp) fun i _ _ => by simp)⟩ ?_ ?_
  · rintro m it it' r hm e ⟨h1, h2, h3⟩
    simp only [session.Session.weigh_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun z => IsZ z (if m.val = l.val then 1 else 0)) ?_ fun z hz => ?_
    · split
      · next c => rw [if_pos (by rw [c])]; exact (spec_ok _).2 isZ_one
      · next c => rw [if_neg fun q => c (UScalar.eq_of_val_eq q.symm)]; exact (spec_ok _).2 isZ_zero
    have lt : l.val < r.val.length := by omega
    rw [getElem!_pos r.val _ lt] at h3
    have lr : r.val[l.val].val.length = V.length := by simpa using h3.length
    simp only [vec_mut r l lt, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i0, hi0⟩; step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
    simp only [vec_mut' r.val[l.val] i1 (by omega), bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, by simp [h1], fun j hj => ?_, ?_⟩
    · rw [alloc.vec.Vec.set_val_eq, set_get _ lt, if_neg hj]; exact h2 j hj
    · rw [alloc.vec.Vec.set_val_eq, set_get _ lt, if_pos rfl]
      refine (set_z h3 hz i1).congr (List.ext_getElem (by simp) fun j p q => ?_)
      simp only [List.getElem_set, List.getElem_mapIdx]
      generalize V[j]'(by simpa using q) = y
      clear p q h3 hz
      split_ifs <;> first | rfl | omega
  · rintro it it' r e ⟨h1, h2, h3⟩
    simp only [session.Session.weigh_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, h3.congr (List.ext_getElem (by simp) fun j p q => ?_)⟩
    simp only [List.getElem_set, List.getElem_mapIdx]
    split_ifs <;> first | rfl | omega
theorem lanes_loop (rows : Usize) (few : rows.val ≤ 99) {f} (x : mldsa.keccak.Stream) (hx : Gives x f 0) (v : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) {n} (big : rows.val + 8 ≤ n) (lv : v.val.length = 2)
    (ln : ∀ l < 2, v.val[l]!.val.length = n) :
    Runs (session.Session.weigh_loop1 ⟨0#usize, glaze_lasting_samples.params.TOSSED⟩ rows x v) (draws (draws (drawQ f) n) 2 0) fun r y =>
      let u := y.1.mapIdx fun l v => (v.set (rows.val + 6 + l) 1).set (rows.val + 7 - l) 0
      List.Forall₂ (AreZ ·.val ·) r.val u ∧ u.map List.length = .replicate 2 n := by
  have tv := tossed_val
  unfold session.Session.weigh_loop1
  rw [← tv]
  refine Runs.draws_loop _ _ (fun xs j (r : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec zq.Zq)) => Gives r.1 f j ∧ r.2.val.length = 2 ∧
    (∀ l < 2, r.2.val[l]!.val.length = n) ∧ ∀ l < xs.length, AreZ r.2.val[l]!.val ((xs[l]!.set (rows.val + 6 + l) 1).set (rows.val + 7 - l) 0)) _ _ _ _ ⟨hx, lv, ln, nofun⟩ ?_ ?_
  · rintro k it it' ⟨a, w⟩ xs j hk e lx ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have lt : k.val < w.val.length := by omega
    have lk := h3 k.val (by omega)
    rw [getElem!_pos w.val _ lt] at lk
    simp only [session.Session.weigh_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_mut w k lt, lift, alloc.vec.Vec.deref_mut]
    have fl := Arith.Laws.fill a w.val[k.val].slice h1
    rw [show w.val[k.val].slice.length = n from lk] at fl
    rw [← Option.map_id' (x := draws (drawQ f) n j)]
    refine Runs.map fl fun ⟨b, u⟩ y hy ⟨g1, g2⟩ => ?_
    have ly : y.1.length = n := Glaze.draws_length hy
    refine spec_bind (masks_loop' rows few _ k (by omega) (by simp [h2]) (V := y.1) (by rw [alloc.vec.Vec.set_val_eq, set_get _ lt, if_pos rfl]; exact g1) (by omega))
      fun r ⟨r1, r2, r3⟩ => (spec_ok _).2 ⟨_, rfl, g2, r1, fun l hl => ?_, fun l hl => ?_⟩
    · by_cases c : l = k.val
      · rw [c, r3.length]; simp [ly]
      · rw [r2 l c, alloc.vec.Vec.set_val_eq, set_get _ lt, if_neg c]; exact h3 l hl
    · by_cases c : l = k.val
      · rw [c, List.getElem!_append_right _ _ _ lx.le, lx, Nat.sub_self]; exact r3
      · have : l < xs.length := by simp at hl; omega
        rw [r2 l c, alloc.vec.Vec.set_val_eq, set_get _ lt, if_neg c, List.getElem!_append_left _ _ _ this]; exact h4 l this
  · rintro it it' ⟨a, w⟩ xs j e lx ⟨-, h2, h3, h4⟩
    dsimp only at h2 h3 h4
    simp only [session.Session.weigh_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have rel : List.Forall₂ (AreZ ·.val ·) w.val (xs.mapIdx fun l v => (v.set (rows.val + 6 + l) 1).set (rows.val + 7 - l) 0) :=
      List.forall₂_of_length_eq_of_get (by simp; omega) fun i p q => by
        have := h4 i (by simpa using q)
        rw [getElem!_pos w.val i p, getElem!_pos xs i (by simpa using q)] at this; simpa using this
    refine (spec_ok _).2 ⟨_, rfl, rel, List.ext_getElem (by simp; omega) fun i p q => ?_⟩
    have a1 := h3 i (by simp at q; omega); have a2 := (rel.get (i := i) (by simp at q; omega) (by simpa using p)).length
    rw [getElem!_pos w.val i (by simp at q; omega)] at a1
    simp only [List.get_eq_getElem] at a2
    rw [List.getElem_map, List.getElem_replicate, ← a2, a1]

omit [Arith.Laws] in
theorem minus_eq : session.Session.weigh_loop0_loop0 = glaze_lasting.check.Session.call_loop0_loop1 := by with_unfolding_all rfl
variable [Ext] [Ring.Laws] [Matrix.Laws]
theorem chi_loop {f} (x : mldsa.keccak.Stream) (hx : Gives x f 0) {V A} (hv : Ring.IsVectors V 32 A) {m c n G} (hm : Matrix.Is m c n G) (ln : n = 256 * A.length)
    (v : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) (lv : v.val.length = 3) (lr : ∀ l < 3, v.val[l]!.val.length = G.length) (b a : alloc.vec.Vec (alloc.vec.Vec zq.Zq))
    (eb : b.val = []) (ea : a.val = []) :
    Runs (session.Session.weigh_loop0 ⟨0#usize, session.CLAIMS⟩ V m x v b a) (draws (draws (drawQ f) G.length) 3 0) fun r y => Gives r.1 f y.2 ∧ Rows r.2.1 y.1 ∧
      y.1.map List.length = .replicate 3 G.length ∧ Rows r.2.2.1 (y.1.map (Matrix.back G n)) ∧
      Rows r.2.2.2 ((y.1.map (Matrix.back G n)).map fun b => (GlazeLasting.Ring.text.adjoint 32 A b).map (-·)) := by
  have tv := claims_val; have := big_size
  unfold session.Session.weigh_loop0
  rw [← tv]
  refine Runs.draws_loop _ _ (fun xs j (r : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec zq.Zq) × alloc.vec.Vec (alloc.vec.Vec zq.Zq) × alloc.vec.Vec (alloc.vec.Vec zq.Zq)) =>
    Gives r.1 f j ∧ r.2.1.val.length = 3 ∧ (∀ l < 3, r.2.1.val[l]!.val.length = G.length) ∧ (∀ l < xs.length, AreZ r.2.1.val[l]!.val xs[l]!) ∧
    Rows r.2.2.1 (xs.map (Matrix.back G n)) ∧ Rows r.2.2.2 ((xs.map (Matrix.back G n)).map fun b => (GlazeLasting.Ring.text.adjoint 32 A b).map (-·))) _ _ _ _
    ⟨hx, lv, lr, nofun, by simp [Rows, eb], by simp [Rows, ea]⟩ ?_ ?_
  · rintro k it it' ⟨s, w, p, q⟩ xs j hk e lx ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    have lt : k.val < w.val.length := by omega
    have lk := h3 k.val (by omega)
    have lp : p.val.length = k.val := by simpa [lx] using h5.length_eq
    have lq : q.val.length = k.val := by simpa [lx] using h6.length_eq
    rw [getElem!_pos w.val _ lt] at lk
    simp only [session.Session.weigh_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_mut w k lt, lift, alloc.vec.Vec.deref_mut, minus_eq]
    have fl := Arith.Laws.fill s w.val[k.val].slice h1
    rw [show w.val[k.val].slice.length = G.length from lk] at fl
    rw [← Option.map_id' (x := draws (drawQ f) G.length j)]
    refine Runs.map fl fun ⟨s', u⟩ y hy ⟨g1, g2⟩ => ?_
    have ly : y.1.length = G.length := Glaze.draws_length hy
    have lt' : k.val < (w.set k ⟨u⟩).val.length := by simpa using lt
    simp only [Std.uncurry_apply_pair, vec_at _ k lt', bind_tc_ok]
    refine spec_bind (Matrix.Laws.back _ hm (chi := y.1) (by simpa using g1) ly) fun d hd => spec_bind (push_val _ _ (by omega)) fun p' hp' => ?_
    have lp' : k.val < p'.val.length := by simp [hp', lp]
    rw [vec_at _ k lp', bind_tc_ok]
    refine spec_bind (Ring.Laws.adjoint _ 32 A _ (Matrix.back G n y.1) hv (by simpa [hp', ← lp] using hd) (by simp [Matrix.back, ln])) fun t ht =>
      spec_bind (GlazeLasting.Check.negated_loop t ht) fun t' ht' => spec_bind (push_val _ _ (by omega)) fun q' hq' => (spec_ok _).2
        ⟨_, rfl, g2, by simpa using h2, fun l hl => ?_, fun l hl => ?_, by rw [Rows, hp', List.map_append]; exact rel_push h5 hd,
          by rw [Rows, hq', List.map_append, List.map_append]; exact rel_push h6 ht'⟩
    · rw [alloc.vec.Vec.set_val_eq, set_get _ lt]; split
      · exact g1.length.trans ly
      · exact h3 l hl
    · rw [alloc.vec.Vec.set_val_eq, set_get _ lt]; split <;> rename_i c
      · rw [c, List.getElem!_append_right _ _ _ lx.le, lx, Nat.sub_self]; exact g1
      · have : l < xs.length := by simp at hl; omega
        rw [List.getElem!_append_left _ _ _ this]; exact h4 l this
  · rintro it it' ⟨s, w, p, q⟩ xs j e lx ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h2 h3 h4
    simp only [session.Session.weigh_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, List.forall₂_of_length_eq_of_get (by dsimp only; omega) fun i a b => ?_, List.ext_getElem (by simp; omega) fun i a b => ?_, h5, h6⟩
    · have := h4 i b
      rwa [getElem!_pos w.val i a, getElem!_pos xs i b] at this
    · have i3 : i < xs.length := by simpa using a
      rw [List.getElem_map, List.getElem_replicate, ← getElem!_pos xs i i3, ← (h4 i i3).length, h3 i (by omega)]
theorem weigh_spec [Class.Laws] {s : session.Session} {σ : Sess} (t dg : Std.Array U8 64#usize) (hq : planOf s.plan = σ.plan) (f : σ.Fine) (hv : Ring.IsVectors s.vectors 32 σ.a)
    (hm : Option.Rel (Matrix.Is · σ.plan.cls σ.plan.n) s.matrix σ.matrix) :
    Runs (s.weigh t dg) (weigh σ (bytes t.val) (bytes dg.val)).run fun r y =>
      Alike (fun e w => EarlyIs e w ∧ Shaped σ.plan.rows σ.plan.n σ.plan.handed w) r.1 y ∧ r.2 = { s with matrix := none } := by
  have := big_size; have g := f.plan.2.2.2.1; have rs := sess_small σ; have tv := tossed_val; have cv := claims_val
  unfold session.Session.weigh weigh
  simp only [core.option.Option.take, Std.uncurry_apply_pair, lift, bind_tc_ok]
  refine gate (due_alike hm) (fun e _ => by simp [residual_err, Alike]) fun m G _ hG => ?_
  have lG : G.length = σ.plan.rows := hG.rows.1
  refine Runs.step (spec_mono (Sums.rows_spec _) fun rows hr => ?_)
  rw [hq, ← lG] at hr
  refine Runs.step (spec_mono (Glaze.Argument.labelled_after _ "glaze-levers/early" (by decide) (by decide) (by simp)) fun x hx =>
    Runs.step (spec_mono (Glaze.Argument.after_absorb x _ hx) fun x1 hx1 => Runs.step (spec_mono (Glaze.Argument.after_finish x1 hx1) fun x2 hx2 => ?_)))
  rw [List.nil_append, Array.val_to_slice] at hx2
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ =>
    Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ (clone_vec _ (fun _ => rfl) _)) fun v ⟨ev, lv⟩ => ?_))
  rw [go_opt, ← lG]
  refine Runs.bind (chi_loop x2 hx2 hv hG (by rw [f.vectors]; rfl) v (by rw [ev, cv]; simp) (fun l hl => ?_) _ _ rfl rfl) ?_
  · rw [ev, getElem!_pos _ l (by simpa [cv] using hl), List.getElem_replicate]; simp at lz; omega
  rintro ⟨x3, chi, back, la⟩ ⟨Chi, i⟩ - ⟨g0, g1, g2, g3, g4⟩
  simp only [Std.uncurry_apply_pair, Array.to_slice_mut]
  rw [go_opt]
  have fl := Arith.Laws.fill x3 (Array.repeat 3#usize zq.Zq.ZERO).to_slice g0
  rw [show (Array.repeat 3#usize zq.Zq.ZERO).to_slice.length = 3 by simp] at fl
  refine Runs.bind fl ?_
  rintro ⟨_, be⟩ ⟨Beta, _⟩ eb ⟨b1, -⟩
  have lB : Beta.length = 3 := Glaze.draws_length eb
  simp only [Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (Glaze.Argument.labelled_after _ "glaze-levers/early-columns" (by decide) (by decide) (by simp)) fun y hy =>
    Runs.step (spec_mono (Glaze.Argument.after_absorb y _ hy) fun y1 hy1 => Runs.step (spec_mono (Glaze.Argument.after_finish y1 hy1) fun y2 hy2 => ?_)))
  rw [List.nil_append, Array.val_to_slice] at hy2
  have eg : s.plan.groups.val = σ.plan.groups := by rw [← hq]; rfl
  refine Runs.step (spec_mono (Sums.first_spec _ s.plan.groups (by omega)) fun c ec => ?_)
  rw [hq, eg] at ec
  have ec : c.val = G.length + σ.plan.handed := by rw [ec, lG, Plan.first, Plan.handed]; omega
  have eh : σ.plan.handed = 8 + 10 * σ.plan.groups := rfl
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ =>
    Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ (clone_vec _ (fun _ => rfl) _)) fun v ⟨ev, lv⟩ => ?_))
  rw [go_opt]
  refine Runs.bind (lanes_loop rows (by omega) y2 hy2 v (n := G.length + σ.plan.handed) (by omega) (by rw [ev, tv]; simp) fun l hl => ?_) fun ln ⟨U, _⟩ _ ⟨u1, u2⟩ => Runs.some ?_
  · rw [ev, getElem!_pos _ l (by simpa [tv] using hl), List.getElem_replicate]; simp at lz; omega
  rw [Check.powers_eq]
  refine spec_bind (GlazeLasting.Check.powers_spec _ (beta := Beta) (by
    have lb : be.val.length = 3 := b1.length.trans lB
    rw [Array.val_to_slice, Std.Array.from_slice_val _ _ (by simpa using lb)]; exact b1) (by omega)) fun p hp => ?_
  have three := (row_at g2).1
  rw [hr] at u1 u2
  refine (spec_ok _).2 ⟨⟨⟨g1, g3, g4, (powers_three lB).2 hp, u1⟩, g2, ?_, ?_, lB, u2⟩, rfl⟩ <;> rw [List.eq_replicate_iff] <;>
    simp [three, Matrix.back, Check.adjoint_length]

end Refine.GlazeLevers.Session
