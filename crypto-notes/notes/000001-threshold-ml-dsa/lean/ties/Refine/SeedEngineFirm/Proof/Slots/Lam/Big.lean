import Refine.SeedEngineFirm.Proof.Slots.Lam.Whole
import Refine.SeedEngine.Proof.Ring.Cross
import Refine.SeedEngine.Proof.Ring.Spread
import Refine.SeedEngine.Proof.Ring.Star
import Refine.SeedEngine.Proof.Keys
/-! # Groups, stars and factors in the ring over 2^n -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
open Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
variable {n : ℕ} {P : Plan} {s : store.Store} {x : Mem}

theorem seen_points (h1 : 1 ≤ n) (hs : Stands P s x) {w : ℕ} (hw : w < P.nodes.val.length) {k} (hr : (node P w).ring = .Z k) :
    (Wide.seen n P s).points w = lifted (deg P) n (x.points w) := by
  rw [seen_eq h1 hs]
  simp only [seenOf, if_pos hw, hr]
  cases x.points w <;> rfl
theorem lanes_at (h1 : 1 ≤ n) (hs : Stands P s x) {w c : ℕ} {k} (hw : IsWire P w (.Z k) c) (t : (x.points w).There) :
    Wired s (deg P) c w ∧ (lifted (deg P) n (x.points w)).length = c ∧
      ∀ i, (lifted (deg P) n (x.points w)).getD i 0 = pt (zetaL (deg P) n) (deg P) c (words s w) i := by
  have p := has_points hs hw t
  obtain ⟨a, r, rfl⟩ := hw
  rw [← seen_points h1 hs a r]
  exact ⟨HasPoints.wired p, HasPoints.length p, HasPoints.getD h1 p⟩
theorem lifted_value {m h : ℕ} (hm : Degree m) (p : 1 ≤ h) (c : ℕ) :
    along (zetaL m n) m ((coordsZ m h (c : Lam h))[·]!) = readAt (genL n) (c : Lam h) := by
  rw [readAt_cast p, ← along_const (zetaL m n) (degree_pos hm), ← along_const (zetaL m h) (degree_pos hm)]
  exact along_congr _ fun i hi => by rw [coordsZ_along hm p _ hi]; split <;> simp
theorem seen_publics (h1 : 1 ≤ n) (hs : Stands P s x) {u c : ℕ} {k} (hu : IsShown P u (.Z k) c) (k1 : 1 ≤ k.val) (t : (x.publics u).There) :
    (Wide.seen n P s).publics u = lifted (deg P) n (x.publics u) := by
  obtain ⟨d, -, v⟩ := public_vec hs hu.1 hu.2.2.2
  obtain ⟨l, b, -, kb, -, e⟩ := vec_Z (hu.2.1 ▸ v) t
  rw [seen_eq h1 hs]
  simp only [seenOf, if_pos hu.1, e, Vec.ls, lifted, pointsZ, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, along, sum_range_one, pow_zero, mul_one]
  exact (lifted_value (degree_deg P) (k1.trans kb) _).symm

theorem forms_pairs {R : Type} [CommRing R] {b : ℕ} {p c : ℕ → ℕ → R} (h : ∀ m < b, p m m = c m m)
    (h' : ∀ k < b, ∀ m < k, p m k + p k m = c m k + c k m) : Check.Proof.Forms b p c := forms_of_pairs h h'
theorem small_ok (hP : Valid P.terms) : keys.Terms.small P.terms ⦃ e => IsSmall e (deg P) ⦄ := small_spec _ hP

section Groups
variable (h1 : 1 ≤ n) (h : n ≤ 32) (hs : Stands P s x) {g : check.Groups lam.Lam} (hg : Ready (fieldL (deg P) n) P x g)
include h1 hs hg
theorem entry_lanes {e} (he : e ∈ g.entries.val) {w} (hw : w ∈ [e.left.val, e.right.val]) : Wired s (deg P) (cnt P w) w ∧
    256 * e.group.val ≤ cnt P w ∧ ∀ i, (lifted (deg P) n (x.points w)).getD i 0 = pts (zetaL (deg P) n) (deg P) (cnt P) s w i := by
  obtain ⟨a, ⟨k, r, -⟩, c, t⟩ := (hg.named e he).2.2 w hw
  have := lanes_at h1 hs ⟨a, r, rfl⟩ t
  exact ⟨this.1, c.le, this.2.2⟩
theorem named {c : check.ring.Side U32} (e1 : c.entries.val = g.entries.val) (e2 : c.weights.val.length = g.weights.val.length) :
    ∀ e ∈ c.entries.val, Named s (deg P) (cnt P) c.weights.val.length e := fun e he => by
  rw [e1] at he
  have a := entry_lanes h1 hs hg he (w := e.left.val) (by simp)
  have b := entry_lanes h1 hs hg he (w := e.right.val) (by simp)
  exact ⟨a.1, b.1, a.2.1, b.2.1, e2 ▸ (hg.named e he).1⟩
theorem left_eq {u : List P32} (hu : Same n u g.weights.val) : leftAt (genL n) (rd (el32 n) u) (pts (zetaL (deg P) n) (deg P) (cnt P) s) g.entries.val =
    ((leftLanes (fieldL (deg P) n).toChecks (elL n) g x.points).getD · 0) := funext fun k => by
  rw [leftLanes, getD_groups (by simp [fieldL]), leftAt]
  exact rd_congr (fun e he => by rw [rd_getD, hu.2, ← (entry_lanes h1 hs hg he (by simp)).2.2]; rfl) _
theorem right_eq : rightAt (pts (zetaL (deg P) n) (deg P) (cnt P) s) g.entries.val =
    ((rightLanes (fieldL (deg P) n).toChecks g x.points).getD · 0) := funext fun k => by
  rw [rightLanes, getD_groups (by simp [fieldL]), rightAt]
  exact rd_congr (fun e he => by rw [← (entry_lanes h1 hs hg he (by simp)).2.2]; rfl) _
include h
theorem cross_law (W : Words64) (hP : Valid P.terms) : lam.Lam.Insts.Seed_engineCheckBig.cross P s g ⦃ r => r.val.length = 64 ∧
    Check.Proof.Forms 8 (fun m k => (r.val.map (elL n)).getD (m * 8 + k) 0) (cross (leftLanes (fieldL (deg P) n).toChecks (elL n) g x.points)
      (rightLanes (fieldL (deg P) n).toChecks g x.points) (256 * g.size.val)) ⦄ := by
  have c := hg.size.2
  unfold lam.Lam.Insts.Seed_engineCheckBig.cross check.ring.firm.cross_of
  refine spec_bind (small_ok hP) fun e he => spec_bind (narrow_spec h _) fun v hv => ?_
  rw [deref_val] at hv
  simp only [bind_assoc]
  refine spec_bind (side_spec W h1 h he v _ _) fun c ⟨p, ew, ee, _⟩ => ?_
  rw [deref_val] at ee
  refine spec_bind (cross_spec W (laws32 h) (root_L n) c p s (cnt P) (ee ▸ hg.some) (by rw [ee]; unfold cap at *; omega)
    (named h1 hs hg ee (ew ▸ hv.1))) fun t ht => spec_bind (widen_spec W h t _ (by simp [ht.1])) ?_
  rintro ⟨_, r⟩ ⟨z, ez, hz⟩
  obtain rfl : r.val = z := ez
  rw [ew, ee, left_eq h1 hs hg hv, right_eq h1 hs hg, ← hg.size.1] at ht
  refine (spec_ok _).2 ⟨hz.1 ▸ ht.1, forms_pairs (fun m hm => ?_) fun k hk m hm => ?_⟩ <;>
    simp only [rd_getD, ← hz.2]
  exacts [ht.2.1 m hm, ht.2.2 k hk m hm]
theorem fold_law (W : Words64) (hP : Valid P.terms) (a next : Slice lam.Lam) (ha : a.val.length = 8) (u v : alloc.vec.Vec lam.Lam) (hu : u.val = [])
    (hv : v.val = []) : lam.Lam.Insts.Seed_engineCheckBig.fold P s g a next u v ⦃ u' v' =>
      u'.val.map (elL n) = blend (a.val.map (elL n)) (256 * g.size.val) (leftLanes (fieldL (deg P) n).toChecks (elL n) g x.points) ∧
      v'.val.map (elL n) = blend (a.val.map (elL n)) (256 * g.size.val) (rightLanes (fieldL (deg P) n).toChecks g x.points) ⦄ := by
  have c := hg.size.2
  have sz := upto_le g.entries.val.length (b := 8) (by norm_num)
  unfold cap at c
  unfold lam.Lam.Insts.Seed_engineCheckBig.fold check.ring.firm.spread_of
  refine spec_bind (small_ok hP) fun e he => spec_bind (narrow_spec h _) fun w hw => spec_bind (narrow_spec h a) fun b hb => ?_
  rw [deref_val] at hw
  simp only [uncurry_apply_pair, bind_assoc]
  refine spec_bind (ceil_ok _ _ (by simp)) fun i ei => spec_bind (Polys.Ring.mul_ok W _ _ (by simp at ei ⊢; omega)) fun len _ => ?_
  refine spec_bind (side_spec W h1 h he w _ _) fun c ⟨p, ew, ee, _⟩ => ?_
  rw [deref_val] at ee
  refine spec_bind (spread_out_spec W (laws32 h) (root_L n) c p s (cnt P) (ee ▸ hg.some) (by rw [ee]; omega)
    (named h1 hs hg ee (ew ▸ hw.1)) _ (by simpa [hb.1] using ha) _ _ rfl rfl) ?_
  rintro ⟨t, t'⟩ ht
  dsimp only at ht
  rw [ew, ee, left_eq h1 hs hg hw, right_eq h1 hs hg, ← hg.size.1, deref_val] at ht
  have := hg.size.1
  refine spec_bind (widen_spec W h t _ (by simp [hu, ht.1]; omega)) ?_
  rintro ⟨_, r⟩ ⟨z, ez, hz⟩
  refine spec_bind (widen_spec W h t' _ (by simp [hv, ht.2.1]; omega)) ?_
  rintro ⟨_, r'⟩ ⟨z', ez', hz'⟩
  refine (spec_ok _).2 ⟨?_, ?_⟩
  · rw [show r.val = _ from ez, hu, List.nil_append, blend, List.length_map, ha]
    exact hz.map ht.1 fun k hk => (ht.2.2 k hk).1.trans (by simp only [rd_getD, ← hb.2])
  · rw [show r'.val = _ from ez', hv, List.nil_append, blend, List.length_map, ha]
    exact hz'.map ht.2.1 fun k hk => (ht.2.2 k hk).2.trans (by simp only [rd_getD, ← hb.2])
end Groups

theorem shift_loop (W : Words64) (h : n ≤ 32) (w : Slice lam.Lam) (hw : w.val.length < cap) (b : Usize) (hb : b.val ≤ 32) : (do
    let i ← 256#usize * Slice.len w
    lam.Lam.Insts.Seed_engineCheckBig.lower_loop ⟨0#usize, i⟩ w b) ⦃ u => u.val.map (elL n) = (w.val.map (elL n)).map (· * 2 ^ b.val) ⦄ := by
  unfold cap at hw
  refine spec_bind (Polys.Ring.mul_ok W _ _ (by simp; omega)) fun stop es => ?_
  have es : stop.val = 256 * w.val.length := by simpa using es
  unfold lam.Lam.Insts.Seed_engineCheckBig.lower_loop
  refine index_loop _ (fun k (r : Slice lam.Lam) => r.val.length = w.val.length ∧ ∀ g, ∀ a < 256,
    rd (cell (w64 (Lam n)) a) r.val g = rd (cell (w64 (Lam n)) a) w.val g * if 256 * g + a < k then 2 ^ b.val else 1) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨g1, g2⟩
    simp only [lam.Lam.Insts.Seed_engineCheckBig.lower_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (div_ok _ _ (by simp)) fun i1 e1 => spec_bind (rem_ok _ _ (by simp)) fun i2 e2 => ?_
    have e1 : i1.val = i.val / 256 := e1
    have e2 : i2.val = i.val % 256 := e2
    refine spec_bind (slice_at r i1 (by omega)) fun l hl => spec_bind (get_array (w64 (Lam n)) l i2 (by simp; omega)) fun y ey => ?_
    step as ⟨z, ez, _⟩
    refine spec_bind (div_ok _ _ (by simp)) fun i6 e6 => spec_bind (rem_ok _ _ (by simp)) fun i7 e7 => ?_
    obtain rfl : i1 = i6 := by scalar_tac
    obtain rfl : i2 = i7 := by scalar_tac
    refine spec_bind (slice_lend r i1 (by omega)) ?_
    rintro ⟨l1, back⟩ ⟨h1, eb⟩
    obtain rfl := hl.eq h1
    refine spec_bind (array_put l i2 _ (by simp; omega)) fun a ea => (spec_ok _).2 ⟨_, rfl, by simp [eb, g1], fun g c hc => ?_⟩
    rw [eb, rd_set]
    split
    · next k =>
      rw [k.1, Polys.cell, ea, rd_set]
      have := g2 i1.val c hc
      rw [hl.rd, Polys.cell] at this
      split
      · next k' =>
        rw [k'.1, if_neg (by omega), mul_one, ← ey] at this
        rw [k'.1, if_pos (by omega), ← this]
        simp only [num, UScalar.cast_val_eq, ez, Nat.shiftLeft_eq]
        rw [cast_mod_pow (two_pow_L (by simp; omega)), cast_mod_pow (two_pow_L (by simp; omega)), U64.size, U64.numBits,
          cast_mod_pow (two_pow_L (by simp; omega))]
        push_cast; rfl
      · next k' => rw [this]; exact congrArg _ (if_congr (by simp at k'; omega) rfl rfl)
    · next k => rw [g2 g c hc]; exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' r e ⟨g1, g2⟩
    simp only [lam.Lam.Insts.Seed_engineCheckBig.lower_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rd_list (by simp [g1]) fun j => ?_⟩
    rw [List.map_map, rd_getD, elL_eq, Polys.Ring.rd_ev]
    by_cases c : j < w.val.length
    · rw [← rd_get c, Function.comp, rd_get (φ := ev _ _) c, Polys.Ring.rd_ev, mul_comm, ← sm_mul]
      exact sm_congr fun a ha => by rw [g2 j a ha, if_pos (by simp at ha; omega), mul_comm]
    · rw [rd_past (by omega)]; exact sm_zero fun a _ => rd_past (by omega)
theorem lower_law (W : Words64) (m : ℕ) (h : n ≤ 32) (w : Slice lam.Lam) (hw : w.val.length < cap) {r}
    (hr : (fieldL m n).narrow r ∨ r = (fieldL m n).whole) : lam.Lam.Insts.Seed_engineCheckBig.lower w r (fieldL m n).whole ⦃ u =>
      u.val.map (elL n) = (w.val.map (elL n)).map (· * (fieldL m n).shift r) ⦄ := by
  unfold lam.Lam.Insts.Seed_engineCheckBig.lower
  rcases hr with ⟨k, rfl, -, kn⟩ | rfl
  · have e := usize_mk_val n (by have := big W; omega)
    exact spec_bind (sub_ok _ k (e.symm ▸ kn)) fun b eb => spec_mono (shift_loop W h w hw b (by omega)) fun u hu => by rw [hu, eb, e]; rfl
  · exact spec_bind (Pₘ := fun b => b = 0#usize) ((spec_ok _).2 rfl) fun b eb => spec_mono (shift_loop W h w hw b (by simp [eb])) fun u hu => by
      rw [hu, eb]; simp [fieldL]

theorem weight_on (m : ℕ) (L : Line) (w : List lam.Lam) (i : ℕ) :
    rowWeight ((fieldL m n).on L) (L, w.map (elL n)) i = rd (elL n) w (i / 256) * genL n ^ (i % 256) := by
  rw [← rd_getD]; exact if_pos rfl
theorem star_shape (hP : Base P) {L : Line} {k} (ring : L.ring = .Z k) (hf : FormOk P L.form L.ring L.count.val) {a} (ha : L.form.star = some a) :
    ∃ G p, (0 < p ∧ 256 * (p * G) < cap) ∧ L.count.val = 256 * G ∧ IsWire P a.1.val L.ring (256 * (p * G)) ∧ IsWire P a.2.val L.ring (256 * p) := by
  obtain ⟨p, b, ⟨-, ⟨G, e⟩, c⟩ | ⟨c, -⟩⟩ := hf.1 a ha
  · rw [e, ← Nat.mul_assoc, Nat.mul_comm p, Nat.mul_assoc] at c
    have := (hP.nodes _ b.1).1
    exact ⟨G, p, ⟨by have := b.2.2; omega, c.2.2 ▸ (hP.nodes _ c.1).2⟩, e, c, b⟩
  · rw [ring] at c; simp at c
theorem starred_law (W : Words64) (h1 : 1 ≤ n) (h : n ≤ 32) (hP : Base P) (hs : Stands P s x) {L : Line} (hL : Narrow (fieldL (deg P) n) P x L)
    (w : Slice lam.Lam) (u v : alloc.vec.Vec lam.Lam) (hw : L.form.star ≠ none → upto L.count.val 256 ≤ w.val.length) (hu : u.val.length < 2 ^ 48)
    (hv : v.val.length < 2 ^ 48) : lam.Lam.Insts.Seed_engineCheckBig.starred P s L w u v ⦃ u' v' =>
      Grows (fun _ => True) (elL n) u.val u'.val (starLefts (fieldL (deg P) n) x.points (L, w.val.map (elL n))) ∧
      Grows (fun _ => True) (elL n) v.val v'.val (starRights (fieldL (deg P) n).toChecks x.points (L, w.val.map (elL n))) ∧
      u'.val.length = u.val.length + L.form.star.elim 0 fun a => (node P a.2.val).count.val ⦄ := by
  obtain ⟨k, ring, -⟩ := hL.ring
  unfold lam.Lam.Insts.Seed_engineCheckBig.starred Slots.starLefts starRights
  cases es : L.form.star with
  | none => exact (spec_ok _).2 ⟨grows_nil _, grows_nil _, rfl⟩
  | some a =>
    obtain ⟨G, p, ⟨p0, big⟩, eG, ca, cb⟩ := star_shape hP ring hL.form.1 es
    obtain ⟨a, b⟩ := a
    have c0 := hL.count.1
    obtain ⟨wa, la, ga⟩ := lanes_at h1 hs (ring ▸ ca) (hL.form.2.2 _ (by simp [reads, starWires, es]))
    obtain ⟨wb, lb, gb⟩ := lanes_at h1 hs (ring ▸ cb) (hL.form.2.2 _ (by simp [reads, starWires, es]))
    have hw := hw (by simp [es])
    have up : upto L.count.val 256 = G := by rw [eG, upto]; omega
    have pG : p ≤ p * G := Nat.le_mul_of_pos_right _ (by omega)
    unfold cap at big
    refine spec_bind (ceil_ok _ _ (by simp)) fun i ei => ?_
    have ei : i.val = G := up ▸ ei
    refine spec_bind (slice_to w i (by omega)) fun t et => spec_bind (narrow_spec h t) fun w1 hw1 => spec_bind (small_ok hP.terms) fun e he => ?_
    unfold check.ring.firm.star_of
    simp only [lift, bind_tc_ok, uncurry_apply_pair, bind_assoc]
    refine fetch s b wb.1 fun y _ => spec_bind (div_ok _ _ (by rw [he.2.1]; exact degree_pos he.1)) fun room _ => ?_
    refine spec_bind (side_spec W h1 h he w1 _ _) fun c ⟨pw, ew, _, ex, ey⟩ => ?_
    refine spec_bind (Polys.Ring.star_spec W (laws32 h) (root_L n) c pw s a b 0#usize (G := G) (p := p) (by omega) p0 (by rw [Nat.mul_comm]; omega) wa wb
      (by simp [ew, hw1.1, et]; omega) (by simp [ex]) (by simp [ey])) fun c' ⟨_, z, z', ez, ez', lz, lz', hz⟩ => ?_
    rw [ex, List.nil_append] at ez
    rw [ey, List.nil_append] at ez'
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (widen_spec W h _ _ (by rw [ez]; omega)) ?_
    rintro ⟨_, r⟩ ⟨q, eq, hq⟩
    refine spec_bind (widen_spec W h _ _ (by rw [ez']; omega)) ?_
    rintro ⟨_, r'⟩ ⟨q', eq', hq'⟩
    rw [ez] at hq
    rw [ez'] at hq'
    refine (spec_ok _).2 ⟨⟨q, eq, fun _ _ => trivial, ?_⟩, ⟨q', eq', fun _ _ => trivial, ?_⟩, ?_⟩
    · simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show (fieldL (deg P) n).lanes = lifted (deg P) n from rfl, lb, Nat.mul_div_cancel_left _ (by norm_num)]
      refine hq.map lz fun j hj => (hz j hj).1.trans ?_
      rw [starLeft, eG]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [ga, weight_on, ew, show rd (ev _ _) w1.val _ = _ from hw1.2 _, et, rd_take, if_pos (by simp; omega)]
      simp
    · simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hq'.map lz' fun j hj => (hz j hj).2]
      exact ext_getD (by simp [fieldL, lb]) fun j hj => by rw [getD_range_map, if_pos (by simpa using hj), ← gb]; rfl
    · rw [show r.val = _ from eq, List.length_append, ← hq.1, lz, ← cb.2.2]; rfl

end Refine.SeedEngineFirm.Slots
