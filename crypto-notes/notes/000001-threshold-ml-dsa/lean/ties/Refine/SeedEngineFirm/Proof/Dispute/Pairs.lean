import Refine.SeedEngineFirm.Proof.Dispute.Shared
import Refine.SeedEngineFirm.Proof.Dispute.Gaps
/-! # A preparer's answers on the pads of a pair -/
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

variable {a : answer.Own T} {o : Own R}

theorem shared_ends (P : Plan) (pair : ℕ) {a z : ℕ} (hz : z ≤ (shared P pair).length) :
    let B := before (sharedPlaces P pair) (sumLanes P)
    range' (shared P pair) a (min z (B 0)) = [] ∧ range' (shared P pair) a (min z (B (sharedPlaces P pair).length)) = range' (shared P pair) a z :=
  ⟨range'_nil _ (by simp [before]), by rw [before_all _ _ le_rfl, ← shared_length, min_eq_left hz]⟩
theorem shared_place {P : Plan} {pair k} (hk : k ∈ sharedPlaces P pair) : k < (summed P).length := by
  rw [sharedPlaces_eq] at hk; exact List.mem_range.1 (List.mem_filter.1 hk).1
theorem shared_pads_spec (h : Mine C I u v a o) (l x z : Usize) (ne : l.val ≠ o.me) (hl : l.val < 32) (hx : x.val ≤ z.val)
    (hz : z.val ≤ (shared v.P (2 ^ o.me + 2 ^ l.val)).length) : answer.Own.shared_pads I a u l x z ⦃ r => ∃ w, r = some w ∧
      nats w.val = (range' (shared v.P (2 ^ o.me + 2 ^ l.val)) x.val z.val).map (padNat v o l.val) ∧ ∀ e ∈ w.val, e.val < SeedEngine.q ⦄ := by
  have M := umax h.words
  have cap := cap_eq
  obtain ⟨m1, -, m3⟩ := h.number
  unfold answer.Own.shared_pads answer.Own.shared_pads_loop
  refine pair_of _ _ (by omega) hl (by omega) fun B eB => ?_
  rw [m1] at eB
  rw [h.sees.1]
  refine spec_bind (shared_spec h.words h.facts B) ?_
  rintro ⟨pl, bf⟩ ⟨sh, -, top⟩
  rw [eB] at sh top
  have sh' : IsShared v.P (2 ^ o.me + 2 ^ l.val) pl.val bf.deref.val := by rw [deref_val]; exact sh
  obtain ⟨e0, e1⟩ := shared_ends v.P _ (a := x.val) hz
  step as ⟨d, _⟩
  refine span_loop stepsSize _ (fun k (w : alloc.vec.Vec U32) => nats w.val = (range' (shared v.P (2 ^ o.me + 2 ^ l.val)) x.val
    (min z.val (before (sharedPlaces v.P (2 ^ o.me + 2 ^ l.val)) (sumLanes v.P) k))).map (padNat v o l.val) ∧ ∀ e ∈ w.val, e.val < SeedEngine.q)
    _ _ _ _ ⟨by rw [show (0#usize).val = 0 from rfl, e0]; rfl, by simp⟩ ?_ ?_
  · rintro k it it' w - hk e ⟨g1, g2⟩
    have hk : k.val < pl.val.length := by simpa using hk
    have hk' : k.val < (sharedPlaces v.P (2 ^ o.me + 2 ^ l.val)).length := by rw [← sh.1]; simpa using hk
    have nx := before_succ _ (sumLanes v.P) hk'
    simp only [answer.Own.shared_pads_loop.body, e, bind_tc_ok]
    refine spec_bind (within_spec sh' k x z hk) ?_
    rintro ⟨f, t⟩ ⟨ef, et⟩
    rw [shared_step _ _ hk', List.map_append, ← g1, ← ef, ← et]
    simp only [uncurry_apply_pair]
    split
    · next c =>
      have c : f.val < t.val := c
      refine spec_bind (summed_spec _) fun s es => spec_bind (nats_at sh.1 k hk') fun i ei => ?_
      have mem := List.getElem_mem hk'
      refine spec_bind (slice_at es i (ei ▸ shared_place mem)) fun y ey => spec_bind (sh.cell k hk.le) fun j ej => ?_
      have : j.val ≤ f.val := by omega
      step as ⟨n, en⟩
      step as ⟨m, em⟩
      have call := pads_at_spec h l y.place n m ne mem (by rw [ey, ei]) (by omega) (by omega)
      rw [h.sees.eta]
      refine spec_bind call ?_
      rintro _ ⟨r, rfl, r1, r2⟩
      simp only [branch_some, bind_tc_ok]
      have l1 : w.val.length ≤ z.val := by
        rw [← nats_length, g1, List.length_map, range'_length _ ((min_le_left ..).trans hz)]; omega
      have l2 : r.val.length = m.val := by simpa using congrArg List.length r1
      refine spec_bind (extend_spec' _ (fun _ => rfl) w r.deref (by rw [deref_val]; omega)) fun w' ew => (spec_ok _).2 (.inl ⟨_, rfl, ?_, ?_⟩)
      · rw [ew, nats_append, deref_val, r1, List.map_map, en, em, ej]; rfl
      · rw [ew, deref_val]; exact fun e m => (List.mem_append.1 m).elim (g2 e) (r2 e)
    · next c =>
      have c : ¬ f.val < t.val := c
      exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [show t.val - f.val = 0 by omega]; simp, g2⟩)
  · rintro it it' w e ⟨g1, g2⟩
    simp only [answer.Own.shared_pads_loop.body, e, bind_tc_ok]
    rw [show max (0#usize).val pl.len.val = _ from (Nat.zero_max _).trans (len_nats sh.1), e1] at g1
    exact (spec_ok _).2 ⟨_, rfl, w, rfl, g1, g2⟩
theorem pair_weights_spec [X : Ext] {aes} (A : Aes X aes) (h : On C I u v.toSeen) (hc : IsCache cache v.toSeen) (hF : C.whole = .F) (pair : U32)
    (a z : Usize) (ha : a.val < z.val) (hz : z.val ≤ (shared v.P pair.val).length) : answer.pair_weights I u cache pair a z ⦃ r c =>
      IsCache c v.toSeen ∧ ∃ w, r = some w ∧ C.Are w.val ((range' (shared v.P pair.val) a.val z.val).map (laneWeight C v)) ⦄ := by
  have M := umax h.words
  have cap := cap_eq
  unfold answer.pair_weights answer.pair_weights_loop
  rw [h.sees.1]
  refine spec_bind (shared_spec h.words h.facts pair) ?_
  rintro ⟨pl, bf⟩ ⟨sh, -, top⟩
  have sh' : IsShared v.P pair.val pl.val bf.deref.val := by rw [deref_val]; exact sh
  obtain ⟨e0, e1⟩ := shared_ends v.P _ (a := a.val) hz
  step as ⟨d, _⟩
  refine span_loop stepsSize _ (fun k (w : sums.Cache × alloc.vec.Vec T) => IsCache w.1 v.toSeen ∧ C.Are w.2.val ((range' (shared v.P pair.val) a.val
    (min z.val (before (sharedPlaces v.P pair.val) (sumLanes v.P) k))).map (laneWeight C v)))
    _ _ _ _ ⟨hc, by rw [show (0#usize).val = 0 from rfl, e0]; exact are_nil⟩ ?_ ?_
  · rintro k it it' ⟨c, w⟩ - hk e ⟨g1, g2⟩
    have hk : k.val < pl.val.length := by simpa using hk
    have hk' : k.val < (sharedPlaces v.P pair.val).length := by rw [← sh.1]; simpa using hk
    have nx := before_succ _ (sumLanes v.P) hk'
    simp only [answer.pair_weights_loop.body, e, bind_tc_ok]
    refine spec_bind (within_spec sh' k a z hk) ?_
    rintro ⟨f, t⟩ ⟨ef, et⟩
    rw [shared_step _ _ hk', List.map_append, ← ef, ← et]
    simp only [uncurry_apply_pair]
    split
    · next q =>
      have q : f.val < t.val := q
      refine spec_bind (summed_spec _) fun s es => spec_bind (nats_at sh.1 k hk') fun i ei => ?_
      have lt := shared_place (List.getElem_mem hk')
      refine spec_bind (slice_at es i (ei ▸ lt)) fun y ey => ?_
      rw [ei] at ey
      have mem : y ∈ summed v.P := ey ▸ bang_mem lt
      obtain ⟨t1, t2, -⟩ := sum_tie h.facts mem
      have call := link_spec A h.words h.sees h.facts g1
      rw [h.sees.eta]
      refine spec_bind call ?_
      rintro ⟨r, c'⟩ ⟨k1, k2, k3⟩
      have : v.link.isSome := by
        have := h.facts.link
        split at this
        · simp [this.2.2.2] at mem
        · exact this.2.1
      obtain ⟨tr, rfl⟩ := Option.isSome_iff_exists.1 (k2.2 this)
      simp only [uncurry_apply_pair, branch_some, bind_tc_ok]
      refine spec_bind (sh.cell k hk.le) fun j ej => ?_
      have : j.val ≤ f.val := by omega
      step as ⟨n, en⟩
      step as ⟨m, em⟩
      rw [sumLanes, ← ey] at nx
      refine spec_bind (tie_weights_spec A h (k3 tr rfl) y.tie n m (h.facts.sums.2 y mem).1 (t1.trans hF.symm) (by omega)) fun r er => ?_
      have l1 : w.val.length ≤ z.val := by
        rw [Are.length g2, List.length_map, range'_length _ ((min_le_left ..).trans hz)]; omega
      have l2 : r.val.length = m.val := by simpa using Are.length er
      refine spec_bind (extend_spec' _ h.laws.whole.clone w r.deref (by rw [deref_val]; omega)) fun w' ew => (spec_ok _).2 (.inl ⟨_, rfl, k1, ?_⟩)
      rw [ew, deref_val]
      refine Are.append g2 ?_
      rwa [← ej, ← en, ← em, List.range'_eq_map_range, List.map_map, List.map_map, show _ ∘ _ = fun k => tieWeight C v y.tie.val (n.val + k) from
        funext fun k => by rw [ey]; rfl]
    · next q =>
      have q : ¬ f.val < t.val := q
      exact (spec_ok _).2 (.inl ⟨_, rfl, g1, by rw [show t.val - f.val = 0 by omega]; simpa using g2⟩)
  · rintro it it' ⟨c, w⟩ e ⟨g1, g2⟩
    simp only [answer.pair_weights_loop.body, e, bind_tc_ok]
    rw [show max (0#usize).val pl.len.val = _ from (Nat.zero_max _).trans (len_nats sh.1), e1] at g2
    exact (spec_ok _).2 ⟨_, rfl, g1, w, rfl, g2⟩
theorem top_q {P : Plan} (L : Laws C P I) (hF : C.whole = .F) : C.top = SeedEngine.q := by rw [L.sizes.2.1, Dead.cls, hF]; rfl
theorem weigh_spec {P : Plan} {base} (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base) {α : Type} (l : List α) (f : α → R) (g : α → ℕ)
    {w : Slice T} {p : Slice U32} (hw : C.Are w.val (l.map f)) (hp : nats p.val = l.map g) (ht : ∀ e ∈ p.val, e.val < C.top) (x z : Usize)
    (hx : x.val ≤ z.val) (hz : z.val ≤ l.length) :
    answer.weigh I base w p x z ⦃ r => C.Is r ((range' l x.val z.val).map fun a => f a * small C (g a)).sum ⦄ := by
  obtain ⟨zero, hzero, zero'⟩ := L.whole.zero
  have lw : w.val.length = l.length := by simpa using Are.length hw
  have lp : p.val.length = l.length := by simpa using congrArg List.length hp
  unfold answer.weigh answer.weigh_loop
  simp only [hzero, bind_tc_ok]
  refine index_loop _ (fun k (r : T) => x.val ≤ k ∧ C.Is r ((range' l x.val k).map fun a => f a * small C (g a)).sum) _ _ _ _ hx
    ⟨le_rfl, by rw [range'_nil _ le_rfl]; exact zero'⟩ ?_ ?_
  · rintro i it it' r hi e ⟨g0, g1⟩
    simp only [answer.weigh_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_is hw i (by omega)) fun t et => ?_
    step as ⟨y, ey⟩
    have ey' : y.val = g (l[i.val]'(by omega)) := by rw [ey, ← nats_get, hp, getElem!_pos _ _ (by simp; omega), List.getElem_map]
    refine spec_bind ((L.smalls hP _ hb).pt y (.inr (ht _ (ey ▸ List.getElem_mem _)))) fun s es => spec_bind (L.small _ s _ hb es.1.1) fun m em => ?_
    refine spec_bind (L.whole.times' et em) fun n en => spec_bind (L.whole.plus' g1 en) fun r' er => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [range'_succ _ g0 (by omega), List.map_append, List.sum_append]
    show Is C.good C.el _ _
    simpa [ey', List.getD_eq_getElem?_getD, show i.val < l.length by omega] using er
  · rintro it it' r e ⟨-, g1⟩
    simp only [answer.weigh_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1⟩
theorem range'_inside {α : Type} (l : List α) {a x z e : ℕ} (h : a ≤ x) (hz : z ≤ e) : range' (range' l a e) (x - a) (z - a) = range' l x z := by
  unfold range'
  rw [List.drop_take, List.take_take, List.drop_drop, show a + (x - a) = x by omega]
  congr 1; omega
theorem weighed_pads_spec [X : Ext] {aes} (A : Aes X aes) (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (hF : C.whole = .F) (l : Usize)
    (ne : l.val ≠ o.me) (hl : l.val < 32) (k : Slice Usize) {n : ℕ} (hn : k.val.length = n + 1) (hn' : n < 2 ^ 32) (hk : (nats k.val).Pairwise (· ≤ ·))
    (h0 : (nats k.val)[0]! < (nats k.val)[n]!) (hz : (nats k.val)[n]! ≤ (shared v.P (2 ^ o.me + 2 ^ l.val)).length) :
    answer.Own.weighed_pads I a u cache l k ⦃ r c => IsCache c v.toSeen ∧
      ∃ w, r = some w ∧ C.Are w.val ((between (nats k.val)).map (weighedPads C v o l.val)) ⦄ := by
  have M := umax h.words
  obtain ⟨m1, -, m3⟩ := h.number
  have mono : ∀ i j, i ≤ j → j ≤ n → (nats k.val)[i]! ≤ (nats k.val)[j]! := fun i j c d => by
    rcases Nat.eq_or_lt_of_le c with rfl | c
    · rfl
    · rw [getElem!_pos (nats k.val) i (by simp; omega), getElem!_pos (nats k.val) j (by simp; omega)]
      exact List.pairwise_iff_getElem.1 hk _ _ _ _ c
  have rd : ∀ i : Usize, i.val ≤ n → Slice.index_usize k i ⦃ r => r.val = (nats k.val)[i.val]! ⦄ := fun i hi =>
    spec_mono (Slice.index_usize_spec k i (show i.val < k.val.length by omega)) fun r e => by rw [e, nats_get]
  unfold answer.Own.weighed_pads answer.Own.weighed_pads_loop
  refine spec_bind (rd _ (by simp)) fun x ex => ?_
  step as ⟨j, ej⟩
  have ej : j.val = n := by simp at ej; omega
  refine spec_bind (rd j ej.le) fun z ez => ?_
  replace ex : x.val = (nats k.val)[0]! := ex
  rw [ej] at ez
  simp only [h.laws.rings.1, bind_tc_ok]
  refine spec_bind h.toOn.base fun base hb => spec_bind (shared_pads_spec h l x z ne hl (by omega) (by omega)) ?_
  rintro _ ⟨p, rfl, p1, p2⟩
  simp only [branch_some, bind_tc_ok]
  refine pair_of _ _ (by omega) hl (by omega) fun B eB => ?_
  rw [m1] at eB
  refine spec_bind (pair_weights_spec A h.toOn hc hF B x z (by omega) (by rw [eB]; omega)) ?_
  rintro ⟨_, c⟩ ⟨k1, w, rfl, k2⟩
  rw [eB] at k2
  simp only [uncurry_apply_pair, branch_some, bind_tc_ok]
  step as ⟨j', ej'⟩
  have ej' : j'.val = n := by simp at ej'; omega
  refine spec_bind (Proof.list_loop _ C.el (fun i => weighedPads C v o l.val ((nats k.val)[i]!, (nats k.val)[i + 1]!)) C.good _ _ rfl ?_ ?_) ?_
  · intro i it it' y hi e ly
    simp only [answer.Own.weighed_pads_loop.body, e, bind_tc_ok]
    have q1 := mono 0 i.val (by omega) (by omega)
    have q2 := mono i.val (i.val + 1) (by omega) (by omega)
    have q3 := mono (i.val + 1) n (by omega) le_rfl
    refine spec_bind (rd i (by omega)) fun s es => ?_
    step as ⟨s', es'⟩
    step as ⟨i', ei⟩
    refine spec_bind (rd i' (by omega)) fun t et => ?_
    rw [ei] at et
    step as ⟨t', et'⟩
    refine spec_bind (weigh_spec h.laws h.framed.terms hb _ _ _ (w := w.deref) (p := p.deref) (by rw [deref_val]; exact k2) (by rw [deref_val]; exact p1)
      (by rw [deref_val, top_q h.laws hF]; exact p2) s' t' (by omega) (by rw [range'_length _ (by omega)]; omega)) fun r er => ?_
    step as ⟨y', ey⟩
    refine ⟨_, _, rfl, ey, ?_, er.1⟩
    rw [er.2, es', et', range'_inside _ (by omega) (by omega), weighedPads, es, et]
    simp only [pad_eq h.laws]
  · intro it it' y e
    simp only [answer.Own.weighed_pads_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rintro r ⟨e1, e2⟩
  refine (spec_ok _).2 ⟨k1, r, rfl, e2, e1.trans ?_⟩
  refine List.ext_getElem (by simp [between, ej', hn]) fun i h1 h2 => ?_
  have : i < n := by simpa [ej'] using h1
  simp only [List.getElem_map, List.getElem_range, between, List.getElem_zip, List.getElem_tail]
  rw [getElem!_pos (nats k.val) i, getElem!_pos (nats k.val) (i + 1)]
theorem low_bit (W : Words64) (pair me : Usize) {l : ℕ} (h1 : me.val < 32) (h2 : l < 32) (ne : l ≠ me.val) (hp : pair.val = 2 ^ me.val + 2 ^ l)
    {β : Type} {f : Usize → Result β} {post} (h : ∀ x : Usize, x.val = l → f x ⦃ post ⦄) : (do
      let i ← 1#usize <<< me; let i1 ← lift (~~~ i); let i2 ← lift (pair &&& i1); let i3 ← core.num.Usize.trailing_zeros i2
      let x ← lift (UScalar.cast .Usize i3); f x) ⦃ post ⦄ := by
  have nb : UScalarTy.Usize.numBits = 64 := W
  step as ⟨i, ei⟩
  have ei : i.val = 2 ^ me.val := by
    rw [ei, Nat.one_shiftLeft, Usize.size, Usize.numBits, nb]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  simp only [lift, bind_tc_ok, core.num.Usize.trailing_zeros]
  refine h _ ?_
  have bit : ∀ j < 64, (pair &&& ~~~i).val.testBit j = decide (j = l) := fun j hj => by
    have : (~~~i).val = 2 ^ 64 - (i.val + 1) := by
      have : (~~~i).val = 2 ^ UScalarTy.Usize.numBits - 1 - i.val := BitVec.toNat_not
      rw [this, nb]; omega
    rw [UScalar.val_and, Nat.testBit_and, this, Nat.testBit_two_pow_sub_succ (by rw [ei]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)), hp, ei,
      Nat.testBit_two_pow]
    by_cases c : j = l
    · subst c; simp [pair_bit ne, hj, Ne.symm ne]
    · by_cases d : me.val = j
      · simp [d, c]
      · have : (2 ^ me.val + 2 ^ l).testBit j = false := by
          rcases Nat.lt_or_gt_of_ne ne with q | q
          · rw [← Nat.mul_one (2 ^ me.val), Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) q)]
            simp [d, Ne.symm c]
          · rw [Nat.add_comm, ← Nat.mul_one (2 ^ l), Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) q)]
            simp [d, Ne.symm c]
        simp [this, c]
  have : (List.range System.Platform.numBits).findIdx (pair &&& ~~~i).val.testBit = l := by
    rw [W, List.findIdx_eq (by simp; omega)]
    exact ⟨by rw [List.getElem_range, bit l (by omega)]; simp, fun j hj => by rw [List.getElem_range, bit j (by omega)]; simp; omega⟩
  rw [this, U32.cast_Usize_val_eq, u32_mk_val _ (by omega)]
theorem pair_spec [X : Ext] {aes} (A : Aes X aes) (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (hF : C.whole = .F) (pair x z : Usize) {l}
    (hl : l ≠ o.me) (h32 : l < 32) (hp : pair.val = 2 ^ o.me + 2 ^ l) :
    answer.Own.pair I a u cache pair x z ⦃ r c => r.map (bytes ·.val) = onPair C v o l x.val z.val ∧ IsCache c v.toSeen ⦄ := by
  have W := h.words
  have M := umax W
  have cap := cap_eq
  obtain ⟨m1, -, m3⟩ := h.number
  unfold answer.Own.pair onPair
  refine low_bit W pair a.me (by omega) h32 (m1 ▸ hl) (m1 ▸ hp) fun j ej => ?_
  subst ej
  have eB : (UScalar.cast .U32 pair).val = 2 ^ o.me + 2 ^ j.val := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show o.me ≤ 31 by omega)
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show j.val ≤ 31 by omega)
    have : o.me < 31 ∨ j.val < 31 := by omega
    have : 2 ^ o.me ≤ 2 ^ 30 ∨ 2 ^ j.val ≤ 2 ^ 30 := this.imp (fun c => Nat.pow_le_pow_right (by norm_num) (by omega))
      fun c => Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega
  simp only [lift, bind_tc_ok, h.sees.1]
  refine spec_bind (shared_spec W h.facts _) ?_
  rintro ⟨pl, bf⟩ ⟨sh, last, top⟩
  rw [eB] at sh last top
  have lb : bf.val.length = pl.val.length + 1 := by simpa using congrArg List.length sh.2
  simp only [uncurry_apply_pair]
  split
  · next c => exact (spec_ok _).2 ⟨by rw [if_neg fun k => absurd k.1 (not_lt.2 c)]; rfl, hc⟩
  rename_i c
  have c : x.val < z.val := not_le.1 c
  step as ⟨i, ei⟩
  step as ⟨t, et⟩
  have et : t.val = (shared v.P (2 ^ o.me + 2 ^ j.val)).length := by
    rw [← last, et, ← nats_get, show i.val = pl.val.length by simp at ei; omega]
  split
  · next d => exact (spec_ok _).2 ⟨by rw [if_neg fun k => absurd k.2 (not_le.2 (et ▸ d))]; rfl, hc⟩
  rename_i d
  have d : z.val ≤ (shared v.P (2 ^ o.me + 2 ^ j.val)).length := et ▸ not_lt.1 d
  rw [if_pos ⟨c, d⟩, h.laws.rings.1, bind_tc_ok]
  refine spec_bind (h.laws.base h.framed.terms _ rfl) fun base hb => ?_
  step as ⟨n, en⟩
  unfold asks.PARTS
  split
  · next q =>
    obtain ⟨f1, f2, f3, f4, -⟩ := cuts_facts c
    refine spec_bind (cuts_spec W x z c (by omega)) fun k ek => ?_
    have ek : nats k.deref.val = cuts x.val z.val := by rw [deref_val]; exact ek
    refine spec_bind (weighed_pads_spec A h hc hF j hl h32 k.deref (n := min 81 (z.val - x.val)) (by rw [← nats_length, ek, f2]) (by omega)
      (ek ▸ f1.imp le_of_lt) (by rw [ek, f3, f4]; exact c) (by rw [ek, f4]; exact d)) ?_
    rintro ⟨_, c'⟩ ⟨k1, w, rfl, k2⟩
    simp only [uncurry_apply_pair, branch_some, bind_tc_ok]
    refine spec_bind (put_all_spec h.laws (x := w.deref) (by rw [deref_val]; exact k2) (by rw [ek]; simp [between, f2]) _ (by simp))
      fun r er => (spec_ok _).2 ⟨?_, k1⟩
    rw [if_pos (en ▸ q), Option.map_some, er.1, ek]; rfl
  · next q =>
    have q : ¬ 81 < z.val - x.val := en ▸ q
    refine spec_bind (shared_pads_spec h j x z hl h32 c.le d) ?_
    rintro _ ⟨p, rfl, p1, p2⟩
    have lp : p.val.length ≤ 81 := by rw [← nats_length, p1, List.length_map, range'_length _ d]; omega
    have sz := size_le h.laws False
    have S := h.laws.smalls h.framed.terms _ hb
    simp only [branch_some, bind_tc_ok]
    unfold answer.Own.pair_loop
    refine spec_bind (Batch.Proof.list_loop p.val _ (fun y (r : alloc.vec.Vec U8) => bytes r.val = (nats y).flatMap (C.put False <| small C ·) ∧
      r.val.length ≤ y.length * 1312) (fun r => bytes r.val = (nats p.val).flatMap (C.put False <| small C ·)) _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_)
      fun r er => (spec_ok _).2 ⟨?_, hc⟩
    · rintro i it it' r hi e ⟨g1, g2⟩ -
      simp only [answer.Own.pair_loop.body, e, bind_tc_ok]
      step as ⟨y, ey⟩
      rw [List.length_take] at g2
      refine spec_bind (S.pt y (.inr (top_q h.laws hF ▸ p2 _ (ey ▸ List.getElem_mem _)))) fun s es =>
        spec_bind (S.put s _ r es.1.1 (by omega)) fun r' ⟨e1, e2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [e1, g1, ey, nats_append, List.flatMap_append]; simp [nats]
      · rw [← bytes_length, e1, List.length_append, e2, bytes_length]; simp; omega
    · rintro it it' r e ⟨g, -⟩
      simp only [answer.Own.pair_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
    · rw [if_neg q, Option.map_some, er, p1, List.flatMap_map]
      simp only [pad_eq h.laws]

end Refine.SeedEngineFirm.Dispute
