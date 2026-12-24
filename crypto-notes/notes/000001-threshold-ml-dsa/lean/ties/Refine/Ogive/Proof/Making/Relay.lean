import Refine.Ogive.Proof.Making.Order
import Refine.Ogive.Proof.Making.Lens
import Refine.Ogive.Proof.Desk.Tools
/-! # The relay of a pool -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
open Desk (vec_index slice_index vec_to vec_from vec_part owned_get owned_length nats_get)
variable [X : ogive.Ext] {φ : Fns} {u : relay.PoolRelay} {y : PoolRelay}

abbrev Lens := alloc.vec.Vec (Array Usize 3#usize)
def AreLens (v : Lens) (l : List (ℕ × ℕ × ℕ)) : Prop := v.val.map (nats ·.val) = l.map fun z => [z.1, z.2.1, z.2.2]
omit X in
theorem push_lens {v : Lens} {l} (h : AreLens v l) (hl : l.length < 2 ^ 16) (a b c : Usize) {k} :
    alloc.vec.Vec.push v (Array.make 3#usize [a, b, c] k) ⦃ w => AreLens w (l ++ [(a.val, b.val, c.val)]) ⦄ := by
  have := usize_big
  have e : v.val.length = l.length := by simpa using congrArg List.length h
  refine spec_mono (alloc.vec.Vec.push_spec _ _ (by omega)) fun w hw => ?_
  rw [AreLens, hw, List.map_append, List.map_append, h]; simp [nats]
theorem three_spec {x g} (h : IsGroup x g) (hf : g.τ.form = .three) (kits : Usize) (hk : kits.val ≤ 4096) :
    relay.three x kits ⦃ r => AreLens r (PoolRelay.lengths g.τ.row kits.val) ⦄ := by
  have h3 := h.terms.fit.three.1 hf
  have hc := program_sound h.terms.row.1 h3
  have z := hc.sizes
  have := usize_big; have := mac_eq; have := pair_eq
  unfold relay.three PoolRelay.lengths
  refine spec_bind (program_new_spec h.terms.row h3) fun p hp => ?_
  have el := hp.2.1
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun r => AreLens r ([(0, 0, 128), (0, 0, 48)] ++ (List.range' 1 g.τ.row.program.layers).map
    fun n => (g.τ.row.program.width n * kits.val / 8, 0, 0))) ?_ fun out ho => ?_
  · unfold relay.three_loop
    refine index_loop _ (fun k (v : Lens) => 1 ≤ k ∧ AreLens v ([(0, 0, 128), (0, 0, 48)] ++ (List.range' 1 (k - 1)).map
      fun n => (g.τ.row.program.width n * kits.val / 8, 0, 0))) _ _ _ _ (by simp; omega)
      ⟨le_rfl, by simp [AreLens, alloc.slice.Slice.into_vec, nats]⟩ ?_ ?_
    · rintro k it it' v hi e ⟨k1, hv⟩
      unfold relay.three_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (program_width_spec (x := p) hp hc k) fun w hw => ?_
      have : w.val * kits.val ≤ 2048 * 4096 := Nat.mul_le_mul (hw ▸ (Program.width_le _ _).trans z.2.2.2.1) hk
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      refine spec_bind (push_lens hv (by simp; omega) _ _ _) fun v' hv' => (spec_ok _).2 ⟨v', rfl, by omega, ?_⟩
      rw [show k.val + 1 - 1 = k.val - 1 + 1 by omega, List.range'_concat, List.map_append, ← List.append_assoc,
        show 1 + 1 * (k.val - 1) = k.val by omega, List.map_singleton, ← hw, ← ha, ← hb]
      exact hv'
    · rintro it it' v e ⟨-, hv⟩
      unfold relay.three_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨v, rfl, by rwa [show n.val - 1 = g.τ.row.program.layers by omega] at hv⟩
  refine spec_bind (levels_len_spec hp hc kits hk) fun a ha => ?_
  have := levelsTo_le (ns := kits.val / 16 * g.τ.row.program.slots)
    ((Nat.mul_le_mul (show kits.val / 16 ≤ 256 by omega) z.2.2.2.2.1).trans (by norm_num)) 5
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  refine spec_bind (push_lens ho (by simp; omega) _ _ _) fun o1 h1 => ?_
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_bind (push_lens h1 (by simp; omega) _ _ _) fun o2 h2 => spec_mono (push_lens h2 (by simp; omega) _ _ _) fun o3 h3 => ?_
  rw [e2, e4, e5, e6, e3, ha, mac_eq, pair_eq, seed_eq] at h3
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h3 ⊢
  exact h3
theorem begin_spec {x g} (h : IsGroup x g) (S J kits : U16) :
    relay.PoolRelay.begin x S J kits ⦃ r => Gave (Sends IsRelay) r (PoolRelay.begin g S.val J.val kits.val) ⦄ := by
  have ho : IsOrder ⟨x.terms.form, x.gid, S, J, kits⟩ ⟨g.τ.form, g.gid, S.val, J.val, kits.val⟩ := ⟨h.terms.form, h.names.2.1, rfl, rfl, rfl⟩
  unfold relay.PoolRelay.begin PoolRelay.begin
  refine spec_bind (order_fits_spec ho h.terms) fun b hb => ?_
  subst hb
  by_cases fits : Order.Fits ⟨g.τ.form, g.gid, S.val, J.val, kits.val⟩ g.τ
  swap
  · simp only [fits, decide_false, Bool.false_eq_true, if_false, false_and, need_neg id]
    exact (spec_ok _).2 rfl
  have rest (lens : Lens) (k : g.τ.form ≠ .three → kits.val = 0)
      (hl : AreLens lens (if g.τ.form = .three then PoolRelay.lengths g.τ.row kits.val else [(0, 0, 48)])) :
      (do let request ← making.Order.bytes ⟨x.terms.form, x.gid, S, J, kits⟩
          let places ← link.places x.terms S
          ok (core.result.Result.Ok ((⟨⟨x.terms.form, x.gid, S, J, kits⟩, places, lens, 0#usize, alloc.vec.Vec.new U8,
            Array.repeat 64#usize 0#u8⟩ : relay.PoolRelay), request))) ⦃ r => Gave (Sends IsRelay) r (PoolRelay.begin g S.val J.val kits.val) ⦄ := by
    refine spec_bind (order_bytes_spec ho) fun q hq => spec_bind (places_spec h.terms S) fun p hp => (spec_ok _).2 ?_
    simp only [PoolRelay.begin, need_pos (And.intro fits k), step_ok, step_pure, gave_ok]
    refine ⟨⟨h.terms.fit, ⟨ho, rfl, fits, ?_⟩, ⟨hp, rfl⟩, ⟨hl, rfl⟩, ⟨rfl, Nat.zero_le _⟩, ⟨rfl, fun _ k => by cases k⟩, ?_⟩, hq⟩
    · by_cases c : g.τ.form = .three
      · exact (fits.2.2.2 c).2.2.2
      · exact (k c).trans_le (Nat.zero_le _)
    · show bytes (Array.repeat 64#usize 0#u8).val = _
      rw [Array.repeat_val]; exact bytes_zeros _
  unfold PoolRelay.begin at rest
  simp only [fits, decide_true, if_true, form_ne, form_eq, form_three, h.terms.form, bind_tc_ok, lift, true_and] at rest ⊢
  by_cases c : g.τ.form = .three
  · simp only [c, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, decide_true, if_true] at rest ⊢
    refine spec_bind (three_spec h c _ (by simpa using (fits.2.2.2 c).2.2.2)) fun lens hl => rest lens (by simp) (by simpa using hl)
  · simp only [c, ne_eq, not_false_eq_true, decide_true, if_true, decide_false, Bool.false_eq_true, if_false, forall_const] at rest ⊢
    split
    · rw [need_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
    · simp only [bind_tc_ok]
      refine rest _ (by scalar_tac) ?_
      simp [AreLens, alloc.slice.Slice.into_vec, nats]
theorem lens_length (h : IsRelay u y) : u.lens.val.length = y.lens.length := by simpa using congrArg List.length h.lens.1
theorem finished_spec (h : IsRelay u y) : relay.PoolRelay.finished u ⦃ b => (b = true ↔ y.Finished) ⦄ := by
  have := lens_length h; have := h.round.1
  unfold relay.PoolRelay.finished PoolRelay.Finished
  exact (spec_ok _).2 (by simp only [decide_eq_true_eq]; scalar_tac)
theorem lens_facts (h : IsRelay u y) (hr : y.round < y.lens.length) : let l := y.lens[y.round]!
    l.1 + l.2.1 + l.2.2 ≤ 2 ^ 25 ∧ y.lens.length ≤ 4096 ∧
      (y.τ.form = .three → (y.round = 0 → l.2.2 = 128) ∧ (y.round ≠ 0 → l.2.2 = 0 ∨ l.2.2 = 48)) := by
  have kits := h.order.2.2.2
  obtain ⟨-, e⟩ := h.lens
  by_cases c : y.τ.form = .three
  · have z := (program_sound h.fit.1 (h.fit.three.1 c)).sizes
    have top := levelsTo_le (ns := y.order.kits / 16 * y.τ.row.program.slots)
      ((Nat.mul_le_mul (show y.order.kits / 16 ≤ 256 by omega) z.2.2.2.2.1).trans (by norm_num)) 5
    rw [if_pos c, PoolRelay.lengths] at e
    have all : ∀ l ∈ y.lens.tail, l.1 + l.2.1 + l.2.2 ≤ 2 ^ 25 ∧ (l.2.2 = 0 ∨ l.2.2 = 48) := by
      intro l hl
      simp only [e, List.cons_append, List.tail_cons, List.nil_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
        or_false] at hl
      rcases hl with rfl | ⟨n, -, rfl⟩ | rfl | rfl | rfl <;> dsimp only
      · omega
      · have : y.τ.row.program.width n * y.order.kits ≤ 2048 * 4096 := Nat.mul_le_mul ((Program.width_le _ _).trans z.2.2.2.1) kits
        omega
      all_goals omega
    have len : y.lens.length ≤ 4096 := by rw [e]; simp; omega
    rcases hk : y.round with _ | k
    · rw [e]; simp; omega
    · have := all (y.lens[k + 1]!) (by
        rw [getElem!_pos _ _ (by omega), ← List.getElem_tail (h := by simp; omega)]; exact List.getElem_mem _)
      exact ⟨this.1, len, fun _ => ⟨by omega, fun _ => this.2⟩⟩
  · rw [if_neg c] at e
    have : y.round = 0 := by rw [e] at hr; simpa using hr
    simp [e, this, c]
theorem width_of (h : IsRelay u y) : y.places.length = y.τ.width ∧ u.places.val.length = y.τ.width ∧ y.τ.width ≤ 4 ∧ 3 ≤ y.τ.width := by
  have a : y.places.length = y.τ.width := by rw [h.places.2]; exact h.order.2.2.1.1.length
  refine ⟨a, by rw [← nats_length, h.places.1, a], ?_⟩
  rcases y.τ.width_cases with k | k <;> omega
theorem common_spec (h : IsRelay u y) (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = y.places.length) (own wide : Usize)
    (hs : own.val + wide.val ≤ 2 ^ 25) : relay.PoolRelay.common v own wide ⦃ r => Gave (fun a _ => Same a ((owned v.val).flatMap (·.drop own.val)) ∧
      a.val.length = v.val.length * wide.val ∧ ∀ k < v.val.length, (v.val[k]!).val.length = own.val + wide.val) r
      (need (∀ a < y.places.length, ((owned v.val)[a]!).length = own.val + wide.val) .malformed) ⦄ := by
  obtain ⟨w1, w2, w3, -⟩ := width_of h
  have := usize_big
  unfold relay.PoolRelay.common relay.PoolRelay.common_loop
  refine span_loop stepsSize _ (fun k (a : alloc.vec.Vec U8) => Same a (((owned v.val).take k).flatMap (·.drop own.val)) ∧
    a.val.length = k * wide.val ∧ ∀ j < k, (v.val[j]!).val.length = own.val + wide.val) _ _ _ _ ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro k it it' a - hi e ⟨g1, g2, g3⟩
    have hi : k.val < v.val.length := by simpa using hi
    unfold relay.PoolRelay.common_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slice_index _ _ hi) fun b hb => ?_
    step as ⟨n, hn⟩
    split
    · rename_i ne
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [need_neg fun c => by have := c k.val (by omega); rw [owned_get _ hi, bytes_length, ← hb] at this; scalar_tac]
      rfl
    · rename_i eq
      have lb : b.val.length = own.val + wide.val := by scalar_tac
      refine spec_bind (slice_index _ _ hi) fun b' hb' => ?_
      rw [← hb] at hb'; subst hb'
      have : k.val * wide.val ≤ 4 * 2 ^ 25 := Nat.mul_le_mul (by omega) (by omega)
      refine spec_bind (vec_from _ own (by omega)) fun s hs' => spec_bind (extend_spec a s (by simp [hs']; omega)) fun a' ha' =>
        (spec_ok _).2 (.inl ⟨a', rfl, ?_, by simp [ha', hs', g2, lb]; ring, fun j hj => ?_⟩)
      · rw [Same, ha', bytes_append, g1, hs', List.take_succ_eq_append_getElem (by rw [owned_length]; exact hi), List.flatMap_append,
          List.flatMap_singleton, ← getElem!_pos (owned v.val) k.val (by rw [owned_length]; exact hi), owned_get _ hi, ← hb, bytes_drop]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with q | rfl
        exacts [g3 j q, hb ▸ lb]
  · rintro it it' a e ⟨g1, g2, g3⟩
    unfold relay.PoolRelay.common_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_max, Slice.len_val, Slice.length] at g1 g2 g3
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [need_pos fun j hj => by rw [owned_get _ (by omega), bytes_length, g3 j (by omega)]]
    exact ⟨by rwa [List.take_of_length_le (by rw [owned_length])] at g1, g2, g3⟩
/-- What note leaves as it was, and what it writes. -/
def Noted (u u' : relay.PoolRelay) (y y' : PoolRelay) : Prop :=
  u' = { u with digests := u'.digests, pid := u'.pid } ∧ y' = { y with digests := y'.digests, pid := y'.pid } ∧
    Same u'.digests y'.digests ∧ bytes u'.pid.val = y'.pid ∧ (y.τ.form = .three → y'.digests.length = 384)
theorem note_spec (hX : Computes φ) (h : IsRelay u y) (all : Slice U8) (h0 : y.τ.form = .three → y.round = 0 → all.val.length = 384)
    (h1 : y.τ.form = .three → y.round ≠ 0 → all.val.length = 0 ∨ all.val.length = 144) :
    relay.PoolRelay.note u all ⦃ r u' => Gave (fun _ y' => Noted u u' y y') r (y.note φ (bytes all.val)) ∧ ∀ e, r = .Err e → u' = u ⦄ := by
  obtain ⟨ho, ef, -⟩ := h.order
  have er := h.round.1
  unfold relay.PoolRelay.note PoolRelay.note
  simp only [form_ne, form_three, ho.form, bind_tc_ok, lift, ef]
  by_cases c : y.τ.form = .three
  swap
  · simp only [c, ne_eq, not_false_eq_true, decide_true, if_true]
    refine spec_bind (order_pid_spec hX ho _ _) fun a ha => (spec_ok _).2 ⟨⟨rfl, rfl, h.digests.1, ?_, fun k => absurd k c⟩, fun _ k => by cases k⟩
    rwa [show (Std.Array.empty U8).to_slice.val = [] from List.eq_nil_of_length_eq_zero (by simp)] at ha
  simp only [c, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
  by_cases r0 : y.round = 0
  · rw [if_pos (by scalar_tac), if_pos r0]
    refine spec_bind (to_vec_spec all) fun v hv => ?_
    rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 ⟨⟨rfl, rfl, congrArg bytes hv, h.pid, fun _ => by simpa using h0 c r0⟩, fun _ k => by cases k⟩
  rw [if_neg (by scalar_tac), if_neg r0]
  have ld := h.digests.2 c (by omega)
  have fin : (if u.round = 1#usize then (do
        let a ← making.Order.pid u.order u.digests.deref all
        ok (core.result.Result.Ok (), { u with pid := a }))
      else ok (core.result.Result.Ok (), u) : Result (Res Unit × relay.PoolRelay)) ⦃ r u' => Gave (fun _ y' => Noted u u' y y') r
        (.ok (if y.round = 1 then { y with pid := y.order.pid φ y.digests (bytes all.val) } else y)) ∧ ∀ e, r = .Err e → u' = u ⦄ := by
    by_cases r1 : y.round = 1
    · rw [if_pos (by scalar_tac), if_pos r1]
      refine spec_bind (order_pid_spec hX ho _ _) fun a ha => (spec_ok _).2 ⟨⟨rfl, rfl, h.digests.1, ?_, fun _ => ld⟩, fun _ k => by cases k⟩
      rwa [deref_val, show bytes u.digests.val = _ from h.digests.1] at ha
    · rw [if_neg (by scalar_tac), if_neg r1]
      exact (spec_ok _).2 ⟨⟨rfl, rfl, h.digests.1, h.pid, fun _ => ld⟩, fun _ k => by cases k⟩
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  by_cases e : all.val = []
  · rw [if_pos (by simp [e]), need_pos (.inl (by simp [e]))]
    exact fin
  rw [if_neg (by simp [e])]
  obtain ⟨w1, w2, -⟩ := width_of h
  have w3 : y.τ.width = 3 := by simp [Terms.width, c]
  have et : (core.convert.num.FromU8Bool.from (decide (u.round > 1#usize))).val = if 1 < y.round then 1 else 0 := by
    by_cases k : 1 < y.round
    · rw [if_pos k, decide_eq_true (by scalar_tac)]; rfl
    · rw [if_neg k, decide_eq_false (by scalar_tac)]; rfl
  refine spec_bind (order_opens_spec hX ho _ _ _ all (by simp; omega) (by rw [et]; split <;> omega)
    (by rw [Slice.length, deref_val, ← bytes_length, show bytes u.digests.val = _ from h.digests.1, ld])
    ((h1 c r0).resolve_left (by simpa using e))) fun f hf => ?_
  rw [deref_val, deref_val, et, h.places.1, show bytes u.digests.val = _ from h.digests.1] at hf
  split
  · rename_i g; rw [need_pos (.inr (hf.1 g))]; exact fin
  · rename_i g
    rw [need_neg fun k => k.elim (by simpa [bytes] using e) fun k => g (hf.2 k)]
    exact (spec_ok _).2 ⟨rfl, fun _ _ => rfl⟩
theorem route_spec (v : Slice (alloc.vec.Vec U8)) (n next before : Usize) (all : alloc.vec.Vec U8) {m : ℕ} (hn : n.val = v.val.length)
    (h4 : n.val ≤ 4) (hl : ∀ k < v.val.length, (v.val[k]!).val.length = m) (hm : next.val + before.val ≤ m) (hb : m ≤ 2 ^ 25)
    (ha : all.val.length ≤ 2 ^ 27) : relay.PoolRelay.impl.round_loop ⟨0#usize, n⟩ v n next before all (alloc.vec.Vec.new _) ⦃ r =>
      Sames r (upTo n.val fun a => ((owned v.val)[(a + n.val - 1) % n.val]!).take next.val ++
        part (owned v.val)[(a + 1) % n.val]! next.val before.val ++ bytes all.val) ⦄ := by
  have := usize_big
  unfold relay.PoolRelay.impl.round_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U8)) => Sames r (upTo k fun a =>
    ((owned v.val)[(a + n.val - 1) % n.val]!).take next.val ++ part (owned v.val)[(a + 1) % n.val]! next.val before.val ++ bytes all.val))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' r hi e hr
    have lr : r.val.length = k.val := by rw [← owned_length, hr, upTo_length]
    unfold relay.PoolRelay.impl.round_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have l2 : i2.val < v.val.length := by rw [e2, ← hn]; exact Nat.mod_lt _ (by omega)
    refine spec_bind (slice_index _ _ l2) fun a ea => spec_bind (vec_to a next (by rw [ea, hl _ l2]; omega)) fun s hs => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have l4 : i4.val < v.val.length := by rw [e4, ← hn]; exact Nat.mod_lt _ (by omega)
    refine spec_bind (slice_index _ _ l4) fun b eb => ?_
    step as ⟨i5, e5⟩
    refine spec_bind (vec_part b next i5 before.val e5 (by rw [eb, hl _ l4]; omega)) fun t ht => ?_
    have ls : s.val.length ≤ next.val := by simp [hs]
    have lt : t.val.length ≤ before.val := by simp [ht, part]
    refine spec_bind (join_spec _ _ (by simp only [Slice.length]; omega)) fun p hp =>
      spec_bind (join_spec _ _ (by simp [hp]; omega)) fun q hq => spec_bind (alloc.vec.Vec.push_spec r q (by omega)) fun r' hr' =>
        (spec_ok _).2 ⟨r', rfl, ?_⟩
    rw [Sames, hr', owned, List.map_append, upTo_succ, ← owned, hr, List.map_singleton, hq, deref_val, deref_val, hp, bytes_append,
      bytes_append, hs, ht, bytes_take, bytes_part, ea, eb, ← owned_get _ l2, ← owned_get _ l4, e2, e1, e0, e4, e3]
  · intro it it' r e hr
    unfold relay.PoolRelay.impl.round_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨r, rfl, hr⟩
theorem relay_round_spec (hX : Computes φ) (h : IsRelay u y) (v : Slice (alloc.vec.Vec U8)) : relay.PoolRelay.impl.round u v ⦃ r u' =>
    Gave (fun w z => Sames w z.2 ∧ IsRelay u' z.1) r (y.step φ (owned v.val)) ∧ (∀ e, r = .Err e → IsRelay u' y) ⦄ := by
  obtain ⟨w1, w2, w3, -⟩ := width_of h
  have := usize_big
  have ll := lens_length h
  have er := h.round
  unfold relay.PoolRelay.impl.round PoolRelay.step
  refine spec_bind (finished_spec h) fun b hb => ?_
  rcases el : y.lens[y.round]! with ⟨next', before', wide'⟩
  dsimp only
  cases b
  swap
  · rw [if_pos rfl, need_neg fun k => k.1 (hb.1 rfl)]
    exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  have nf : ¬ y.Finished := fun k => Bool.false_ne_true (hb.2 k)
  rw [if_neg Bool.false_ne_true]
  split
  · rw [need_neg fun k => by have := k.2; rw [owned_length] at this; scalar_tac]
    exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  have lv : v.val.length = y.places.length := by scalar_tac
  rw [need_pos ⟨nf, by rw [owned_length, lv]⟩, step_ok]
  have lt : y.round < y.lens.length := lt_of_le_of_ne er.2 nf
  have facts := lens_facts h lt
  rw [el] at facts
  dsimp only at facts
  refine spec_bind (vec_index _ _ (by omega)) fun a ha => ?_
  have ea : nats a.val = [next', before', wide'] := by
    have := congrArg (·[y.round]!) h.lens.1
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt,
      List.getElem?_eq_getElem (show y.round < u.lens.val.length by omega), Option.map_some, Option.getD_some] at this
    rw [ha, er.1, getElem!_pos _ _ (by omega), this, ← getElem!_pos y.lens y.round lt, el]
  refine spec_bind (Rime.Tie.array_index a _ (by simp)) fun next e0 => spec_bind (Rime.Tie.array_index a _ (by simp)) fun before e1 =>
    spec_bind (Rime.Tie.array_index a _ (by simp)) fun wide e2 => ?_
  obtain rfl : next' = next.val := by rw [e0, ← nats_get _ (by simp), ea]; rfl
  obtain rfl : before' = before.val := by rw [e1, ← nats_get _ (by simp), ea]; rfl
  obtain rfl : wide' = wide.val := by rw [e2, ← nats_get _ (by simp), ea]; rfl
  step as ⟨own, eo⟩
  rw [← eo]
  refine spec_bind (common_spec h v lv own wide (by omega)) fun r hr => ?_
  obtain ⟨all, _, rfl, e, g1, g2, g3⟩ | ⟨e, rfl, k⟩ := hr.cases
  swap
  · simp only [k, branch_err, residual_err, bind_tc_ok, step_err]
    exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  simp only [e, branch_ok, bind_tc_ok, step_ok]
  have w3' (c : y.τ.form = .three) : v.val.length = 3 := by rw [lv, w1]; simp [Terms.width, c]
  refine spec_bind (note_spec hX h all.deref (fun c r0 => by rw [deref_val, g2, w3' c, (facts.2.2 c).1 r0])
    fun c r0 => by rw [deref_val, g2, w3' c]; have := (facts.2.2 c).2 r0; omega) ?_
  rintro ⟨r1, u1⟩ ⟨k1, k2⟩
  rw [deref_val, show bytes all.val = _ from g1] at k1
  simp only [Std.uncurry_apply_pair]
  obtain ⟨_, y1, rfl, e', n1, n2, n3, n4, n5⟩ | ⟨e', rfl, k⟩ := k1.cases
  swap
  · simp only [k, branch_err, residual_err, bind_tc_ok, step_err]
    exact (spec_ok _).2 ⟨rfl, fun _ _ => k2 _ rfl ▸ h⟩
  simp only [e', branch_ok, bind_tc_ok, step_ok]
  have : v.val.length * wide.val ≤ 4 * 2 ^ 25 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (route_spec v _ next before all (by simp; omega) (by simp; omega) g3 (by omega) (by omega) (by omega)) fun out ho => ?_
  have r1 : u1.round = u.round := by rw [n1]
  step as ⟨i, ei⟩
  refine ⟨⟨?_, ?_⟩, fun _ k => by cases k⟩
  · rwa [show u.places.len.val = y.places.length by simp; omega, show bytes all.val = _ from g1] at ho
  · rw [n1, n2]
    exact ⟨h.fit, h.order, h.places, h.lens, ⟨by show i.val = _; rw [ei, r1, er.1], lt⟩, ⟨n3, fun c _ => n5 c⟩, n4⟩
theorem relay_seen_spec (h : IsRelay u y) : relay.PoolRelay.seen u ⦃ r => Gave (IsSeen y.τ) r y.seen ⦄ := by
  obtain ⟨ho, -, fits, kits⟩ := h.order
  unfold relay.PoolRelay.seen PoolRelay.seen
  refine spec_bind (finished_spec h) fun b hb => ?_
  cases b
  · rw [if_neg Bool.false_ne_true, need_neg fun k => Bool.false_ne_true (hb.2 k)]
    exact (spec_ok _).2 rfl
  · rw [if_pos rfl, need_pos (hb.1 rfl)]
    exact (spec_ok _).2 ⟨⟨ho.gid, h.pid⟩, ⟨ho.set, fits.1, h.places⟩, ho.J, ho.kits, fits.2.2.1, kits⟩
end Refine.Ogive.Pooling
