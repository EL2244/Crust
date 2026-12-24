import Refine.Ogive.Proof.Session.Blocks
import Refine.Ogive.Proof.Chain.Hashes
/-! # Chain values, flags and keys of two pairs -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Desk (vec_index slice_index vec_index_mut vec_part vec_to slice_part owned_get owned_length)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

/-- The pad of the body of place p, and its flag and key at place m of a stage. -/
def padOf (φ : Fns) (c : Coordinator) (s : Session) (p : ℕ) : Bytes := bodyPad φ c.g.τ.form s.digests[p / 2]! c.places[p]! (s.link p)
def flagOf (φ : Fns) (c : Coordinator) (s : Session) (r : List Bytes) (a m p : ℕ) : Bool :=
  bitAt (padOf φ c s p) 0 ^^ bitAt r[p]! (8 * a + m)
def keyOf (φ : Fns) (c : Coordinator) (s : Session) (r : List Bytes) (keys m p : ℕ) : Bytes :=
  xor ((padOf φ c s p).drop 1) (part r[p]! (keys + 32 * m) 32)
variable {replies : Slice (alloc.vec.Vec U8)} {L : ℕ}
omit X in
theorem Shaped.room (hr : Shaped replies 4 L) : L ≤ Usize.max := by rw [← hr.2 0 (by omega)]; exact (replies.val[0]!).property
omit X in
theorem width_four {τ : Terms} (h : τ.form ≠ .three) : τ.width = 4 := if_neg h
omit X in
theorem array_at {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) :
    a.index_usize i ⦃ v => v = a.val[i.val]! ⦄ := by
  step as ⟨v, hv⟩
  rw [hv, getElem!_pos]
/-- A session with one digest written. -/
theorem set_digest {τ} (hs : IsSession τ x s) (g : Usize) (hg : g.val < 3) (w : Array U8 64#usize) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U8 64#usize)) x.digests g ⦃ _ back =>
      IsSession τ { x with digests := back w } { s with digests := s.digests.set g.val (bytes w.val) } ⦄ := by
  have l : x.digests.val.length = 3 := by rw [← hs.digests.2, ← hs.digests.1, List.length_map]
  refine spec_mono (vec_index_mut _ g (by omega)) ?_
  rintro ⟨_, back⟩ ⟨-, hb⟩
  refine ⟨hs.names, hs.text, hs.plan, hs.awaits, hs.attempts, hs.done, hs.stage, hs.called, ⟨?_, by simpa using hs.digests.2⟩, hs.taken⟩
  show (back w).val.map _ = _
  rw [hb, List.map_set, hs.digests.1]
theorem flags_spec (hr : Shaped replies 4 L) (a n : Usize) (hL : a.val + (n.val + 7) / 8 ≤ L) :
    session.Coordinator.flags replies a n ⦃ r => Gave (fun _ _ => True) r
      (need (∀ p < 4, HoldsBits (part (owned replies.val)[p]! a.val ((n.val + 7) / 8)) n.val) .malformed) ⦄ := by
  have := hr.room
  unfold session.Coordinator.flags session.Coordinator.flags_loop
  refine span_scan stepsSize _ (fun k => ∀ p < k, HoldsBits (part (owned replies.val)[p]! a.val ((n.val + 7) / 8)) n.val) _ _ _
    (by simp) ?_ ?_
  · intro i it it' _ hi e g
    have hi : i.val < 4 := hi
    unfold session.Coordinator.flags_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (reply_spec hr i hi) fun v ⟨lv, ev⟩ => spec_bind (core.num.Usize.div_ceil_spec n 8#usize (by simp)) fun k hk => ?_
    have hk : k.val = (n.val + 7) / 8 := hk
    refine spec_bind (Usize.add_spec (by omega)) fun j hj => spec_bind (vec_part v a j k.val hj (by omega)) fun u hu =>
      spec_bind (holds_bits_spec u n) fun b hb => ?_
    rw [hu, bytes_part, ev, hk] at hb
    split
    · rename_i t
      refine (spec_ok _).2 (.inl ⟨rfl, fun p hp => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with k | rfl
      · exact g p k
      · exact of_decide_eq_true (hb ▸ t)
    · rename_i t
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [need_neg fun k => t (by rw [hb]; exact decide_eq_true (k _ hi))]
      rfl
  · intro it it' e g
    unfold session.Coordinator.flags_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [need_pos (p := ∀ p < 4, _) g]
    trivial
theorem begin_spec (hX : Computes φ) (h : IsDesk y c) (hs : IsSession c.g.τ x s) (h2 : c.g.τ.form ≠ .three) (hr : Shaped replies 4 L)
    (hL : 64 ≤ L) (d : Array U8 64#usize) (hd : bytes d.val = withCoin φ c.g s.d1 s.coin) :
    session.Session.begin x y replies d ⦃ x' => IsSession c.g.τ x' (s.began φ c (owned replies.val)) ⦄ := by
  have := usize_big
  have w := width_four h2
  obtain ⟨ch, ech⟩ : ∃ ch : ℕ → Bytes, ch = fun g => chainBegin φ c.g.τ.form (withCoin φ c.g s.d1 s.coin)
    (single c.places[2 * g]! ||| single c.places[2 * g + 1]!) (((owned replies.val)[2 * g]!).take 32 ++
      ((owned replies.val)[2 * g + 1]!).take 32 ++ Session.far (fun p => part (owned replies.val)[p]! 32 32) g) := ⟨_, rfl⟩
  unfold session.Session.begin session.Session.begin_loop
  refine index_loop _ (fun k z => IsSession c.g.τ z { s with digests := (List.range k).foldl (fun D g => D.set g (ch g)) s.digests })
    _ _ _ _ (by simp) hs ?_ ?_
  · intro g it it' z hg e I
    have hg : g.val < 2 := hg
    have two : 2#usize * g ⦃ i => i.val = 2 * g.val ⦄ := Chain.umul _ _ (by simp; omega)
    unfold session.Session.begin_loop.body group.Group.form
    simp only [e, bind_tc_ok, lift]
    refine spec_bind two fun i hi => spec_bind (reply_spec hr i (by omega)) fun v ⟨lv, ev⟩ =>
      spec_bind (vec_to v 32#usize (by simp; omega)) fun s0 e0 => spec_bind two fun i1 hi1 =>
      spec_bind (Chain.uadd i1 1#usize (by simp; omega)) fun i2 hi2 => spec_bind (reply_spec hr i2 (by simp at hi2; omega))
      fun v1 ⟨lv1, ev1⟩ => spec_bind (vec_to v1 32#usize (by simp; omega)) fun s1 e1 => ?_
    have l0 : s0.val.length = 32 := by rw [e0]; simp; omega
    have l1 : s1.val.length = 32 := by rw [e1]; simp; omega
    refine spec_bind (join_spec _ _ (by simp only [Slice.length]; omega)) fun mates em => spec_bind two fun i3 hi3 =>
      spec_bind (Usize.sub_spec (by simp; omega)) fun i4 ⟨hi4, _⟩ => spec_bind (reply_spec hr i4 (by simp at hi4; omega))
      fun v2 ⟨lv2, ev2⟩ => spec_bind (vec_part v2 32#usize 64#usize 32 rfl (by simp; omega)) fun s2 e2 => spec_bind two fun i5 hi5 =>
      spec_bind (Usize.sub_spec (by simp; omega)) fun i6 ⟨hi6, _⟩ => spec_bind (reply_spec hr i6 (by simp at hi6; omega))
      fun v3 ⟨lv3, ev3⟩ => spec_bind (vec_part v3 32#usize 64#usize 32 rfl (by simp; omega)) fun s3 e3 => ?_
    have l2 : s2.val.length = 32 := by rw [e2]; exact part_length _ (by simp; omega)
    have l3 : s3.val.length = 32 := by rw [e3]; exact part_length _ (by simp; omega)
    refine spec_bind (join_spec _ _ (by simp only [Slice.length]; omega)) fun starts es => spec_bind two fun i7 hi7 =>
      spec_bind (place_spec h i7 (by omega)) fun i8 hi8 => spec_bind (only_spec i8 hi8.2) fun i9 hi9 => spec_bind two fun i10 hi10 =>
      spec_bind (Chain.uadd i10 1#usize (by simp; omega)) fun i11 hi11 => spec_bind (place_spec h i11 (by simp at hi11; omega))
      fun i12 hi12 => spec_bind (only_spec i12 hi12.2) fun i13 hi13 =>
      spec_bind (join_spec _ _ (by simp only [Slice.length, deref_val, em, es, List.length_append]; omega)) fun v4 e4 =>
      spec_bind (Ogive.begin_spec hX _ d _ _) fun r er => spec_bind (set_digest I g (by omega) r) ?_
    rintro ⟨_, back⟩ hb
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have e2' : i2.val = 2 * g.val + 1 := by rw [hi2, hi1]; rfl
    have e4' : i4.val = 2 - 2 * g.val := by rw [hi4, hi3]; rfl
    have e6' : i6.val = 3 - 2 * g.val := by rw [hi6, hi5]; rfl
    have e11 : i11.val = 2 * g.val + 1 := by rw [hi11, hi10]; rfl
    have : bytes r.val = ch g.val := by
      rw [er, ech, h.g.terms.form, hd, or_val, hi9, hi13, hi8.1, hi12.1, hi7, e11, deref_val, e4, deref_val, deref_val, em, es, e0, e1, e2,
        e3]
      simp only [bytes_append, bytes_take, bytes_part, ev, ev1, ev2, ev3, hi, e2', e4', e6', Session.far]
      rfl
    rw [List.range_succ, List.foldl_concat, ← this]
    exact hb
  · intro it it' z e I
    unfold session.Session.begin_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    subst ech
    exact I
omit X in
theorem low_bit (p r j : ℕ) : (p ^^^ r >>> j) &&& 1 = (p.testBit 0 ^^ r.testBit j).toNat := by
  have (x : ℕ) : x &&& 1 = (x.testBit 0).toNat := by
    rw [Nat.and_one_is_mod, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e]
  rw [this, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_zero]
omit X in
theorem bitAt_byte (v : List U8) (a j : ℕ) (h : a < v.length) (hj : j < 8) : bitAt (bytes v) (8 * a + j) = (v[a]!).val.testBit j := by
  rw [bitAt, show (8 * a + j) / 8 = a by omega, show (8 * a + j) % 8 = j by omega, bytes_getD h, getElem!_pos v a h]
theorem bodies_spec (hX : Computes φ) (h : IsDesk y c) (hs : IsSession c.g.τ x s) (h2 : c.g.τ.form ≠ .three) (hr : Shaped replies 4 L)
    (a keys m : Usize) (hm : m.val < 64) (h1 : a.val + m.val / 8 < L) (h3 : keys.val + 32 * (m.val + 1) ≤ L) :
    session.Session.bodies x y replies a keys m ⦃ bits shown =>
      nats bits.val = upTo 4 (fun p => (flagOf φ c s (owned replies.val) a.val m.val p).toNat) ∧
      Blocks shown.val 4 (keyOf φ c s (owned replies.val) keys.val m.val) ⦄ := by
  have := usize_big
  have := hr.room
  have w := width_four h2
  have lt : x.taken.val.length = 128 := by rw [← bytes_length, show bytes x.taken.val = _ from hs.taken.1, hs.taken.2 h2]
  unfold session.Session.bodies session.Session.bodies_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨hz, _⟩ => ?_
  refine index_loop _ (fun k (u : Array U8 4#usize × alloc.vec.Vec U8) =>
    (∀ p < k, (u.1.val[p]!).val = (flagOf φ c s (owned replies.val) a.val m.val p).toNat) ∧
    Blocks u.2.val 4 fun p => if p < k then keyOf φ c s (owned replies.val) keys.val m.val p else zeros 32) _ _ _ _ (by simp)
    ⟨by simp, by rw [show z.val = _ from hz]; exact (Blocks.zero 4).congr (by simp)⟩ ?_ ?_
  · rintro p it it' ⟨bits, shown⟩ hp e ⟨I1, I2⟩
    have hp : p.val < 4 := hp
    dsimp only at I1 I2
    have lo : 32#usize * p ⦃ i => i.val = 32 * p.val ⦄ := Chain.umul _ _ (by simp; omega)
    have nx : p + 1#usize ⦃ i => i.val = p.val + 1 ⦄ := Chain.uadd _ _ (by simp; omega)
    have hi' (i : Usize) (e : i.val = p.val + 1) : 32#usize * i ⦃ j => j.val = 32 * (p.val + 1) ⦄ :=
      spec_mono (Chain.umul _ _ (by simp; omega)) fun j hj => by rw [hj, e]; rfl
    show session.Session.bodies_loop.body x y replies a keys m it bits shown ⦃ _ ⦄
    unfold session.Session.bodies_loop.body group.Group.form
    simp only [e, bind_tc_ok, lift]
    refine spec_bind lo fun i hi => spec_bind nx fun i1 hi1 => spec_bind (hi' i1 hi1) fun i2 hi2 =>
      spec_bind (vec_part x.taken i i2 32 (by omega) (by omega)) fun tk etk => spec_bind (Usize.div_spec _ (by simp)) fun i3 hi3 => ?_
    have hi3 : i3.val = p.val / 2 := hi3
    refine spec_bind (digest_at hs i3 (by omega)) fun d ed => spec_bind (place_spec h p (by omega)) fun i4 hi4 =>
      spec_bind (body_pad_spec hX _ d i4 tk (by rw [Slice.length, etk]; exact part_length _ (by omega))) fun pad ep => ?_
    have ep : bytes pad.val = padOf φ c s p.val := by
      rw [ep, h.g.terms.form, ed, hi3, hi4.1, etk, bytes_part, show bytes x.taken.val = _ from hs.taken.1, hi]; rfl
    refine spec_bind (array_at pad 0#usize (by simp)) fun i5 hi5 => spec_bind (reply_spec hr p hp) fun v ⟨lv, ev⟩ =>
      spec_bind (Chain.udiv8 m) fun i6 hi6 => spec_bind (Usize.add_spec (by omega)) fun i7 hi7 =>
      spec_bind (vec_index v i7 (by omega)) fun i8 hi8 => spec_bind (Chain.urem8 m) fun i9 hi9 =>
      spec_bind (U8.ShiftRight_spec i8 i9 (by omega)) fun i10 ⟨hi10, _⟩ => ?_
    have ef : ((i5 ^^^ i10) &&& 1#u8).val = (flagOf φ c s (owned replies.val) a.val m.val p.val).toNat := by
      have e1 : bitAt (padOf φ c s p.val) 0 = i5.val.testBit 0 := by
        rw [← ep, hi5]; exact bitAt_byte pad.val 0 0 (by simp) (by omega)
      have e2 : bitAt (owned replies.val)[p.val]! (8 * a.val + m.val) = i8.val.testBit i9.val := by
        rw [← ev, hi8, hi7, hi6, hi9, show 8 * a.val + m.val = 8 * (a.val + m.val / 8) + m.val % 8 by omega]
        exact bitAt_byte _ _ _ (by omega) (by omega)
      rw [flagOf, e1, e2, ← low_bit, ← hi10]
      simp
    step as ⟨bits', hb⟩
    refine spec_bind lo fun j hj => spec_bind nx fun j1 hj1 => spec_bind (hi' j1 hj1) fun j2 hj2 =>
      spec_bind (block_mut I2 hp j j2 hj hj2) ?_
    rintro ⟨s0, back⟩ ⟨b1, -, b3⟩
    step as ⟨s1, es1, ls1⟩
    have ls : s1.val.length = 32 := by simpa using ls1
    step as ⟨s2, es2⟩
    have B := b3 s2 (by rw [es2]; exact ls)
    refine spec_bind lo fun k hk => spec_bind nx fun k1 hk1 => spec_bind (hi' k1 hk1) fun k2 hk2 =>
      spec_bind (block_mut B hp k k2 hk hk2) ?_
    rintro ⟨s3, back'⟩ ⟨c1, c2, c3⟩
    refine spec_bind (reply_spec hr p hp) fun v1 ⟨lv1, ev1⟩ => spec_bind (Chain.umul 32#usize m (by simp; omega)) fun i19 hi19 =>
      spec_bind (Usize.add_spec (by simp at hi19; omega)) fun i20 hi20 => spec_bind (Chain.uadd m 1#usize (by simp; omega)) fun i21 hi21 =>
      spec_bind (Chain.umul 32#usize i21 (by simp at hi21 ⊢; omega)) fun i22 hi22 =>
      spec_bind (Usize.add_spec (by simp at hi21 hi22; omega)) fun i23 hi23 => ?_
    have e20 : i20.val = keys.val + 32 * m.val := by rw [hi20, hi19]; rfl
    have e23 : i23.val = keys.val + 32 * (m.val + 1) := by rw [hi23, hi22, hi21]; rfl
    refine spec_bind (vec_part v1 i20 i23 32 (by omega) (by omega)) fun s4 e4 => ?_
    have l4 : s4.val.length = 32 := by rw [e4]; exact part_length _ (by omega)
    refine spec_bind (xor_spec s3 s4 (by simp only [Slice.length]; omega)) fun s5 ⟨l5, e5⟩ => (spec_ok _).2 ⟨_, rfl, fun q hq => ?_, ?_⟩
    · show (bits'.val[q]!).val = _
      rw [hb, Array.set_val_eq, Desk.get_set _ _ _ _ (by simpa using hp)]
      split
      · rename_i k; rw [k, ef]
      · exact I1 q (by omega)
    · refine (c3 s5 (by simp only [Slice.length] at l5; omega)).congr fun q hq => ?_
      by_cases k : q = p.val
      · rw [k, Function.update_self, if_pos (by omega), e5, c2, Function.update_self, es2, es1, e4, bytes_part, ev1, e20, keyOf, ← ep, bytes_drop,
          Array.val_to_slice]
      · rw [Function.update_of_ne k, Function.update_of_ne k]
        split_ifs <;> first | rfl | omega
  · rintro it it' ⟨bits, shown⟩ e ⟨I1, I2⟩
    show session.Session.bodies_loop.body x y replies a keys m it bits shown ⦃ _ ⦄
    unfold session.Session.bodies_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp) fun p h1 h2 => ?_, I2.congr fun p hp => if_pos hp⟩
    have hp : p < 4 := by simpa using h2
    have := I1 p hp
    rw [getElem!_pos bits.val p (by simpa using hp)] at this
    simpa [nats, upTo] using this
theorem follow_loop_spec (hX : Computes φ) {τ} (hs : IsSession τ x s) (f : params.Form) (bits : Array U8 4#usize) (shown : Slice U8)
    (used : Array Usize 2#usize) {flag : ℕ → Bool} {key : ℕ → Bytes} {u : ℕ → ℕ} (hb : ∀ p < 4, (bits.val[p]!).val = (flag p).toNat)
    (hk : Blocks shown.val 4 key) (hu : nats used.val = [u 0, u 1]) (hu' : u 0 ≤ 64 ∧ u 1 ≤ 64) :
    session.Session.follow_loop0 ⟨0#usize, 2#usize⟩ x f bits shown used ⦃ x' used' =>
      let ch (g : ℕ) := chainNext φ (form f) s.digests[g]! (flag (2 * g)).toNat (if flag (2 * g) then Session.far key g else zeros 64)
      IsSession τ x' { s with digests := (s.digests.set 0 (ch 0)).set 1 (ch 1) } ∧
        nats used'.val = [u 0 + (flag 0).toNat, u 1 + (flag 2).toNat] ⦄ := by
  have := usize_big
  obtain ⟨ch, ech⟩ : ∃ ch : ℕ → Bytes, ch = fun g =>
    chainNext φ (form f) s.digests[g]! (flag (2 * g)).toNat (if flag (2 * g) then Session.far key g else zeros 64) := ⟨_, rfl⟩
  have u0 (g : ℕ) (hg : g < 2) : (used.val[g]!).val = u g := by
    rw [← Desk.nats_get _ (by simpa using hg), hu]; interval_cases g <;> rfl
  unfold session.Session.follow_loop0
  refine index_loop _ (fun k (z : session.Session × Array Usize 2#usize) =>
    IsSession τ z.1 { s with digests := (List.range k).foldl (fun D g => D.set g (ch g)) s.digests } ∧
    ∀ g < 2, (z.2.val[g]!).val = u g + if g < k then (flag (2 * g)).toNat else 0) _ _ _ _ (by simp)
    ⟨hs, fun g hg => by simp [u0 g hg, -List.getElem!_eq_getElem?_getD]⟩ ?_ ?_
  · rintro g it it' ⟨z, w⟩ hg e ⟨I1, I2⟩
    have hg : g.val < 2 := hg
    dsimp only at I1 I2
    have two : 2#usize * g ⦃ i => i.val = 2 * g.val ⦄ := Chain.umul _ _ (by simp; omega)
    have bit (i : Usize) (hi : i.val = 2 * g.val) : bits.index_usize i ⦃ b => b.val = (flag (2 * g.val)).toNat ⦄ :=
      spec_mono (array_at bits i (by simp; omega)) fun b eb => by rw [eb, hi, hb _ (by omega)]
    show session.Session.follow_loop0.body f bits shown it z w ⦃ _ ⦄
    unfold session.Session.follow_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind two fun i hi => spec_bind (bit i hi) fun b eb => spec_bind (Pₘ := fun v => v.val.length = 64 ∧
      bytes v.val = if flag (2 * g.val) then Session.far key g.val else zeros 64) ?_ fun far ⟨lf, ef⟩ => ?_
    · split
      · rename_i t
        have t : flag (2 * g.val) = true := by
          rw [t] at eb; cases k : flag (2 * g.val) <;> simp_all
        have l := hk.1
        refine spec_bind (Chain.umul 64#usize g (by simp; omega)) fun i2 hi2 => spec_bind (Usize.sub_spec (by simp at hi2 ⊢; omega))
          fun i3 ⟨hi3, _⟩ => spec_bind (Chain.umul 64#usize g (by simp; omega)) fun i4 hi4 =>
          spec_bind (Usize.sub_spec (by simp at hi4 ⊢; omega)) fun i5 ⟨hi5, _⟩ => ?_
        have e3 : i3.val = 32 * (2 - 2 * g.val) := by simp at hi2 hi3; omega
        have e5 : i5.val = i3.val + 64 := by simp at hi4 hi5; omega
        refine spec_bind (slice_part shown i3 i5 64 e5 (by omega)) fun v ev => spec_mono (to_vec_spec v) fun r er => ?_
        rw [er, ev, if_pos t, Session.far, ← hk.2 _ (by omega), ← hk.2 (3 - 2 * g.val) (by omega), bytes_part, e3]
        refine ⟨part_length _ (by omega), ?_⟩
        rw [show 32 * (3 - 2 * g.val) = 32 * (2 - 2 * g.val) + 32 by omega, part, part, part, ← List.drop_drop,
          show 64 = 32 + 32 from rfl, List.take_add]
      · rename_i t
        have t : ¬ flag (2 * g.val) = true := fun k => t (by rw [k] at eb; scalar_tac)
        refine spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun r ⟨er, _⟩ => ?_
        rw [if_neg t, er]
        exact ⟨by simp, bytes_zeros 64⟩
    refine spec_bind (digest_at I1 g (by omega)) fun d ed => spec_bind two fun i2 hi2 => spec_bind (bit i2 hi2) fun b2 eb2 =>
      spec_bind (next_spec hX f d b2 _ (by rw [Slice.length, deref_val, lf])) fun r er => spec_bind (set_digest I1 g (by omega) r) ?_
    rintro ⟨_, back⟩ hz
    have ed : bytes d.val = s.digests[g.val]! := by
      rw [ed]
      have := hs.digests.2
      rcases (by omega : g.val = 0 ∨ g.val = 1) with k | k <;> simp [k, List.range_succ]
    refine spec_bind two fun i4 hi4 => spec_bind (bit i4 hi4) fun b3 eb3 => spec_bind (array_at w g (by simpa using hg)) fun i7 hi7 => ?_
    have e7 : i7.val = u g.val := by rw [hi7, I2 _ hg, if_neg (by omega)]; rfl
    have : u g.val ≤ 64 := by rcases (by omega : g.val = 0 ∨ g.val = 1) with k | k <;> rw [k] <;> omega
    have := b3.hBounds
    refine spec_bind (Usize.add_spec (by simp at *; omega)) fun i8 hi8 => ?_
    step as ⟨w', hw⟩
    refine ⟨(_, _), rfl, ?_, fun q hq => ?_⟩
    · rw [List.range_succ, List.foldl_concat, show ch g.val = bytes r.val by rw [er, ech, ed, eb2, deref_val, ef]]
      exact hz
    · show (w'.val[q]!).val = _
      rw [hw, Array.set_val_eq, Desk.get_set _ _ _ _ (by simpa using hg)]
      split
      · rename_i k
        rw [k, if_pos (by omega), hi8, e7, ← eb3]; simp
      · rw [I2 q hq]; split_ifs <;> first | rfl | omega
  · rintro it it' ⟨z, w⟩ e ⟨I1, I2⟩
    show session.Session.follow_loop0.body f bits shown it z w ⦃ _ ⦄
    unfold session.Session.follow_loop0.body
    simp only [e, bind_tc_ok]
    subst ech
    refine (spec_ok _).2 ⟨_, rfl, I1, List.ext_getElem (by simp) fun p h1 h2 => ?_⟩
    have hp : p < 2 := by simpa using h2
    have := I2 p hp
    rw [getElem!_pos w.val p (by simpa using hp)] at this
    interval_cases p <;> simpa [nats] using this
theorem follow_spec (hX : Computes φ) {τ} (hs : IsSession τ x s) (f : params.Form) (bits : Array U8 4#usize) (shown : Slice U8)
    (used : Array Usize 2#usize) {flag : ℕ → Bool} {key : ℕ → Bytes} {u : ℕ → ℕ} (hb : nats bits.val = upTo 4 fun p => (flag p).toNat)
    (hk : Blocks shown.val 4 key) (hu : nats used.val = [u 0, u 1]) (hu' : u 0 ≤ 64 ∧ u 1 ≤ 64) :
    session.Session.follow x f bits shown used ⦃ e x' used' =>
      let ch (g : ℕ) := chainNext φ (form f) s.digests[g]! (flag (2 * g)).toNat (if flag (2 * g) then Session.far key g else zeros 64)
      let u' (g : ℕ) := u g + (flag (2 * g)).toNat
      if flag 0 ≠ flag 1 ∨ flag 2 ≠ flag 3 then e = .Differ
      else if flag 0 ∧ flag 2 then e = .Pass ∧ x' = x ∧ used' = used
      else e = (if 0 < s.plan.slots ∧ (u' 0 = s.plan.slots ∨ u' 1 = s.plan.slots) then .Full else .Miss) ∧
        IsSession τ x' { s with digests := (s.digests.set 0 (ch 0)).set 1 (ch 1) } ∧ nats used'.val = [u' 0, u' 1] ⦄ := by
  have hb' : ∀ p < 4, (bits.val[p]!).val = (flag p).toNat := fun p hp => by
    rw [← Desk.nats_get _ (by simpa using hp), hb, upTo_get _ hp]
  have bit (i : Usize) (hi : i.val < 4) : bits.index_usize i ⦃ b => b.val = (flag i.val).toNat ⦄ :=
    spec_mono (array_at bits i hi) fun b eb => by rw [eb, hb' _ hi]
  have same {a b : U8} {p q : Bool} (ha : a.val = p.toNat) (hb : b.val = q.toNat) : (a != b) = true ↔ p ≠ q := by
    rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, ha, hb]; cases p <;> cases q <;> simp
  have one {a : U8} {p : Bool} (ha : a.val = p.toNat) : a = 1#u8 ↔ p = true := by
    rw [UScalar.eq_equiv, ha]; cases p <;> simp
  have rest (no : ¬ (flag 0 ≠ flag 1 ∨ flag 2 ≠ flag 3)) (no' : ¬ (flag 0 ∧ flag 2)) : (do
      let (self1, used1) ← session.Session.follow_loop0 ⟨0#usize, 2#usize⟩ x f bits shown used
      if self1.plan.slots > 0#usize then do
        let i6 ← Array.index_usize used1 0#usize
        if i6 = self1.plan.slots then ok (session.End.Full, self1, used1) else do
          let i7 ← Array.index_usize used1 1#usize
          if i7 = self1.plan.slots then ok (session.End.Full, self1, used1) else ok (session.End.Miss, self1, used1)
      else ok (session.End.Miss, self1, used1)) ⦃ e x' used' =>
      let ch (g : ℕ) := chainNext φ (form f) s.digests[g]! (flag (2 * g)).toNat (if flag (2 * g) then Session.far key g else zeros 64)
      let u' (g : ℕ) := u g + (flag (2 * g)).toNat
      if flag 0 ≠ flag 1 ∨ flag 2 ≠ flag 3 then e = .Differ
      else if flag 0 ∧ flag 2 then e = .Pass ∧ x' = x ∧ used' = used
      else e = (if 0 < s.plan.slots ∧ (u' 0 = s.plan.slots ∨ u' 1 = s.plan.slots) then .Full else .Miss) ∧
        IsSession τ x' { s with digests := (s.digests.set 0 (ch 0)).set 1 (ch 1) } ∧ nats used'.val = [u' 0, u' 1] ⦄ := by
    refine spec_bind (follow_loop_spec hX hs f bits shown used hb' hk hu hu') ?_
    rintro ⟨z, w⟩ ⟨I1, I2⟩
    have ep : z.plan.slots.val = s.plan.slots := congrArg Plan.slots I1.plan.1
    have get (i : Usize) (hi : i.val < 2) : w.index_usize i ⦃ v => v.val = u i.val + (flag (2 * i.val)).toNat ⦄ :=
      spec_mono (array_at w i hi) fun v ev => by
        rw [ev, ← Desk.nats_get _ (by simpa using hi), show nats w.val = _ from I2]
        rcases (by omega : i.val = 0 ∨ i.val = 1) with k | k <;> rw [k] <;> rfl
    simp only [if_neg no, if_neg no']
    show (ite _ _ _) ⦃ _ ⦄
    split
    · rename_i pos
      have pos : 0 < s.plan.slots := by scalar_tac
      refine spec_bind (get 0#usize (by simp)) fun a ha => ?_
      split
      · rename_i k
        exact (spec_ok _).2 ⟨(if_pos ⟨pos, .inl (by rw [← ep, ← k]; exact ha.symm)⟩).symm, I1, I2⟩
      rename_i k
      refine spec_bind (get 1#usize (by simp)) fun b hb => ?_
      split
      · rename_i k'
        exact (spec_ok _).2 ⟨(if_pos ⟨pos, .inr (by rw [← ep, ← k']; exact hb.symm)⟩).symm, I1, I2⟩
      · rename_i k'
        refine (spec_ok _).2 ⟨(if_neg fun t => ?_).symm, I1, I2⟩
        rcases t.2 with t | t
        · exact k (UScalar.eq_of_val_eq (ha.trans (t.trans ep.symm)))
        · exact k' (UScalar.eq_of_val_eq (hb.trans (t.trans ep.symm)))
    · rename_i z0
      exact (spec_ok _).2 ⟨(if_neg fun t => z0 (by have := t.1; scalar_tac)).symm, I1, I2⟩
  unfold session.Session.follow
  refine spec_bind (bit 0#usize (by simp)) fun b0 e0 => spec_bind (bit 1#usize (by simp)) fun b1 e1 => ?_
  by_cases k0 : (b0 != b1) = true
  · rw [if_pos k0]
    exact (spec_ok _).2 ((if_pos (Or.inl ((same e0 e1).1 k0))).mpr rfl)
  rw [if_neg k0]
  refine spec_bind (bit 2#usize (by simp)) fun b2 e2 => spec_bind (bit 3#usize (by simp)) fun b3 e3 => ?_
  by_cases k1 : (b2 != b3) = true
  · rw [if_pos k1]
    exact (spec_ok _).2 ((if_pos (Or.inr ((same e2 e3).1 k1))).mpr rfl)
  rw [if_neg k1]
  have no : ¬ (flag 0 ≠ flag 1 ∨ flag 2 ≠ flag 3) := fun t => t.elim (fun t => k0 ((same e0 e1).2 t)) fun t => k1 ((same e2 e3).2 t)
  refine spec_bind (bit 0#usize (by simp)) fun b4 e4 => ?_
  by_cases p0 : b4 = 1#u8
  · rw [if_pos p0]
    refine spec_bind (bit 2#usize (by simp)) fun b5 e5 => ?_
    by_cases p2 : b5 = 1#u8
    · rw [if_pos p2]
      have both : flag 0 = true ∧ flag 2 = true := ⟨(one e4).1 p0, (one e5).1 p2⟩
      exact (spec_ok _).2 ((if_neg no).mpr ((if_pos both).mpr ⟨rfl, rfl, rfl⟩))
    · rw [if_neg p2]
      exact rest no fun t => p2 ((one e5).2 t.2)
  · rw [if_neg p0]
    exact rest no fun t => p0 ((one e4).2 t.1)
end Refine.Ogive.Sess
