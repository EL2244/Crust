import Refine.MoulinLines.Proof.Good
import Refine.MoulinLines.Proof.Calls
import Refine.MoulinCore.Proof.Stream.Hash
/-! # The hashes, the public signs and the constants -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

theorem bit_spec (y : Slice U8) (row c : Usize) (h : row.val + c.val / 8 < y.length) :
    signs.bit y row c ⦃ r => r.val = (bitOf (bytes y.val) (8 * row.val + c.val)).toNat ⦄ := by
  unfold signs.bit
  have hl : y.val.length ≤ Usize.max := y.property
  replace h : row.val + c.val / 8 < y.val.length := h
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨b, hb⟩
  step as ⟨i3, hi3⟩
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  have e : (8 * row.val + c.val) / 8 = i1.val := by omega
  have e' : (8 * row.val + c.val) % 8 = i3.val := by omega
  rw [bitOf, e, e', bytes_getD (by omega), ← hb, Nat.toNat_testBit, ← Nat.shiftRight_eq_div_pow, ← hs]
  have : t.val = s.val % 2 := by rw [ht, ← Nat.and_one_is_mod]; simp
  rw [← this]
  scalar_tac

theorem stream_spec [X : moulin_core.Ext] {l : Str} {s : String} (h : Spells l s) (p : Slice (Slice U8)) :
    moulin_core.hash.g l p ⦃ x => ∀ out, moulin_core.hash.Stream.fill x out ⦃ r =>
      bytes r.2.val = oracle X ("moulin-" ++ s) (parts p.val) out.val.length ⦄ ⦄ :=
  spec_mono (g_spec p) fun x hx out => spec_mono (fill_spec hx.is out) fun r hr => by rw [hr.1, h.labelled]; rfl
theorem signs_spec [X : moulin_majority.Ext] (session coin : Slice U8) (a : U16) (count : Usize) : hash.signs session coin a count ⦃ r =>
    bytes r.val = oracle X.toExt "moulin-lines/signs" [bytes session.val, bytes coin.val, le 2 a.val] count.val ⦄ := by
  unfold hash.signs hash.SIGNS
  refine spec_bind (alloc.vec.from_elem_spec _ _ count rfl) fun v hv => ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (stream_spec (spells_toStr "lines/signs") _) fun x hx => spec_bind (hx _) fun r hr => (spec_ok _).2 ?_
  have lv : v.slice.val.length = count.val := hv.2
  simpa [parts, Array.make, lv, Rust.u16_to_le] using hr
theorem hashes (X : moulin_majority.Ext) : Hashes X where
  piece session seeds := by
    unfold hash.piece hash.PIECE hash.PIECE_BYTES
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, secret_new, secret_deref_mut]
    refine spec_bind (stream_spec (spells_toStr "lines/piece") _) fun x hx => spec_bind (hx _) fun r hr => (spec_ok _).2 ?_
    have lv : v.slice.val.length = 64 := hv.2
    simpa [parts, Array.make, lv] using hr
  bind session number piece := by
    unfold hash.bind hash.BIND hash.BIND_BYTES
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (stream_spec (spells_toStr "lines/bind") _) fun x hx => spec_bind (hx _) fun r hr => (spec_ok _).2 ?_
    have lv : v.slice.val.length = 192 := hv.2
    simpa [parts, Array.make, lv] using hr
  signs session coin a count _ := signs_spec session coin a count
  bit := bit_spec

/-- One encoded part can be read off the front. -/
theorem encoded_front {p q r s : Common.Bytes} (hp : p.length < 2 ^ 61) (hq : q.length < 2 ^ 61)
    (h : moulin_core.encoded [p] ++ r = moulin_core.encoded [q] ++ s) : p = q ∧ r = s := by
  have small (x : ℕ) (hx : x < 2 ^ 61) : (8 * x).log2 / 8 + 1 ≤ 8 := by
    by_cases c : 8 * x = 0
    · rw [c]; decide
    · have : (8 * x).log2 < 64 := (Nat.log2_lt c).2 (by omega)
      omega
  have fits (x : ℕ) : 8 * x < 256 ^ ((8 * x).log2 / 8 + 1) := by
    refine Nat.lt_log2_self.trans_le ?_
    rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp only [moulin_core.encoded_form, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.cons.injEq,
    List.append_assoc] at h
  obtain ⟨h1, h2⟩ := h
  have s1 := small _ hp
  have s2 := small _ hq
  have e : (8 * p.length).log2 / 8 + 1 = (8 * q.length).log2 / 8 + 1 := by
    have := congrArg Fin.val h1
    simp only [Fin.val_ofNat] at this
    omega
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp [e])
  have h5 := congrArg number (List.reverse_injective h3)
  rw [number_le, number_le, Nat.mod_eq_of_lt (fits _), Nat.mod_eq_of_lt (fits _)] at h5
  exact List.append_inj h4 (by omega)
theorem expands {D M first N} (L : Layout D M first N) (G : Good M first) : Expands D M := by
  refine ⟨fun X session coin => ?_, fun s c s' c' a a' hl h => ?_⟩
  swap
  · have small := G.directions
    have split (x y z : Common.Bytes) : moulin_core.encoded [x, y, z] =
        moulin_core.encoded [x] ++ (moulin_core.encoded [y] ++ (moulin_core.encoded [z] ++ [])) := by simp [moulin_core.encoded_form]
    rw [split, split] at h
    obtain ⟨e1, h⟩ := encoded_front (hl s (by simp)) (hl s' (by simp)) h
    obtain ⟨e2, h⟩ := encoded_front (hl c (by simp)) (hl c' (by simp)) h
    have := congrArg number (encoded_front (by simp) (by simp) h).1
    rw [number_le, number_le] at this
    exact ⟨e1, e2, Fin.ext (by omega)⟩
  have dirs := L.sized.directions
  obtain ⟨p, ep, hp⟩ := spec_imp_exists L.sized.public_bytes
  obtain ⟨d, ed, hd⟩ := spec_imp_exists L.sized.direction_bytes
  have small := G.directions
  unfold signs.expand signs.expand_loop
  simp only [ep, bind_tc_ok]
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = (List.range k).flatMap fun a =>
    oracle X.toExt "moulin-lines/signs" [bytes session.val, bytes coin.val, le 2 a] (directionBytes M)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have lo : o.val.length = i.val * directionBytes M := by
      rw [← bytes_length, ho]; simp [oracle, List.length_flatMap]
    unfold signs.expand_loop.body
    simp only [e, bind_tc_ok, Std.lift, ed]
    refine spec_bind (signs_spec ..) fun v hv => ?_
    have lv : v.val.length = directionBytes M := by rw [← bytes_length, hv, hd]; simp [oracle]
    have fits : (i.val + 1) * directionBytes M ≤ Usize.max :=
      (Nat.mul_le_mul_right _ (dirs ▸ hi)).trans (show publicBytes M ≤ _ by scalar_tac)
    refine spec_bind (extend_spec _ _ (by rw [deref_val, lo, lv]; linarith)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have cast : (UScalar.cast .U16 i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [ho', bytes_append, ho, deref_val, hv, cast, hd, List.range_succ, List.flatMap_append]; simp
  · intro it it' o e ho
    unfold signs.expand_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, dirs ▸ ho⟩

theorem constants : Constants where
  counts := by
    refine ⟨by simp [nats, global_simps], by simp [global_simps], ?_, ?_⟩
    all_goals
      first | unfold paley.PIECE | unfold transform.LONGEST
      refine eq_of ?_
      rcases System.Platform.numBits_eq with e | e <;> step as ⟨r, hr⟩ <;>
        exact UScalar.eq_of_val_eq (by simp [hr, Usize.size, Usize.numBits, e])
  suites := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨map_eq ?_, map_eq ?_⟩
    all_goals
      first | unfold suite.SUITE_18 | unfold suite.SUITE_35
      unfold moulin_core.gauss.Gaussian.plus
      step*
      simp [MoulinCore.numbers, ints, nats, *, U64.size, U64.numBits]
  accepted := by
    unfold suite.Of18.Insts.Moulin_linesSuiteAccepted.SUITE suite.Of35.Insts.Moulin_linesSuiteAccepted.SUITE
    exact ⟨rfl, rfl⟩
end Refine.MoulinLines
