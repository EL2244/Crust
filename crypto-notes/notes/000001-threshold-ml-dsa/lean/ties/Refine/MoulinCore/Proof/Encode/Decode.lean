import Refine.MoulinCore.Proof.Encode.Span
open MoulinMajority
/-! # spans and spans_most find the parts of an encoding -/
namespace Refine.Moulin
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Refine.Moulin.Code ControlFlow
open Common (Bytes Dig)

def Code.StandsAt (y : Bytes) (place : ℕ) (s : Bytes) : Prop := s.length < 2 ^ 61 ∧ ∃ rest, y.drop place = one s ++ rest
theorem Code.StandsAt.facts {y : Bytes} {place : ℕ} {s : Bytes} (h : StandsAt y place s) :
    let w := digits (8 * s.length)
    (y.getD place 0).val = w ∧ w ≤ 8 ∧ place + 1 + w + s.length ≤ y.length ∧
      between y (place + 1) (place + 1 + w) = (MoulinMajority.le w (8 * s.length)).reverse := by
  obtain ⟨hs, rest, e⟩ := h
  have hw := digits_le (x := 8 * s.length) (by omega)
  have hl := congrArg List.length e
  simp only [List.length_drop, List.length_append, one_length] at hl
  refine ⟨?_, hw, by omega, ?_⟩
  · have := congrArg (·.getD 0 0) e
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero] at this
    rw [List.getD_eq_getElem?_getD, this]
    simp only [one, leftEncode_cons, List.cons_append, List.getElem?_cons_zero, Option.getD_some, Fin.val_ofNat]
    omega
  · rw [between, ← List.drop_drop, e]
    simp [one, leftEncode_cons]
theorem Code.part_at_spec (b : Slice U8) (place : Usize) (h : place.val < b.val.length) : hash.part_at b place ⦃ r =>
    r.elim (∀ s, ¬ StandsAt (Rust.bytes b.val) place.val s) fun a => ∃ s, SpanIs (Rust.bytes b.val) a s ∧ s.length < 2 ^ 61 ∧
      place.val < a.end.val ∧ (Rust.bytes b.val).drop place.val = one s ++ (Rust.bytes b.val).drop a.end.val ⦄ := by
  have hw := vb_getD h
  unfold hash.part_at
  step as ⟨c, hc⟩
  step as ⟨w, hw'⟩
  have ew : w.val = ((Rust.bytes b.val).getD place.val 0).val := by rw [hw, ← hc]; scalar_tac
  split
  · exact (spec_ok _).2 fun s hs => by have := hs.facts; ((try simp only [nums] at *) <;> omega)
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  split
  · exact (spec_ok _).2 fun s hs => by have := hs.facts; ((try simp only [nums] at *) <;> omega)
  step as ⟨i4, h4⟩
  step as ⟨start, hst⟩
  step as ⟨i5, h5⟩
  step as ⟨d, ed, ld⟩
  have ed' : Rust.bytes d.val = between (Rust.bytes b.val) (place.val + 1) (place.val + 1 + w.val) := by rw [ed, vb_between, h5, hst, h4]
  have : d.val.length ≤ 8 := by ((try simp only [nums] at *) <;> omega)
  step as ⟨bits, hb⟩
  have known : ∀ s, StandsAt (Rust.bytes b.val) place.val s → bits.val = 8 * s.length ∧ w.val = digits (8 * s.length) := fun s hs => by
    obtain ⟨f1, -, -, f4⟩ := hs.facts
    exact ⟨by rw [hb, ed', ew, f1, f4, highFirst_digits], ew.trans f1⟩
  step as ⟨m, hm⟩
  split
  · exact (spec_ok _).2 fun s hs => by have := known s hs; ((try simp only [nums] at *) <;> omega)
  step as ⟨v, ev⟩
  have lv := congrArg List.length ev
  rw [Rust.bytes_length, leftEncode_length] at lv
  step as ⟨t, et, _⟩
  have et' : Rust.bytes t.val = (MoulinMajority.le (digits bits.val) bits.val).reverse := by rw [et, Rust.bytes_drop, ev, leftEncode_cons]; rfl
  rw [slice_ne, bind_tc_ok]
  split
  · next ne =>
    refine (spec_ok _).2 fun s hs => of_decide_eq_true ne ?_
    rw [et', ed', (known s hs).1, (known s hs).2, hs.facts.2.2.2]
  next ne =>
  have same : Rust.bytes t.val = Rust.bytes d.val := by simpa using ne
  step as ⟨n, hn⟩
  step as ⟨left, hleft⟩
  step as ⟨l64, hl64⟩
  split
  · exact (spec_ok _).2 fun s hs => by have := known s hs; have := hs.facts; ((try simp only [nums] at *) <;> omega)
  step as ⟨n', hn'⟩
  step as ⟨k, hk⟩
  have ek : k.val = n'.val := by rw [hk, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt (show n'.val ≤ left.val by ((try simp only [nums] at *) <;> omega)) left.bv.isLt)
  step as ⟨stop, hstop⟩
  have ls : (between (Rust.bytes b.val) start.val stop.val).length = k.val := by rw [between_length (by ((try simp only [nums] at *) <;> omega))]; omega
  have e8 : 8 * k.val = bits.val := by ((try simp only [nums] at *) <;> omega)
  have ewd : w.val = digits bits.val := by
    have := congrArg List.length (et'.symm.trans same)
    simp only [List.length_reverse, little_length, Rust.bytes_length] at this
    ((try simp only [nums] at *) <;> omega)
  refine ⟨_, ⟨by ((try simp only [nums] at *) <;> omega), by ((try simp only [nums] at *) <;> omega), rfl⟩, by rw [ls]; have := bits.bv.isLt; change bits.val < 2 ^ 64 at this; omega, by ((try simp only [nums] at *) <;> omega), ?_⟩
  rw [one, ls, e8, leftEncode_cons, ← et', same, ed', List.drop_eq_getElem_cons (by simpa using h),
    drop_eq_between _ (show place.val + 1 ≤ place.val + 1 + w.val by omega), show place.val + 1 + w.val = start.val by omega,
    drop_eq_between _ (show start.val ≤ stop.val by omega)]
  simp only [List.cons_append, List.append_assoc, List.cons.injEq, and_true]
  refine Fin.ext ?_
  rw [Fin.val_ofNat, ← ewd, ew, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]
  exact (Nat.mod_eq_of_lt (Fin.isLt _)).symm

/-- A decoder's result is the protocol's decoding. -/
theorem Decodes.game {P y r} (h : Decodes P y r) (hy : y.length < 2 ^ 61) :
    r.elim (∀ p, decodeParts y = some p → ¬ P p) fun l => ∃ p, decodeParts y = some p ∧ P p ∧ Parts y l.val p := by
  cases r with
  | none =>
    intro p e hp
    rw [decodeParts] at e
    split at e
    · next c =>
      have := c.choose_spec
      rw [Option.some.inj e] at this
      exact h p (short_of_length (this ▸ hy)) hp this
    · cases e
  | some l =>
    obtain ⟨p, h1, -, h3, rfl⟩ := h
    exact ⟨p, decodeParts_encode (by omega), h3, h1⟩
/-- spans_most finds the parts of an encoding of at most so many parts. -/
@[step] theorem spans_most_spec (b : Slice U8) (most : Usize) :
    hash.spans_most b most ⦃ r => Decodes (·.length ≤ most.val) (Rust.bytes b.val) r ⦄ := by
  unfold hash.spans_most hash.spans_most_loop
  refine loop.spec_decr_nat (fun x => b.val.length - x.2.val) (fun x => x.2.val ≤ b.val.length ∧ ∃ p, Parts (Rust.bytes b.val) x.1.val p ∧
    ShortParts p ∧ p.length ≤ most.val ∧ encode p ++ (Rust.bytes b.val).drop x.2.val = Rust.bytes b.val) _ _ _ ?_
    ⟨Nat.zero_le _, [], show Parts _ [] [] from .nil, short_nil, Nat.zero_le _, rfl⟩
  rintro ⟨l, place⟩ ⟨h1, p, hp, hs, hm, e⟩
  dsimp only at h1 hp e
  have hl := hp.length
  simp only [hash.spans_most_loop.body]
  split
  · next lt =>
    have lt' : place.val < b.val.length := by scalar_tac
    have more : ∀ q, ShortParts q → encode q = Rust.bytes b.val → p.length < q.length ∧ ∃ s, StandsAt (Rust.bytes b.val) place.val s := fun q hq eq => by
      obtain ⟨q', rfl, e'⟩ := encode_prefix hs hq (e.trans eq.symm)
      cases q' with
      | nil => have := congrArg List.length e'; simp at this; omega
      | cons s q' => exact ⟨by simp, s, (short_cons.1 (short_append.1 hq).2).1, _, e'.trans (encode_cons ..)⟩
    split
    · exact (spec_ok _).2 fun q hq hl' eq => by have := (more q hq eq).1; scalar_tac
    refine spec_bind (part_at_spec b place lt') fun o ho => ?_
    cases o with
    | none =>
      simp only [branch_none, from_residual_eq, bind_tc_ok]
      exact (spec_ok _).2 fun q hq _ eq => (more q hq eq).2.elim ho
    | some a =>
      obtain ⟨s, a1, a2, a3, a4⟩ := ho
      simp only [branch_some, bind_tc_ok]
      step as ⟨l', el⟩
      have := a1.2.1
      rw [Rust.bytes_length] at this
      refine ⟨this, ⟨p ++ [s], el ▸ hp.snoc a1, short_append.2 ⟨hs, short_cons.2 ⟨a2, short_nil⟩⟩, by simp; scalar_tac, ?_⟩, by omega⟩
      rw [encode_snoc, List.append_assoc, ← a4, e]
  · exact (spec_ok _).2 ⟨p, hp, hs, hm, by rwa [List.drop_eq_nil_of_le (by rw [Rust.bytes_length]; scalar_tac), List.append_nil] at e⟩
/-- spans finds the parts of an encoding of exactly so many parts. -/
@[step] theorem spans_spec (b : Slice U8) (count : Usize) :
    hash.spans b count ⦃ r => Decodes (·.length = count.val) (Rust.bytes b.val) r ⦄ := by
  unfold hash.spans
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [branch_none, from_residual_eq, bind_tc_ok]
    exact (spec_ok _).2 fun p hp e => ho p hp e.le
  | some l =>
    obtain ⟨p, h1, h2, h3, h4⟩ := ho
    have := h1.length
    simp only [branch_some, bind_tc_ok]
    split
    · exact (spec_ok _).2 ⟨p, h1, h2, by scalar_tac, h4⟩
    · exact (spec_ok _).2 fun q hq e eq => by have := encode_inj h2 hq (h4.trans eq.symm); subst this; scalar_tac
end Refine.Moulin
