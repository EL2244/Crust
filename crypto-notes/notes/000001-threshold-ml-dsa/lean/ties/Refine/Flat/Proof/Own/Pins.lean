import Refine.Flat.Proof.Own.Claims
import Refine.Flat.Proof.Model.Length
import Refine.Flat.Proof.Own.PinTable
/-! # The classes of the code are the systems of the model -/
noncomputable section
namespace Refine.Flat.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Reader Refine.Aggregate Refine.Flat aggregate_flat_verify
open Aggregate.Flat (Suite withDigest)

/-- The suite of systems, with a digest or without. Its systems, steps and grinding values do not read the table. -/
def suiteOf (dig : Bool) : Suite := if dig then withDigest 0 else Aggregate.Flat.plain
/-- The digest is rounded while its ten slots fit, and the slots in use. -/
def roundedOf (dig : Bool) (s : ℕ) : Bool := dig && decide (s + 10 ≤ 1024)
@[inherit_doc roundedOf]
def slotsOf (dig : Bool) (s : ℕ) : ℕ := s + if roundedOf dig s then 10 else 0
/-- The byte of the system for s signers. -/
def byteOf (dig sm : Bool) (s : ℕ) : ℕ := 192 + (if dig then (if roundedOf dig s then 0 else 16) else 32) +
  (if slotsOf dig s ≤ 64 then 6 else if slotsOf dig s ≤ 256 then 8 else 10) + sm.toNat
/-- The bits of all nonces of a system. -/
def bitsOf (Z : Suite) (y : ℕ × ℕ × List Lv) : ℕ := ((Z.grinds y ++ y.2.2.flatMap (fun l => l.gq :: foldGrinds (l.k - 1)) ++
  List.replicate (lastVars (y.1 + 13) y.2.2) (powG 2)).map Aggregate.Reader.width).sum

/-- The class p is the system y. -/
structure Fits (p : pins.Pin) (dig sm : Bool) (s : ℕ) (y : ℕ × ℕ × List Lv) : Prop where
  byte : p.byte.val = byteOf dig sm s
  system : (suiteOf dig).systems.lookup (byteOf dig sm s) = some y
  form : p.form = .Whole
  n : p.n.val = y.1
  r : p.row_bits.val = y.2.1
  digest : p.digest = if dig then (if roundedOf dig s then .Rounded else .Unrounded) else .Absent
  slots : slotsOf dig s ≤ 2 ^ y.1
  first : p.grind_first.val = 8
  roots : p.grind_roots.val = 18
  low : p.opening.row_slot_bits.val = y.1 - 6
  shapes : pins.level1.Pin.shapes p ⦃ v => v.val.map (fun a => a.val.map (·.val)) = y.2.2.map fun l => [l.k, l.rate, l.gq, l.t] ⦄
  bits : pins.level1.Pin.nonce_bits p ⦃ b => b.val = bitsOf (suiteOf dig) y ⦄
  most : pins.level1.Pin.most_opening_words p ⦃ w => 14 * 2 ^ y.2.1 + 2 ^ 13 + w.val = mostWords y ⦄

/-- Whether a class has a digest, and the slots that it gives s signers. -/
def digOf : pins.Rounding → Bool | .Absent => false | _ => true
@[inherit_doc digOf]
def usedBy (d : pins.Rounding) (s : ℕ) : ℕ := s + match d with | .Rounded => 10 | _ => 0
/-- Row i serves s signers of this kind. -/
def Serves (kind : pins.level1.Kind) (s i : ℕ) : Prop := digOf (pinRow i).1 = digested kind ∧ (pinRow i).2.2 = small kind ∧
  1 ≤ s ∧ usedBy (pinRow i).1 s ≤ 2 ^ (pinRow i).2.1

/-- The numbers of each row are those of its system. -/
theorem rows_systems : ∀ i < 14, ((suiteOf (digOf (pinRow i).1)).systems.lookup (byteN (pinRow i).1 (pinRow i).2.1 (pinRow i).2.2)).any
    (fun y => let n := (pinRow i).2.1; let sh := shapesN n (pinRow i).2.2; decide (y.1 = n ∧
      y.2.1 = rowBits (pinRow i).1 n (pinRow i).2.2 ∧ (y.2.2.map fun l => [l.k, l.rate, l.gq, l.t]) = sh ∧
      codeBits (digOf (pinRow i).1) n y.2.1 sh = bitsOf (suiteOf (digOf (pinRow i).1)) y ∧
      14 * 2 ^ y.2.1 + 2 ^ 13 + (2 ^ 12 + levelMost (n + 13) sh) = mostWords y ∧ Small (n + 13) sh ∧ sh.length ≤ 8 ∧ n ≤ 10 ∧
      y.2.1 ≤ 10)) = true := by
  decide +kernel

/-- The first row that serves is the system of the model. -/
theorem first_row {kind : pins.level1.Kind} {s i : ℕ} (hi : i < 14) (h : Serves kind s i) (hf : ∀ j < i, ¬ Serves kind s j) :
    byteN (pinRow i).1 (pinRow i).2.1 (pinRow i).2.2 = byteOf (digested kind) (small kind) s ∧
      (pinRow i).1 = (if digested kind then (if roundedOf (digested kind) s then .Rounded else .Unrounded) else .Absent) ∧
      usedBy (pinRow i).1 s = slotsOf (digested kind) s := by
  have f (j : ℕ) : j < i → ¬ Serves kind s j := hf j
  have f0 := f 0; have f1 := f 1; have f2 := f 2; have f4 := f 4; have f5 := f 5
  have f7 := f 7; have f8 := f 8; have f9 := f 9; have f11 := f 11; have f12 := f 12
  clear f hf
  cases kind <;> interval_cases i <;>
    simp [Serves, pinRow, digOf, usedBy, digested, small, byteN, byteOf, slotsOf, roundedOf] at * <;>
    (try split_ifs) <;> omega
/-- Some row serves each count from 1 to 1,024. -/
theorem some_row (kind : pins.level1.Kind) {s : ℕ} (hs : s ≤ 1024) (h : ∀ j < 14, ¬ Serves kind s j) : s = 0 := by
  have f3 := h 3 (by norm_num); have f6 := h 6 (by norm_num); have f10 := h 10 (by norm_num); have f13 := h 13 (by norm_num)
  cases kind <;> simp [Serves, pinRow, digOf, usedBy, digested, small] at * <;> omega

theorem IsRow.fits {p : pins.Pin} {kind : pins.level1.Kind} {s i : ℕ} (hi : i < 14)
    (hp : IsRow p (pinRow i).1 (pinRow i).2.1 (pinRow i).2.2) (h : Serves kind s i) (hf : ∀ j < i, ¬ Serves kind s j) :
    ∃ y, Fits p (digested kind) (small kind) s y := by
  obtain ⟨e1, e2, e3⟩ := first_row hi h hf
  obtain ⟨y, hy, hd⟩ := (Option.any_eq_true _ _).1 (rows_systems i hi)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := of_decide_eq_true hd
  have hn := hp.bits
  have hdig : p.digested = ok (digOf (pinRow i).1) := by rw [digested_eq, hp.digest]; cases (pinRow i).1 <;> rfl
  rw [← hn] at a8
  rw [h.1] at hy a4 hdig
  refine ⟨y, hp.byte.trans e1, e1 ▸ hy, hp.form, hn.trans a1.symm, hp.r.trans a2.symm, hp.digest.trans e2, ?_, hp.first, hp.roots,
    a1 ▸ hp.low, a3 ▸ hp.shapes, ?_, ?_⟩
  · rw [← e3, a1]; exact h.2.2.2
  · refine WP.spec_mono (bits_spec hp.form a8 (by rw [hp.r, ← a2]; exact a9) hdig hp.first hp.roots hp.shapes
      (by rw [hn]; exact a6) a7) fun b hb => ?_
    rw [hb, ← a4, hn, hp.r, a2]
  · refine WP.spec_mono (most_spec hp.form a8 hp.shapes (by rw [hn]; exact a6) a7) fun w hw => ?_
    rw [hw, ← a5, hn]

theorem IsRow.kind {p : pins.Pin} {i : ℕ} (hi : i < 14) (hp : IsRow p (pinRow i).1 (pinRow i).2.1 (pinRow i).2.2) :
    pins.level1.Pin.kind p ⦃ k => digested k = digOf (pinRow i).1 ∧ small k = (pinRow i).2.2 ⦄ := by
  have hb : p.byte.val % 2 = (pinRow i).2.2.toNat := by rw [hp.byte]; interval_cases i <;> rfl
  have hdig : p.digested = ok (digOf (pinRow i).1) := by rw [digested_eq, hp.digest]; cases (pinRow i).1 <;> rfl
  unfold pins.level1.Pin.kind
  simp only [hdig, bind_tc_ok]
  step as ⟨x, hx⟩
  have e : x = 1#u8 ↔ (pinRow i).2.2 = true := by
    rw [show x = 1#u8 ↔ x.val = 1 from ⟨fun h => by rw [h]; rfl, fun h => by scalar_tac⟩, hx, hb]
    cases (pinRow i).2.2 <;> simp
  cases digOf (pinRow i).1 <;> cases hs : (pinRow i).2.2 <;> simp [e, hs, digested, small]
theorem kind_eq (k k' : pins.level1.Kind) : pins.level1.Kind.Insts.CoreCmpPartialEqKind.eq k k' ⦃ b =>
    b = true ↔ digested k = digested k' ∧ small k = small k' ⦄ := by
  cases k <;> cases k' <;> simp [pins.level1.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant,
    pins.level1.Kind.read_discriminant, digested, small]
theorem IsRow.slots {p : pins.Pin} {i : ℕ} (hi : i < 14) (hp : IsRow p (pinRow i).1 (pinRow i).2.1 (pinRow i).2.2) (s : Usize)
    (hs : s.val ≤ 1024) : p.slots s ⦃ r => r.val = usedBy (pinRow i).1 s.val ⦄ := by
  have hd : DigestIs p (digOf (pinRow i).1) (match (pinRow i).1 with | .Rounded => true | _ => false) := by
    rw [DigestIs, hp.digest]; cases (pinRow i).1 <;> rfl
  refine WP.spec_mono (slots_spec hd s (by omega)) fun r hr => ?_
  rw [hr, hp.bits]
  interval_cases i <;> rfl

theorem pin_spec (kind : pins.level1.Kind) (s : Usize) (hs : s.val ≤ 1024) : pins.pin kind s ⦃ o => match o with
    | none => s.val = 0
    | some p => 1 ≤ s.val ∧ ∃ y, Fits p (digested kind) (small kind) s.val y ⦄ := by
  obtain ⟨a, ea, ha⟩ := WP.spec_imp_exists PINS_spec
  unfold pins.pin pins.pin_loop
  simp only [ea, bind_tc_ok, lift]
  have hl : (Slice.len a.to_slice).val = 14 := by simp
  refine Rust.span_scan Rust.stepsSize _ (fun i => ∀ j < i, ¬ Serves kind s.val j) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e hI
    rw [hl] at hi
    have hp := ha i.val hi
    have hn : (a.val[i.val]'(by simpa using hi)).n.val ≤ 10 := by rw [hp.bits]; interval_cases i.val <;> decide
    have next (h : ¬ Serves kind s.val i.val) : ∀ j < i.val + 1, ¬ Serves kind s.val j := fun j hj =>
      (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hI j) fun e => e ▸ h
    have le : s.val ≤ usedBy (pinRow i.val).1 s.val := Nat.le_add_right _ _
    unfold pins.pin_loop.body
    simp only [e, ea, bind_tc_ok]
    step as ⟨p, hp'⟩
    subst hp'
    step with IsRow.kind hi hp as ⟨k, k1, k2⟩
    step with kind_eq as ⟨b, hb⟩
    rw [k1, k2] at hb
    split
    · rename_i b1
      split
      · rename_i s1
        step with one_shl as ⟨x, hx⟩
        rw [hp.bits] at hx
        split
        · step with IsRow.slots hi hp s hs as ⟨u, hu⟩
          step with one_shl as ⟨x', hx'⟩
          rw [hp.bits] at hx'
          split
          · rename_i h2
            have h1 : 1 ≤ s.val := by scalar_tac
            exact (WP.spec_ok _).2 (.inr ⟨_, rfl, h1, hp.fits hi ⟨(hb.1 b1).1, (hb.1 b1).2, h1, by scalar_tac⟩ hI⟩)
          · exact (WP.spec_ok _).2 (.inl ⟨rfl, next fun h => by have := h.2.2.2; scalar_tac⟩)
        · exact (WP.spec_ok _).2 (.inl ⟨rfl, next fun h => by have := h.2.2.2; scalar_tac⟩)
      · exact (WP.spec_ok _).2 (.inl ⟨rfl, next fun h => by have := h.2.2.1; scalar_tac⟩)
    · rename_i b1
      exact (WP.spec_ok _).2 (.inl ⟨rfl, next fun h => b1 (hb.2 ⟨h.1, h.2.1⟩)⟩)
  · intro it it' e hI
    unfold pins.pin_loop.body
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, some_row kind hs (by simpa [hl] using hI)⟩
theorem pins_columns_spec (p : pins.Pin) (slots : Usize) (h : p.opening.row_slot_bits.val ≤ 4) : pins.level1.Pin.columns p slots ⦃ c =>
    c.val = (slots.val + 2 ^ p.opening.row_slot_bits.val - 1) / 2 ^ p.opening.row_slot_bits.val ⦄ := by
  unfold pins.level1.Pin.columns
  step with one_shl as ⟨i, hi⟩
  step as ⟨c, hc⟩
  · rw [hi]; positivity
  · rw [hc, hi]
theorem sizes_all : ∀ dig : Bool, ∀ x ∈ (suiteOf dig).systems, (x.2.1, x.2.2.1) ∈ [(6, 5), (8, 6), (10, 7), (10, 6)] ∧
    (dig → (x.2.1, x.2.2.1) ∈ [(6, 5), (8, 6), (10, 7)]) ∧ mostWords x.2 + bitsOf (suiteOf dig) x.2 + 63 < 65535 := by
  decide +kernel
/-- The sizes of the systems. -/
theorem system_sizes {dig : Bool} {b : ℕ} {y : ℕ × ℕ × List Lv} (h : (suiteOf dig).systems.lookup b = some y) :
    (y.1, y.2.1) ∈ [(6, 5), (8, 6), (10, 7), (10, 6)] ∧ (dig → (y.1, y.2.1) ∈ [(6, 5), (8, 6), (10, 7)]) ∧
      mostWords y + bitsOf (suiteOf dig) y + 63 < 65535 := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  exact sizes_all dig (b, y) (by rw [e]; simp)

end Refine.Flat.Code
