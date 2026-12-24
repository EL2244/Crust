import Refine.MoulinMajorityFull.Main.BaseWitnessSpec
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.FieldFq
import Refine.MoulinMajorityFull.Proof.FipsEntry
import Refine.MoulinMajorityFull.Proof.SpongeFour
import Refine.MoulinMajorityFull.Proof.SpongeKnownAll
import Refine.MoulinMajorityFull.Proof.SpongeWitness
import Refine.MoulinMajorityFull.Proof.StreamDraws
/-! # The witnesses on hash.rs -/
open Common Moulin.Engine MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Base
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_majority_full Refine.MoulinMajorityFull.Keccak Refine.MoulinMajorityFull.Code

def short {α : Type} (l : List α) (h : l.length < 2 ^ 16 := by simp) : Slice α := .from l (by have := Code.usize_big; omega)
@[simp] theorem short_val {α : Type} (l : List α) (h) : (short l h).val = l := Slice.from_val ..

theorem names_met : NamesMet := fun s h => ⟨_, spells_short s h, by simp only [Named, shortStr, Slice.from_val, List.length_map]; omega⟩
theorem formed_met : FormedMet := fun X => by
  obtain ⟨s, es, f, e⟩ := spec_imp_exists (shake_code 136#usize rate136 (short []))
  have a : s.sponge.at.val = 136 := congrArg (·.sponge.place) e
  obtain ⟨g, eg, fg, -⟩ := spec_imp_exists ((lanes_hold (standardExt X)).1 (short [s]) (by simp) (by simpa using ⟨f, a⟩)
    fun _ => standard_shake256 _ _)
  exact ⟨_, s, short [s], g, short_val .., es, f, a, short_val .., eg, fg⟩
theorem values_met : Answers ∧ LongMet ∧ FullMet :=
  ⟨⟨Known.sha3_empty, Known.shake128_empty, Known.shake256_empty, Known.cshake_sample, Known.kmac_sample⟩, fun r s _ e => Tables.entryBytes_injective e ▸ Known.long_zero r s,
    Known.full_zero, by unfold Fips.Full; decide +kernel⟩
theorem attempts_met : SampleSizeMet := ⟨.inl (by decide +kernel), .inr (by decide +kernel)⟩

theorem nth_const (b : Fin 256) {i : ℕ} (h : i < 2 ^ 25) : nth (fun _ => b : MoulinMajority.Stream) i = b := by rw [nth, dif_pos h]
theorem spent_met : SpentMet := by
  refine ⟨fun m count hm => ?_, fun u => ?_⟩
  · have z (a w : ℕ) : integer (Stream.read 0 a w) = 0 := by
      rw [show Stream.read 0 a w = Xof.first 0 w from List.map_congr_left fun i _ => by
        rw [nth]; split <;> rfl, integer_first]
      simp [lead]
    unfold Stream.Unspent' Stream.keptIn'
    dsimp only
    rw [List.filter_eq_self.2 (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; simpa [z] using hm), List.length_map,
      List.length_range]
    omega
  · have h : Xof.Reads (fun _ => 255) (fun _ => 255) 0 := fun i hi => (nth_const _ hi).symm
    unfold Stream.Unspent' at u
    rw [← h.kept (bits := 23) (w := 3) (by decide +kernel) rfl (by decide), kept_none fun j _ => by
      simp [Xof.word, Xof.past, lead, Finset.sum_range_succ, q]] at u
    exact absurd u (by decide)

def fives : Xof := fun i => if i < 3 then 255 else if i = 3 then 5 else 0
theorem fives_reads : fives.Reads five 0 := fun i hi => by rw [Nat.zero_add] at hi ⊢; rw [nth, dif_pos hi]; rfl
theorem five_unspent : five.Unspent' q 0 1 := by
  unfold Stream.Unspent'
  rw [← fives_reads.kept (bits := 23) (w := 3) (by decide +kernel) rfl (by decide)]
  exact (show 1 ≤ (fives.kept q 23 3 2).length by decide +kernel).trans (kept_prefix (by decide)).length_le
theorem five_head : (five.kept q 0).headD 0 = (5, 1) := by
  obtain ⟨e, -, h⟩ := fives_reads.head (bits := 23) (w := 3) (by decide +kernel) rfl (by decide) five_unspent
  rw [h, (Nat.find_eq_iff e).2 ⟨(by decide +kernel : fives.word 23 3 1 < q), by decide +kernel⟩]
  decide +kernel
theorem five_draw : five.draw q 0 = 5 := by
  have := five_head
  rw [draw_getD]
  generalize five.kept q 0 = l at this ⊢
  cases l <;> simp_all
theorem draws_met : DrawsMet := fun X => by
  have o : Opens (hash.opened 136#usize fives) five := ⟨_, rfl, fives_reads⟩
  obtain ⟨⟨x, s'⟩, e, h1, h2⟩ := spec_imp_exists (draw_spec 3#usize o.at 8380417#u64 23#u32 (by decide +kernel) rfl (by decide) five_unspent)
  rw [show (8380417#u64).val = q from rfl, five_head] at h1 h2
  obtain rfl : x = 5#u64 := UScalar.eq_of_val_eq h1
  obtain ⟨r, er, l, g, v⟩ := spec_imp_exists (draws_into_spec fqLaws (.inl (by decide +kernel)) ⟨short [hash.opened 136#usize fives]⟩
    1#usize (short [0#u32]) (short [0#usize]) (short [false]) (fun _ => five) (by simp) (by decide)
    (fun l hl => by obtain rfl : l = 0 := by simpa using hl
                    exact o)
    (fun _ _ => five_unspent) (by simp [FqOk]) (by simp) (by simp) (by simp))
  refine ⟨_, s', o, five_unspent, e, h2, _, _, _, _, r, ?_, ?_, ?_, ?_, er, ?_⟩
  iterate 4 simp
  obtain ⟨y, ey⟩ := List.length_eq_one_iff.1 l
  have v0 := v 0 (by simp)
  have g0 := g y (by simp [ey])
  simp [ey, drawnAt, five_draw, fqOf] at v0
  rw [ey]
  refine congrArg (· :: []) (UScalar.eq_of_val_eq ?_)
  rw [← ZMod.val_cast_of_lt g0, v0]
  decide +kernel

theorem decodes_some {P y r p} (h : Decodes P y r) (hp : ShortParts p) (e : encode p = y) (c : P p) : ∃ v, r = some v ∧ Parts y v.val p := by
  cases r with
  | none => exact absurd e (h p hp c)
  | some v => obtain ⟨p', a, b, -, d⟩ := h; exact ⟨v, rfl, encode_inj b hp (d.trans e.symm) ▸ a⟩
theorem decodes_none {P y r p} (h : Decodes P y r) (hp : ShortParts p) (e : encode p = y) (c : ¬ P p) : r = none := by
  cases r with
  | none => rfl
  | some v => obtain ⟨p', -, b, c', d⟩ := h; exact absurd (encode_inj b hp (d.trans e.symm) ▸ c') c
theorem not_least (p : List Bytes) (hp : ShortParts p) : encode p ≠ [2, 0, 8, 7] := fun e => by
  cases p with
  | nil => cases e
  | cons s p =>
    have d := digits_le (x := 8 * s.length) (by have := (short_cons.1 hp).1; omega)
    have k := highFirst_digits (8 * s.length)
    rw [encode_cons, one, leftEncode_cons, List.cons_append, List.cons_append, List.cons.injEq, List.append_assoc] at e
    have two : digits (8 * s.length) = 2 := by have := congrArg Fin.val e.1; simp only [Fin.val_ofNat] at this; omega
    rw [(List.append_inj (s₂ := [0, 8]) (t₂ := [7]) e.2 (by simp [two])).1] at k
    rw [← k] at two
    exact absurd two (by decide)
theorem spans_met : SpansMet := by
  have hp : ShortParts [[7], []] := by simp [ShortParts]
  have e : encode [[7], []] = bytes (short [1#u8, 8#u8, 7#u8, 1#u8, 0#u8]).val := by rw [short_val]; decide +kernel
  have big := Code.usize_big
  have yes {f : Result _} {P} (h : f ⦃ r => Decodes P (bytes (short [1#u8, 8#u8, 7#u8, 1#u8, 0#u8]).val) r ⦄) (c : P [[7], []]) :
      ∃ v, f = ok (some v) ∧ Parts (bytes (short [1#u8, 8#u8, 7#u8, 1#u8, 0#u8]).val) v.val [[7], []] := by
    obtain ⟨r, er, h⟩ := spec_imp_exists h
    obtain ⟨v, rfl, h'⟩ := decodes_some h hp e c
    exact ⟨v, er, h'⟩
  have no {f : Result _} {P} (h : f ⦃ r => Decodes P (bytes (short [1#u8, 8#u8, 7#u8, 1#u8, 0#u8]).val) r ⦄) (c : ¬ P [[7], []]) :
      f = ok none := by
    obtain ⟨r, er, h⟩ := spec_imp_exists h
    rw [er, decodes_none h hp e c]
  refine ⟨short [1#u8, 8#u8, 7#u8, 1#u8, 0#u8], short [2#u8, 0#u8, 8#u8, 7#u8], short [1#usize, 0#usize], short [0#usize, 1#usize],
    by rw [short_val]; rfl, by rw [short_val]; rfl, by rw [short_val]; rfl, by rw [short_val]; rfl, ?_, ?_⟩ <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨yes (spans_spec _ _) rfl, yes (spans_most_spec _ _) (by decide),
      yes (spans_as_spec _ _ (by simp [nats]) (by rw [short_val]; exact (show Code.total [1, 0] = 5 by decide +kernel).le.trans (by omega)))
        (by rw [short_val]; rfl)⟩
  · refine ⟨no (spans_spec _ _) (by decide), no (spans_most_spec _ _) (by decide),
      no (spans_as_spec _ _ (by simp [nats]) (by rw [short_val]; exact (show Code.total [0, 1] = 5 by decide +kernel).le.trans (by omega)))
        (by rw [short_val]; decide), ?_⟩
    obtain ⟨r, er, h⟩ := spec_imp_exists (spans_most_spec (short [2#u8, 0#u8, 8#u8, 7#u8]) 3#usize)
    cases r with
    | none => exact er
    | some v => obtain ⟨p, -, b, -, d⟩ := h; rw [short_val] at d; exact absurd d (not_least p b)
end Refine.MoulinMajorityFull.Base
