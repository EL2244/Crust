import Refine.Chain.Proof.Bytes
import Consensus.Proof.Bytes
import Rust.Std.Spec
/-! # Headers, epochs and links -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Log Call Reason Allowed Accepted Link ascii
  be faults quorum digest message Passes Evidence Conflict Follows IsLast epochOf)

private theorem bytes_replicate_zero (n : ℕ) : Rust.bytes (List.replicate n 0#u8) = List.replicate n 0 := by
  simp only [Rust.bytes, List.map_replicate]
  congr 1

/-- A digest is all zeros exactly when its array is NONE. -/
private theorem dig_eq_zero (a : Array Std.U8 48#usize) : dig a = List.Vector.replicate 48 0 ↔ a.val = (NONE).val := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    simp only [dig, List.Vector.replicate] at h1
    rw [← bytes_replicate_zero] at h1
    have := Rust.bytes_injective h1
    simpa [NONE] using this
  · intro h
    apply Subtype.ext
    simp only [dig, List.Vector.replicate, h, NONE]
    simpa using bytes_replicate_zero 48

/-- Two digests are equal exactly when their arrays are. -/
private theorem dig_inj {a b : Array Std.U8 48#usize} : dig a = dig b ↔ a.val = b.val := by
  constructor
  · intro h
    exact Rust.bytes_injective (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (by simp [dig, h])

private theorem DIGEST_eq : DIGEST = 48#usize := by unfold DIGEST; rfl

@[step] private theorem HEADER_spec : header.HEADER ⦃ r => r.val = 200 ⦄ := by
  unfold header.HEADER
  rw [DIGEST_eq]
  step*

private theorem take_drop_step {α : Type} (l : List α) (a n : ℕ) : (l.drop a).take n ++ l.drop (a + n) = l.drop a := by
  rw [← List.drop_drop, List.take_append_drop]

/-- A list of 200 bytes in the five pieces of a header. -/
private theorem split_header {α : Type} (l : List α) (h : l.length = 200) :
    l = l.take 8 ++ (l.drop 8).take 48 ++ (l.drop 56).take 48 ++ (l.drop 104).take 48 ++ (l.drop 152).take 48 := by
  have e5 : (l.drop 152).take 48 = l.drop (152 + 0) := by
    rw [List.take_of_length_le (by simp [h])]
  rw [e5]
  simp only [List.append_assoc]
  rw [take_drop_step l 104 48, take_drop_step l 56 48, take_drop_step l 8 48, List.take_append_drop]

private theorem U64_MAX_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX]; rfl

variable {S : Suite} [Ext]

@[step] theorem header_encode_spec (h : header.Header) :
    header.Header.encode h ⦃ y => Rust.bytes y.val = (toHeader h).input ⦄ := by
  have := Rust.usize_big
  unfold header.Header.encode
  step with put_u64_spec as ⟨o, ho⟩
  have hl : o.val.length = 8 := by
    have := congrArg List.length ho
    simpa [_root_.Consensus.length_be] using this
  step*
  simp only [y_post, out3_post, out2_post, out1_post, s_post, s1_post, s2_post, s3_post, Rust.bytes_append, ho,
    toHeader, _root_.Consensus.Header.input, dig, num, Rust.to_slice_val]
  simp [alloc.vec.Vec.new]

@[step] theorem header_decode_spec (input : Slice Std.U8) :
    header.Header.decode input ⦃ r => (r.isSome ↔ input.val.length = 200) ∧ ∀ h ∈ r, (toHeader h).input = Rust.bytes input.val ⦄ := by
  unfold header.Header.decode
  simp only [DIGEST_eq]
  step with HEADER_spec as ⟨i1, hi1⟩
  have hl' : input.length = input.val.length := rfl
  split
  · rename_i hne
    simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq,
      IsEmpty.forall_iff, implies_true, and_true]
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val] at hne
    omega
  · rename_i hne
    have hlen : input.val.length = 200 := by
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, not_not] at hne
      omega
    step*
    refine ⟨by simp [hlen], ?_⟩
    intro h hh
    simp only [Option.mem_def, Option.some.injEq] at hh
    subst hh
    simp only [i7_post, i6_post, i5_post, i4_post, i3_post] at a1_post a2_post a3_post
    simp only [toHeader, _root_.Consensus.Header.input, num, dig, i2_post, a_post, a1_post, a2_post, a3_post,
      List.drop_zero, ← Rust.bytes_append]
    congr 1
    exact (split_header input.val hlen).symm

@[step] theorem header_digest_spec (hA : Agrees S) (h : header.Header) :
    header.Header.digest h ⦃ d => dig d = digest S (toHeader h) ⦄ := by
  unfold header.Header.digest
  step with header_encode_spec as ⟨y, hy⟩
  have hh := hA.header (alloc.vec.Vec.deref y)
  step with hh as ⟨d, hd⟩
  rw [hd, Rust.deref_val, hy]
  rfl

@[step] theorem is_turn_spec (h : header.Header) : header.Header.is_turn h ⦃ b => b = true ↔ (toHeader h).IsTurn ⦄ := by
  unfold header.Header.is_turn
  step*
  simp only [toHeader, _root_.Consensus.Header.IsTurn, ne_eq, dig_eq_zero, decide_eq_true_eq]
  simp_all

@[step] theorem epoch_spec (L x : Std.U64) (hL : 1 ≤ L.val) : header.epoch L x ⦃ e => e.val = epochOf L.val x.val ⦄ := by
  unfold header.epoch
  step*
  simp_all [epochOf]

@[step] theorem is_last_spec (L x : Std.U64) (hL : 1 ≤ L.val) : header.is_last L x ⦃ b => b = true ↔ IsLast L.val x.val ⦄ := by
  unfold header.is_last
  step*
  simp only [IsLast, decide_eq_true_eq, UScalar.eq_equiv, i_post, i1_post]

@[step] theorem domain_after_spec (hA : Agrees S) (y : header.Header) : header.domain_after y ⦃ d =>
    dig d = if (toHeader y).IsTurn then digest S (toHeader y) else (toHeader y).domain ⦄ := by
  unfold header.domain_after
  step with is_turn_spec as ⟨b, hb⟩
  split
  · rename_i hbt
    rw [if_pos (hb.1 hbt)]
    exact header_digest_spec hA y
  · rename_i hbt
    rw [if_neg (fun h => hbt (hb.2 h))]
    simp [toHeader]

private theorem follows_core (hA : Agrees S) (L : Std.U64) (y x : header.Header) : header.follows L y x ⦃ b =>
    b = true ↔ 2 ≤ L.val ∧ Follows S L.val (toHeader y) (toHeader x) ∧
      (toHeader x).domain = if (toHeader y).IsTurn then digest S (toHeader y) else (toHeader y).domain ⦄ := by
  have hx := x.height.hBounds
  have hy := y.height.hBounds
  have hxh : ((toHeader x).height : ℕ) = x.height.val := rfl
  have hyh : ((toHeader y).height : ℕ) = y.height.val := rfl
  unfold header.follows
  split
  case isFalse hL =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro h; simp only [ge_iff_le, UScalar.le_equiv] at hL; scalar_tac
  case isTrue hL =>
  simp only [ge_iff_le, UScalar.le_equiv] at hL
  have hL2 : 2 ≤ L.val := by simpa using hL
  split
  case isFalse hm =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and, Follows]
    intro _ h
    simp only [UScalar.lt_equiv, U64_MAX_val, not_lt] at hm
    simp only [UScalarTy.numBits] at hx hy
    omega
  case isTrue hm =>
  simp only [UScalar.lt_equiv, U64_MAX_val] at hm
  step as ⟨i, hi⟩
  split
  case isFalse hxi =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and, Follows]
    intro _ h
    simp only [UScalar.eq_equiv] at hxi
    omega
  case isTrue hxi =>
  simp only [UScalar.eq_equiv] at hxi
  have hh : ((toHeader x).height : ℕ) = (toHeader y).height + 1 := by omega
  have hh2 : ((toHeader y).height : ℕ) + 1 = x.height.val := by omega
  step as ⟨s, hs⟩
  step with header_digest_spec hA y as ⟨a, ha⟩
  step as ⟨s1, hs1⟩
  step with same_spec as ⟨b, hb⟩
  have hb' : b = true ↔ (toHeader x).parent = digest S (toHeader y) := by
    rw [hb, hs, hs1, Rust.to_slice_val, Rust.to_slice_val, ← ha, ← dig_inj]; rfl
  split
  case isFalse hbf =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and, Follows]
    intro _ h
    exact absurd (hb'.2 h.2.1) hbf
  case isTrue hbt =>
  step as ⟨s2, hs2⟩
  step with domain_after_spec hA y as ⟨a1, ha1⟩
  step as ⟨s3, hs3⟩
  step with same_spec as ⟨b1, hb1⟩
  have hb1' : b1 = true ↔ (toHeader x).domain =
      if (toHeader y).IsTurn then digest S (toHeader y) else (toHeader y).domain := by
    rw [hb1, hs2, hs3, Rust.to_slice_val, Rust.to_slice_val, ← ha1, ← dig_inj]; rfl
  split
  case isFalse hbf =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro _ _ h
    exact absurd (hb1'.2 h) hbf
  case isTrue hbt1 =>
  step with is_turn_spec as ⟨b2, hb2⟩
  split
  case isTrue hbt2 =>
    apply spec_mono (is_last_spec L x.height (by omega))
    intro r hr
    rw [hr]
    simp only [Follows, hh, hb'.1 hbt, hb1'.1 hbt1, hL2, true_and, and_true, hh2]
    exact ⟨fun h _ => h, fun h => h (hb2.1 hbt2)⟩
  case isFalse hbf2 =>
    simp only [WP.spec_ok, true_iff, Follows, hh, hb'.1 hbt, hb1'.1 hbt1, hL2, true_and, and_true]
    intro h
    exact absurd (hb2.2 h) hbf2

@[step] theorem follows_spec (hA : Agrees S) (L : Std.U64) (y x : header.Header) : header.follows L y x ⦃ b =>
    (b = true ↔ 2 ≤ L.val ∧ Follows S L.val (toHeader y) (toHeader x) ∧
      (toHeader x).domain = if (toHeader y).IsTurn then digest S (toHeader y) else (toHeader y).domain) ∧
    ∀ G : Setting, G.toSuite = S → G.length = L.val → 2 ≤ L.val →
      (b = true ∧ G.valid (toHeader y) (toHeader x) ↔ Link G (toHeader y) (toHeader x)) ⦄ := by
  apply spec_mono (follows_core hA L y x)
  intro b hb
  refine ⟨hb, ?_⟩
  intro G hG hGL hL2
  subst hG
  rw [hb]
  simp only [Link, hGL]
  constructor
  · rintro ⟨⟨_, hf, hd⟩, hv⟩
    exact ⟨hf, hv, hd⟩
  · rintro ⟨hf, hv, hd⟩
    exact ⟨⟨hL2, hf, hd⟩, hv⟩

@[step] theorem label_body_spec (hA : Agrees S) (l : Array Std.U8 64#usize) (rest : Array Std.U8 48#usize) :
    label.body l rest ⦃ d => dig d = S.hash (ascii "simplex-lists/data") (0 :: Rust.bytes l.val ++ (dig rest).1) ⦄ := by
  have := Rust.usize_big
  unfold label.body
  step as ⟨o, ho⟩
  step as ⟨s, hs⟩
  step with Rust.extend_spec o s (by simp [ho, hs]; omega) as ⟨o1, ho1⟩
  step as ⟨s1, hs1⟩
  step with Rust.extend_spec o1 s1 (by simp [ho1, ho, hs, hs1]; omega) as ⟨o2, ho2⟩
  apply spec_mono (hA.data o2.deref)
  intro d hd
  have tag : Rust.byte label.TAG = 0 := by unfold label.TAG; rfl
  rw [hd, Rust.deref_val, ho2, ho1, ho, hs, hs1]
  simp [dig, tag]

theorem headers (hA : Agrees S) : Headers S :=
  ⟨header_encode_spec, header_decode_spec, header_digest_spec hA, by unfold label.LABEL; rfl, label_body_spec hA,
    is_turn_spec, epoch_spec, is_last_spec, domain_after_spec hA, follows_spec hA⟩

end Refine.Chain
