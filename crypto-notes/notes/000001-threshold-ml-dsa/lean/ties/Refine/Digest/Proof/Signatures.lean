import Refine.Digest.Proof.Parts
import Refine.Mldsa.Proof.Encode
import Refine.Mldsa.Proof.Hash
import Refine.Mldsa.Proof.Ring
import Refine.Mldsa.Proof.Sample
import Refine.Mldsa.Proof.Verify
import Digest.Proof.Encoding
import Fips204.Proof.RoundTrips

/-! # Addresses and signatures -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP aggregate_digest _root_.Digest Fips204 Refine.Mldsa Rust

theorem address_spec (pk : Slice U8) :
    matrix.address pk ⦃ a => bytes a.val = (real.h (bytes pk.val) 64).take 8 ⦄ := by
  unfold matrix.address
  step as ⟨tr, htr⟩
  step*
  rw [← htr, ← bytes_take]
  congr 1
  refine List.ext_getElem (by simp) fun j h _ => ?_
  have : j < 8 := by simpa using h
  simp only [List.getElem_take]
  interval_cases j <;> simp [*]

theorem word_eq {w : ℕ} {z : ℤ} (hw : w < q) (h : (w : Fq) = (z : Fq)) : (w : ℤ) = z % 8380417 := by
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff'] at h
  simp only [q] at hw h; omega

/-- Pack, case by case. -/
theorem pack_eq (sig : Bytes) : pack real used sig =
    if sig.length = 3309 ∧ Fips204.norm (sigDecode ml65 sig).2.1 ≤ 524091 then
      (sigDecode ml65 sig).2.2.bind fun h => (sampleInBall ml65 real used (sig.take 48)).map
        (digitsOf (sigDecode ml65 sig).2.1 h)
    else none := by
  have e : (sig.length ≠ ml65.sigLen ∨ ¬ Fips204.norm (sigDecode ml65 sig).2.1 < ml65.gamma1 - ml65.beta) ↔
      ¬ (sig.length = 3309 ∧ Fips204.norm (sigDecode ml65 sig).2.1 ≤ 524091) := by
    rw [show ml65.sigLen = 3309 by decide +kernel, show ml65.gamma1 - ml65.beta = 524092 by decide +kernel]; omega
  have c (p : Params) (b : Bytes) : (sigDecode p b).1 = part b 0 (p.lambda / 4) := by rw [sigDecode_form]
  simp only [pack, e, ite_not, c]
  split
  · cases (sigDecode ml65 sig).2.2 with
    | none => rfl
    | some h => exact Option.map_eq_bind.symm
  · rfl

theorem pack_spec (sig : Slice U8) : digits.pack sig ⦃ r => r.map digits = pack real used (bytes sig.val) ⦄ := by
  rw [pack_eq]
  unfold digits.pack digits.SET digits.Z_MAX
  step as ⟨s, back, hs, hb⟩
  step as ⟨s1, back1, hs1, hb1⟩
  have l5 : s.val.length = 5 := by rw [hs]; rfl
  have l6 : s1.val.length = 6 := by rw [hs1]; rfl
  refine spec_bind (sig_decode_spec .MlDsa65 sig s s1 l5.ge l6.ge) ?_
  rintro ⟨b, z, h⟩ ⟨lz, lh, hiff, hthen⟩
  change (b = true ↔ _ = ml65.sigLen ∧ (sigDecode ml65 _).2.2.isSome) at hiff
  change b = true → AllRed z.val 5 ∧ vq z.val 5 = modq (sigDecode ml65 _).2.1 ∧
    some (v2 h.val 6) = (sigDecode ml65 _).2.2 at hthen
  rw [show ml65.sigLen = 3309 by decide +kernel] at hiff
  have zw := sigDecode_z_within (p := ml65) (.inr (.inl rfl)) (bytes sig.val)
  generalize (sigDecode ml65 (bytes sig.val)).2.1 = Z at *
  generalize (sigDecode ml65 (bytes sig.val)).2.2 = H at *
  rw [bytes_length]
  change (if b = true then _ else _) ⦃ _ ⦄
  split
  swap
  · refine (spec_ok _).2 ?_
    split_ifs with c
    · cases H with
      | none => rfl
      | some H => exact absurd (hiff.2 ⟨c.1, rfl⟩) ‹_›
    · rfl
  obtain ⟨zr, zq, rfl⟩ := hthen ‹_›
  have len := (hiff.1 ‹_›).1
  have ez : (back z).val = z.val := by rw [hb, Array.from_slice_val _ _ (by exact lz.trans l5)]
  have eh : (back1 h).val = h.val := by rw [hb1, Array.from_slice_val _ _ (by exact lh.trans l6)]
  step as ⟨s4, hs4⟩
  have e4 : s4.val = z.val := by rw [hs4, to_slice_val, ez]
  refine spec_bind (vector_norm_spec s4 5#usize (e4 ▸ zr)) fun n hn => ?_
  have cz : centre (modq Z) = Z := centre_modq Z fun i j => by
    have := zw i j
    rw [show ml65.gamma1 = 524288 from rfl] at this; omega
  change n.val = Fips204.norm (centre (vq s4.val 5)) at hn
  rw [e4, zq, cz] at hn
  split
  · exact (spec_ok _).2 (if_neg (by scalar_tac)).symm
  have small : Fips204.norm Z ≤ 524091 := by scalar_tac
  rw [if_pos ⟨len, small⟩, Option.bind_some]
  refine spec_bind (try_challenge_spec .MlDsa65 sig (le_trans (by decide) len.ge)) ?_
  rintro ⟨c, found⟩ ⟨cr, -, -, ciff, cq⟩
  change (found = true ↔ (sampleInBall ml65 real used ((bytes sig.val).take 48)).isSome) at ciff
  change ∀ x ∈ sampleInBall ml65 real used ((bytes sig.val).take 48), rq c = toRq x at cq
  change (if found = true then _ else _) ⦃ _ ⦄
  split
  · obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 (ciff.1 ‹_›)
    refine spec_bind (digits_of_eq (back z) (back1 h) c Z (v2 h.val 6) C (fun m u => ⟨?_, ?_⟩) (fun k u => ?_)
      fun u => ⟨?_, ball_small hC u⟩) fun x hx => (spec_ok _).2 (by rw [hC, Option.map_some, Option.map_some, hx])
    · refine word_eq (by rw [cell, ez]; exact zr.2 m m.isLt u u.isLt) ?_
      simpa only [cell, ez, vq, rq, modq, toRq, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map] using
        congrArg (·[m][u]) zq
    · exact (norm_lt Z (by decide)).1 (Nat.lt_succ_of_le small) m u
    · simp only [cell, eh, v2, r2, Fin.getElem_fin, Vector.getElem_ofFn]
    · refine word_eq (cr u u.isLt) ?_
      simpa only [rq, toRq, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map] using congrArg (·[u]) (cq C hC)
  · rw [Option.not_isSome_iff_eq_none.1 (mt ciff.2 ‹_›)]
    exact (spec_ok _).2 rfl

/-- Unpack, in the terms of the ring. -/
theorem unpack_eq (pk M : Bytes) (X : Digits) (A) (hA : expandA ml65 real used (pkDecode ml65 pk).1 = some A) :
    unpack real used pk M X = if weight (hint X) > 55 then [] else sigEncode ml65 (real.h (real.h (real.h pk 64 ++ M) 64 ++
      w1Encode ml65 (Vector.zipWith (Vector.zipWith (useHint ml65)) (hint X)
        (approximation ml65 A (response X) (challenge X) (pkDecode ml65 pk).2))) 48) (response X) (hint X) := by
  unfold unpack
  dsimp only
  rw [hA, ← approximation_eq (p := ml65)]
  rfl

theorem assemble_spec (key : mldsa.verify.PublicKey) (pk : Bytes) (M : Slice U8) (x : RustDigits)
    (hs : key.set = .MlDsa65) (hk : IsPublic key pk) (hx : InRange (digits x)) :
    digits.assemble key M x ⦃ r => (r.map fun s => bytes s.val).getD [] =
      unpack real used pk (bytes M.val) (digits x) ⦄ := by
  unfold digits.assemble digits.SET
  refine spec_bind (response_eq x hx) fun z ⟨zr, zq, zc, zw⟩ => ?_
  refine spec_bind (hint_eq x) fun h hh => ?_
  refine spec_bind (challenge_eq x) fun c ⟨cr, cq⟩ => ?_
  obtain ⟨set, a, t1, tr⟩ := key
  obtain rfl : set = .MlDsa65 := hs
  obtain ⟨A, hA, -⟩ : ∃ A ∈ expandA ml65 real used (pkDecode ml65 pk).1, IsMatrix a A := hk.2.1
  have cc : centre1 (rq c) = challenge (digits x) := by
    refine Vector.ext fun u hu => ?_
    simp only [cq, centre1, toRq, challenge, Vector.getElem_map, Vector.getElem_ofFn, ZMod.val_intCast, modpm, q]
    split_ifs <;> omega
  step as ⟨s, e⟩
  step as ⟨s1, e1⟩
  step as ⟨s2, back, e2, hb⟩
  have l2 : s2.val.length = 6 := by rw [e2]; rfl
  rw [← to_slice_val z, ← e] at zr zq zc
  rw [← to_slice_val h, ← e1] at hh
  have l1 : 6 ≤ s1.val.length := by rw [e1]; simp
  refine spec_bind (recompute_for_spec ⟨.MlDsa65, a, t1, tr⟩ A c s s1 s2 hk hA cr zr l1 l2.ge) fun w ⟨wr, ws, wi⟩ => ?_
  step as ⟨mu, hmu⟩
  step as ⟨s4, e4⟩
  have e4 : s4.val = w.val := by rw [e4, to_slice_val, hb, Array.from_slice_val _ _ (by exact ws.1.trans l2)]
  refine spec_bind (commitment_hash_spec .MlDsa65 mu s4 (e4 ▸ wr)) fun ct hct => ?_
  step as ⟨s5, e5⟩
  step as ⟨s6, e6⟩
  step as ⟨s7, e7⟩
  step as ⟨s8, back1, e8, hb1⟩
  rw [← e] at e6; rw [← e1] at e7
  subst s6 s7
  have l8 : s8.val.length = 3309 := by rw [e8, Array.repeat_val, List.length_replicate]; rfl
  refine spec_bind (sig_encode_spec .MlDsa65 s5 s s1 s8 zr (zc ▸ zw) l1) ?_
  rintro ⟨b, y⟩ ⟨hiff, -, hthen⟩
  change (b = true ↔ _ = ml65.sigLen ∧ 48 ≤ _ ∧ weight (v2 s1.val 6) ≤ 55) at hiff
  change b = true → bytes y.val = sigEncode ml65 ((bytes s5.val).take 48) (centre (vq s.val 5)) (v2 s1.val 6) at hthen
  change vi w.val 6 = Vector.zipWith (Vector.zipWith (useHint ml65)) (v2 s1.val 6)
    (approximation ml65 A (centre (vq s.val 5)) (centre1 (rq c)) (pkDecode ml65 pk).2) at wi
  change bytes ct.val = real.h (bytes mu.val ++ w1Encode ml65 (vi s4.val 6)) 48 ++ _ at hct
  rw [zc, hh] at hthen wi
  rw [cc] at wi
  rw [e5, to_slice_val, hct, List.take_left' (by simp [Xof.h]), e4, wi, hmu,
    show bytes tr.val = real.h pk 64 from hk.2.2.2.2] at hthen
  rw [hh, l8, e5] at hiff
  rw [unpack_eq pk _ _ A hA]
  change (if b = true then _ else _) ⦃ _ ⦄
  split
  · have := hthen ‹_›
    rw [if_neg (Nat.not_lt.2 (hiff.1 ‹_›).2.2)]
    refine (spec_ok _).2 ?_
    have ly : y.val.length = 3309 := by
      rw [← bytes_length, this]
      exact (roundTrips_hold ml65 (.inr (.inl rfl))).2.2 _ _ _ (by simp [Xof.h]) zw (hiff.1 ‹_›).2.2 |>.1
    rw [Option.map_some, Option.getD_some, hb1, Array.from_slice_val _ _ (by exact ly), this]
  · rw [if_pos (Nat.not_le.1 fun c => ‹¬ b = true› (hiff.2 ⟨by decide +kernel, by simp, c⟩))]
    exact (spec_ok _).2 rfl

theorem signatures : Signatures := by
  refine ⟨address_spec, in_range_spec, pack_spec, fun pk M x h => ?_, fun pk M x hl hx => ?_⟩
  · unfold digits.unpack digits.SET
    step as ⟨b, hb⟩
    split
    · step as ⟨o, ho, _⟩
      cases o with
      | none => exact (spec_ok _).2 rfl
      | some key => exact absurd ⟨(ho.1 rfl).1, hb.1 ‹_›⟩ h
    · exact (spec_ok _).2 rfl
  · unfold digits.unpack digits.SET
    step as ⟨b, hb⟩
    rw [if_pos (hb.2 hx)]
    step as ⟨o, ho, hkey⟩
    cases o with
    | some key => exact assemble_spec key _ M x (hkey key rfl).1 (hkey key rfl).2 hx
    | none =>
      have : expandA ml65 real used (pkDecode ml65 (bytes pk.val)).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun c => nomatch ho.2 ⟨hl, c⟩
      refine (spec_ok _).2 ?_
      unfold unpack
      dsimp only
      rw [this]
      rfl

end Refine.Digest
