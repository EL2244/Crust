import LowerBounds.Rounds.Statement.Verifier
import Fips204.Proof.Forms
/-! The verifier of FIPS 204 reads the message through one hash input alone. -/
namespace LowerBounds.Rounds
open Common Fips204
variable (p : Params) (X : Xof) (b : Bound)

/-- Algorithm 8 accepts exactly when the lengths fit, the commitment can be recomputed, `z` is short, and the hash of
`μ` with the commitment is the signature's hash value. -/
theorem verifyMu_iff (pk mu sig : Bytes) : verifyMu p X b pk mu sig = some true ↔
    pk.length = p.pkLen ∧ sig.length = p.sigLen ∧ norm (sigDecode p sig).2.1 < p.gamma1 - p.beta ∧
      ∃ w, commitmentOf p X b pk sig = some w ∧ (sigDecode p sig).1 = X.h (mu ++ w) (p.lambda / 4) := by
  unfold verifyMu commitmentOf
  by_cases hl : pk.length ≠ p.pkLen ∨ sig.length ≠ p.sigLen
  · simp only [hl, if_true]
    constructor
    · intro h; simp at h
    · rintro ⟨h1, h2, -⟩; rcases hl with h | h <;> contradiction
  · have h1 : pk.length = p.pkLen := by by_contra h; exact hl (Or.inl h)
    have h2 : sig.length = p.sigLen := by by_contra h; exact hl (Or.inr h)
    simp only [hl, if_false]
    generalize pkDecode p pk = k
    generalize sigDecode p sig = s
    obtain ⟨rho, t1⟩ := k
    obtain ⟨ct, z, h⟩ := s
    cases h with
    | none => simp
    | some h =>
      cases hA : expandA p X b rho with
      | none => simp
      | some A =>
        cases hc : sampleInBall p X b ct with
        | none => simp
        | some c => simp [h1, h2]

theorem h_length (x : Bytes) (n : ℕ) : (X.h x n).length = n := by simp [Xof.h]

/-- Replacing the hash value leaves the response and the hint as they are. -/
theorem sigDecode_replace (ct sig : Bytes) (hc : ct.length = p.lambda / 4) :
    sigDecode p (ct ++ sig.drop (p.lambda / 4)) = (ct, (sigDecode p sig).2) := by
  have e : ∀ i n, part (ct ++ sig.drop (p.lambda / 4)) (p.lambda / 4 + i) n = part sig (p.lambda / 4 + i) n := by
    intro i n
    unfold part
    rw [← hc, List.drop_append, List.drop_drop, List.drop_of_length_le (by omega)]
    simp [hc]
  simp only [sigDecode, e, Prod.mk.injEq, and_true]
  simp [part, ← hc]

theorem verify_iff (pk M sig ctx : Bytes) : verify p X b pk M sig ctx = some (some true) ↔
    ctx.length ≤ 255 ∧ verifyMu p X b pk (digestOf X pk M ctx) sig = some true := by
  unfold verify verifyInternal digestOf
  by_cases h : ctx.length > 255
  · simp [h]
  · simp only [h, if_false]
    generalize verifyMu p X b pk _ sig = r
    cases r <;> simp
    omega

theorem ct_eq (sig : Bytes) : (sigDecode p sig).1 = sig.take (p.lambda / 4) := by simp [sigDecode, part]

theorem has_point_proof : HasPoint := by
  intro p X b pk M ctx sig h
  obtain ⟨-, -, -, w, hw, hc⟩ := (verifyMu_iff p X b _ _ _).1 ((verify_iff p X b _ _ _ _).1 h).2
  exact ⟨w, hw, ct_eq p sig ▸ hc⟩

theorem transfer_proof : Transfer := by
  intro p X b pk M ctx M' ctx' sig w hctx h hw ct' hc
  obtain ⟨h1, h2, hz, -⟩ := (verifyMu_iff p X b _ _ _).1 ((verify_iff p X b _ _ _ _).1 h).2
  have hs : p.lambda / 4 ≤ sig.length := by rw [h2]; unfold Params.sigLen; omega
  have hd := sigDecode_replace p ct' sig (h_length X _ _)
  refine (verify_iff p X b _ _ _ _).2 ⟨hctx, (verifyMu_iff p X b _ _ _).2 ⟨h1, ?_, ?_, w, ?_, ?_⟩⟩
  · rw [List.length_append, h_length, List.length_drop]; omega
  · rw [hd]; exact hz
  · rw [← hw]
    unfold commitmentOf
    rw [hd]
    simp only [hc, ← ct_eq]
  · rw [hd]

theorem stock_commit (pk ct rest w : Bytes) (hc : ct.length = p.lambda / 4) :
    (stock p X b pk).commit (sampleInBall p X b ct) rest = some w ↔
      pk.length = p.pkLen ∧ (ct ++ rest).length = p.sigLen ∧ norm (sigDecode p (ct ++ rest)).2.1 < p.gamma1 - p.beta ∧
        commitmentOf p X b pk (ct ++ rest) = some w := by
  have d1 := sigDecode_replace p (List.replicate (p.lambda / 4) 0) (ct ++ rest) (by simp)
  have d2 := sigDecode_replace p ct (ct ++ rest) hc
  rw [List.drop_left' hc] at d1 d2
  unfold stock commitmentOf
  simp only [d1, List.length_append, hc]
  rw [d2]
  by_cases h1 : pk.length = p.pkLen <;> by_cases h2 : p.lambda / 4 + rest.length = p.sigLen <;>
    by_cases h3 : norm (sigDecode p (ct ++ rest)).2.1 < p.gamma1 - p.beta <;> simp [h1, h2, h3]

theorem has_format_proof : HasFormat := by
  intro p X b pk mu ct rest hc
  have e : (sigDecode p (ct ++ rest)).1 = ct := by rw [ct_eq, List.take_left' hc]
  rw [verifyMu_iff, e]
  constructor
  · rintro ⟨h1, h2, h3, w, h4, h5⟩
    refine ⟨w, rest, congrArg (fun y => some (y, rest)) h5, ?_⟩
    change (stock p X b pk).commit (sampleInBall p X b (X.h (mu ++ w) _)) rest = _
    rw [← h5]
    exact (stock_commit p X b pk ct rest w hc).2 ⟨h1, h2, h3, h4⟩
  · rintro ⟨w, z, h1, h2⟩
    obtain ⟨h3, rfl⟩ : ct = X.h (mu ++ w) (p.lambda / 4) ∧ rest = z := Prod.mk.inj (Option.some.inj h1)
    change (stock p X b pk).commit (sampleInBall p X b (X.h (mu ++ w) _)) rest = _ at h2
    rw [← h3] at h2
    obtain ⟨a, b', c, d⟩ := (stock_commit p X b pk ct rest w hc).1 h2
    exact ⟨a, b', c, w, d, h3⟩

theorem w1Encode_length (w1 : Vector R p.k) : (w1Encode p w1).length = w1Len p := by
  have one : ∀ (w : R) (y : ℕ), (simpleBitPack w y).length = (256 * bitlen y + 7) / 8 := fun w y => by
    have : (w.toList.map fun x : ℤ => (integerToBits x.toNat (bitlen y)).length) = w.toList.map fun _ => bitlen y :=
      List.map_congr_left fun x _ => by rw [integerToBits, List.length_map, List.length_range]
    rw [simpleBitPack, bitsToBytes, List.length_map, List.length_range, List.length_flatMap, this, List.map_const',
      List.sum_replicate, Vector.length_toList, smul_eq_mul]
  simp [w1Encode, w1Len, List.length_flatMap, one]

theorem stock_length {pk rest w : Bytes} {c : Option R} (h : (stock p X b pk).commit c rest = some w) :
    w.length = w1Len p := by
  unfold stock at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  split_ifs at h
  · simp at h
  · simp at h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, -, _, -, _, -, rfl⟩ := h
    exact w1Encode_length p _
  · simp at h

theorem patch_row (H : Str 64 → Str (w1Len p) → Str (p.lambda / 4)) (mu : Str 64) (w : Str (w1Len p)) :
    (patch p X H).h (mu.1 ++ w.1) (p.lambda / 4) = (H mu w).1 := by
  have hl : (mu.1 ++ w.1).length = 64 + w1Len p := by rw [List.length_append, mu.2, w.2]
  have e1 : (⟨(mu.1 ++ w.1).take 64, by simp⟩ : Str 64) = mu := Subtype.ext (List.take_left' mu.2)
  have e2 : (⟨(mu.1 ++ w.1).drop 64, by simp⟩ : Str (w1Len p)) = w := Subtype.ext (List.drop_left' mu.2)
  refine List.ext_getElem (by rw [h_length, (H mu w).2]) fun i h1 h2 => ?_
  simp only [Xof.h, patch, List.getElem_ofFn, dif_pos hl, e1, e2]
  exact List.getD_eq_getElem _ _ h2

theorem has_finite_format_proof : HasFiniteFormat := by
  intro p X b pk rest H mu ct hne
  have ball : ∀ y : Str (p.lambda / 4), sampleInBall p (patch p X H) b y.1 = sampleInBall p X b y.1 := fun y => by
    have : ∀ n, (patch p X H).h y.1 n = X.h y.1 n := fun n => by
      simp only [Xof.h, patch, dif_neg (show ¬y.1.length = 64 + w1Len p by rw [y.2]; exact hne)]
    unfold sampleInBall; simp only [this]
  rw [has_format_proof p (patch p X H) b pk mu.1 ct.1 rest ct.2]
  constructor
  · rintro ⟨w, z, h1, h2⟩
    have hw := stock_length p _ b h2
    obtain ⟨h3, rfl⟩ : ct.1 = (patch p X H).h (mu.1 ++ w) (p.lambda / 4) ∧ rest = z := Prod.mk.inj (Option.some.inj h1)
    have h4 : ct = H mu ⟨w, hw⟩ := Subtype.ext (h3.trans (patch_row p X H mu ⟨w, hw⟩))
    change (stock p X b pk).commit (sampleInBall p (patch p X H) b ((patch p X H).h (mu.1 ++ w) _)) rest = _ at h2
    rw [← h3, ball] at h2
    refine ⟨⟨w, hw⟩, rest, by rw [← h4], ?_⟩
    change ((stock p X b pk).commit (sampleInBall p X b (H mu ⟨w, hw⟩).1) rest).bind _ = _
    rw [← h4, h2, Option.bind_some, dif_pos hw]
  · rintro ⟨w, z, h1, h2⟩
    obtain ⟨rfl, rfl⟩ : ct = H mu w ∧ rest = z := Prod.mk.inj (Option.some.inj h1)
    obtain ⟨w', h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    obtain rfl : w' = w.1 := by
      split_ifs at h4
      exact congrArg Subtype.val (Option.some.inj h4)
    refine ⟨w.1, rest, congrArg (fun y => some (y, rest)) (patch_row p X H mu w).symm, ?_⟩
    change (stock p X b pk).commit (sampleInBall p (patch p X H) b ((patch p X H).h (mu.1 ++ w.1) _)) rest = _
    rw [patch_row, ball]
    exact h3

end LowerBounds.Rounds
