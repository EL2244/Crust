import Bridge.Bounds
import Proof.Twin.Dsa
/-! From the form on lists to the text of note 000014. -/
namespace Bridge
open MlDsa Standards Standards.Fips204 Agree.MlDsa
open PQ.Spec hiding Byte

section
variable [Q : ParameterSet]
omit Q in
theorem triples_length (s : Nat → Byte) (m : Nat) : (triples (take s (3 * m))).length =
    ((List.range m).filterMap fun t => CoeffFromThreeBytes (s (3 * t)) (s (3 * t + 1)) (s (3 * t + 2))).length := by
  have e (a b c : Byte) : Dsa.coeffFromThreeBytes a.toNat b.toNat c.toNat = (CoeffFromThreeBytes a b c).map fun z => (z.val : Int) := by
    simp only [Dsa.coeffFromThreeBytes, CoeffFromThreeBytes, Dsa.q, q]
    split <;> split <;> simp [*]
  rw [← bytesAt_zero, List.range_eq_range']
  suffices ∀ p, (triples (bytesAt s (3 * p) (3 * m))).length =
    ((List.range' p m).filterMap fun t => CoeffFromThreeBytes (s (3 * t)) (s (3 * t + 1)) (s (3 * t + 2))).length from this 0
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    intro p
    rw [show 3 * (m + 1) = 3 + 3 * m by omega, bytesAt_add, List.range'_succ, List.filterMap_cons]
    show (_ ++ triples (bytesAt s (3 * (p + 1)) (3 * m))).length = _
    rw [List.length_append, ih, e]
    cases CoeffFromThreeBytes .. <;> simp <;> omega
theorem longA (ρ : 𝔹 32) : Twin.LongA (params Q) ρ.toList ↔ LongA ρ := by
  refine exists_congr fun r => and_congr_right fun _ => exists_congr fun s => and_congr_right fun _ => ?_
  rw [ntt_none _ 336, triples_length, streamG_eq, range_eq, List.filterMap_map]
  simp only [getElem_G, integerToBytes_eq, Vector.toList_append, Function.comp_def]
theorem longS (ρ : 𝔹 64) : Twin.LongS (params Q) ρ.toList ↔ LongS ρ := by
  refine exists_congr fun r => and_congr_right fun _ => ?_
  have e (b : Fin 16) : Dsa.coeffFromHalfByte η b = (CoeffFromHalfByte b).map (·.val) := by
    have : (b < 15) = (b.val < 15) ∧ (b < 9) = (b.val < 9) := ⟨rfl, rfl⟩
    simp only [Dsa.coeffFromHalfByte, CoeffFromHalfByte, this]
    split <;> (try split) <;> simp
  have all (z : List Byte) : (halves η z).length = ((z.flatMap fun z =>
      [z.toNat mod 16, (⟨z.toNat / 16, by omega⟩ : Fin 16)]).filterMap CoeffFromHalfByte).length := by
    induction z with
    | nil => rfl
    | cons b z ih =>
      have e₀ := e (b.toNat mod 16)
      rw [show (b.toNat mod 16 : Fin 16).val = b.toNat % 16 by rw [val_mod]; omega] at e₀
      have e₁ := e ⟨b.toNat / 16, by omega⟩
      simp only [halves, List.flatMap_cons, List.length_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, e₀, e₁] at ih ⊢
      rw [ih]
      cases CoeffFromHalfByte (b.toNat mod 16) <;> cases CoeffFromHalfByte ⟨b.toNat / 16, _⟩ <;> rfl
  rw [bounded_none, ← all, ← H_eq, integerToBytes_eq]; rfl
theorem longC (ct : 𝔹 (lam / 4)) : Twin.LongC (params Q) ct.toList ↔ LongC ct := by
  have one (p) : H.Squeeze ⟨⟨ct.toList⟩, p⟩ 1 = (⟨⟨ct.toList⟩, p + 1⟩, #v[stream H ct.toList p]) := squeeze_H ..
  have fold (l : List Nat) (p : Nat) : l.foldlM (fun ctx i => (·.1) <$> SampleInBall.while i (H.Squeeze ctx 1).1 (H.Squeeze ctx 1).2)
      ⟨⟨ct.toList⟩, p⟩ = (l.foldlM (fun pos i => (· + 1) <$> Dsa.nextAtMost (.H ct.toList) i pos) p).map (⟨⟨ct.toList⟩, ·⟩) := by
    induction l generalizing p with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldlM_cons, List.foldlM_cons, one, nextAtMost_eq]
      cases Dsa.nextAtMost .. with
      | none => rfl
      | some p => exact ih _
  unfold LongC Twin.LongC
  rw [show (H.Squeeze (H.Absorb H.Init ct) 8).1 = ⟨⟨ct.toList⟩, 8⟩ from rfl, fold]
  generalize List.foldlM (m := Option) _ 8 _ = o
  cases o <;> simp
theorem high_range (w : Vector Rq k) (i : Fin k) (j : Fin 256) :
    0 ≤ (HighBits.vec w)[i][j] ∧ (HighBits.vec w)[i][j] ≤ ((q - 1) / (2 * γ₂) - 1 : Nat) := by simpa [HighBits.vec] using HighBits_range _
theorem longSign (sk : PrivateKey) (μ : 𝔹 64) (rnd : 𝔹 32) : Twin.LongSign (params Q) sk.toList μ.toList rnd.toList ↔ LongSign sk μ rnd := by
  simp only [Twin.LongSign, LongSign, skDecode_eq', Vector.toList_append, H_eq, longA]
  rw [Agree.MlDsa.expandA_eq]
  refine or_congr_right ?_
  cases ExpandA _ with
  | none => simp
  | some A =>
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
    refine exists_congr fun n => and_congr_right fun _ => and_congr (forall_congr' fun j => imp_congr_right fun _ => ?_) (or_congr_right ?_)
    · rw [attempt_eq _ (reduces _) (reduces _) (reduces _)]
      rcases ML_DSA.Sign_internal.attempt .. with _ | _ | _ <;> simp
    · have w := ((reduces (ExpandMask (H ((skDecode sk).2.1.toList ++ rnd.toList ++ μ.toList) 64) (ℓ * n))).ntt.matrix A).nttInv
      rw [Agree.MlDsa.expandMask_eq, show Dsa.each (Dsa.highBits γ₂) _ = (HighBits.vec _).toList from (Under.each (c := id) w Agree.MlDsa.highBits_eq).eq,
        Agree.MlDsa.w1Encode_eq _ (high_range _), longC]
attribute [local irreducible] ML_DSA.KeyGen_internal ML_DSA.Sign_internal ML_DSA.Sign_μ H G skDecode NoneIff LongA LongS LongC LongSign
  Fips.keyGen Fips.sign Fips.signMu Gives nat
theorem refines_of (h : Twin.Refines (params Q)) (v : ∀ pk M σ b, Gives keccakOracle (Fips.verify (nat pk) (nat M) (nat σ)) (some b) →
    (Refused M → b = false) ∧ (¬ Refused M → LengthChecked (ML_DSA.Verify_internal · (bitsOfBytesLsb M) ·) pk σ = some b)) : Refines :=
  ⟨fun ξ _ g => by have := h.keyGen _ _ g; rwa [keyGenInternal_eq, Option.map_map] at this,
    fun sk M rnd _ g => by have := h.sign _ _ _ _ g; rwa [signInternal_eq, Option.map_map] at this,
    fun sk μ rnd _ g => by have := h.signMu _ _ _ _ g; rwa [signMu_eq, Option.map_map] at this, v⟩
theorem bounded_of (h : Twin.Bounded (params Q)) (r : ∀ M, Refused M ↔ params Q = Dsa.mldsa87 ∧ M = [])
    (l : ∀ pk M σ, LengthChecked (fun _ _ => some true) pk σ = some false →
      Gives keccakOracle (Fips.verify (nat pk) (nat M) (nat σ)) (some false)) : Bounded := by
  refine ⟨fun ξ => ?_, fun sk M rnd => ?_, fun sk μ rnd => propext (longSign sk μ rnd) ▸ h.signMu _ _ _, fun pk M σ => ?_, l⟩
  · have := h.keyGen ξ.toList
    simp only [integerToBytes_eq, H_eq] at this
    intro x
    rw [← longA, ← longS, (toList_split ..).1, (toList_split ..).1, (toList_split ..).2]
    simpa only [Vector.toList_append] using this
  · have := h.sign sk.toList M rnd.toList
    simp only [← r, skDecode_eq', H_eq, longSign] at this
    exact this
  · have := h.verify pk.toList M σ.toList
    have f : Twin.Fits (params Q) pk.toList M σ.toList ↔ ¬ Refused M := by
      rw [r, not_and]
      exact (and_iff_right (Vector.length_toList.trans (by
        rw [show bitlen (q - 1) - d = 10 by decide +kernel]; show 32 + 32 * k * 10 = 32 + 320 * k; omega))).trans
        (and_iff_right (by rw [Vector.length_toList, show Dsa.bitlen = bitlen from rfl]))
    simp only [f, Agree.MlDsa.sigDecode_eq', pkDecode_eq', longA, longC, ne_eq, Option.map_eq_none_iff] at this
    exact this
end

theorem refused (M : List Byte) : @Refused S M ↔ P = Dsa.mldsa87 ∧ M = [] :=
  and_congr_left fun _ => by first | exact iff_of_true rfl rfl | exact iff_of_false (by decide) fun e => absurd (congrArg (·.k) e) (by decide)
theorem real : OnLists.Real (hash .shake256) (hash .shake128) (Gives keccakOracle) :=
  ⟨id, Gives.bind_iff.1, fun _ g => ((hash256 ..).1 g).trans (congrArg nat (H_eq ..)),
    fun _ g => ((hash128 ..).1 g).trans (congrArg nat (PQ.Twin.shake128Take_eq ..))⟩
set_option maxRecDepth 8000
theorem refines : @Refines S .text := by
  rw [← PQ.Twin.functions_real]
  refine refines_of (Q := S) refinesTwin fun pk M σ b g => ⟨fun h => ?_, fun h => ?_⟩
  · first | exact absurd h.1 (by decide) | (rw [Orc.verify_eq, if_pos (.inr (.inr (by rw [h.2]; rfl)))] at g; exact Option.some.inj g)
  · unfold Fips.verify at g
    try (split at g; · next e => exact absurd ⟨by decide, by unfold nat at e; simpa using e⟩ h)
    exact real.verify (by decide) (by decide) pk M σ g

theorem bounded : @Bounded S .text := by
  rw [← PQ.Twin.functions_real]
  refine bounded_of (Q := S) boundedTwin refused fun pk M σ l => ?_
  have n : ¬ (pk.length = 32 + 320 * P.k ∧ σ.length = P.lam / 4 + P.l * 32 * (1 + Dsa.bitlen (P.γ1 - 1)) + P.ω + P.k) := fun f => by
    unfold LengthChecked at l; split at l; cases l; next c => exact c f
  rw [Orc.verify_eq, if_pos]
  · rfl
  · rw [length_nat, length_nat]
    first | exact (Classical.not_and_iff_not_or_not.1 n) | exact (Classical.not_and_iff_not_or_not.1 n).imp_right .inl

end Bridge
