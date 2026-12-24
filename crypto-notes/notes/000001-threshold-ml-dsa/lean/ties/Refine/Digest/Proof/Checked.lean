import Refine.Digest.Proof.Extraction
import Refine.Digest.Proof.Matrix

/-! # The checked calls -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest Rust Result ControlFlow

theorem forall_lt_succ {p : ℕ → Prop} {j : ℕ} : (∀ i < j + 1, p i) ↔ p j ∧ ∀ i < j, p i :=
  Nat.forall_lt_succ_right.trans and_comm

theorem is_opening_spec (ms : Slice matrix.KeyMatrix) (G : ℕ → KeyMatrix) (xs : Slice RustDigits) (d : digest.Digest)
    (h : HoldsAll ms G) : digest.is_opening ms xs d ⦃ b => b = true ↔ xs.val.length = ms.val.length ∧
      Opens G (range ms.val.length) (ofWords (words d)) fun i => digits xs.val[i]! ⦄ := by
  unfold digest.is_opening
  dsimp only
  split
  · simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro e; scalar_tac
  · have hl : xs.val.length = ms.val.length := by scalar_tac
    step as ⟨s0, h0⟩
    have loop : digest.is_opening_loop ⟨0#usize, Slice.len ms⟩ ms xs s0 true ⦃ r =>
        HoldsSum r.1 (∑ i ∈ range ms.val.length, G i * red (digits xs.val[i]!)) ∧
          (r.2 = true ↔ ∀ i < ms.val.length, InRange (digits xs.val[i]!)) ⦄ := by
      refine index_loop _ (fun k (r : digest.Sum × Bool) => HoldsSum r.1 (∑ i ∈ range k, G i * red (digits xs.val[i]!)) ∧
        (r.2 = true ↔ ∀ i < k, InRange (digits xs.val[i]!))) _ _ _ _ (Nat.zero_le _) ⟨by simpa using h0, by simp⟩ ?_ ?_
      · rintro j it it' ⟨s, good⟩ hj e ⟨h1, h2⟩
        have hj' : j.val < ms.val.length := by simpa using hj
        unfold digest.is_opening_loop.body
        simp only [e, bind_tc_ok]
        step as ⟨a, ea⟩
        step as ⟨b, eb⟩
        have flag : (if b = true then ok good else ok false : Result Bool) ⦃ g => g = (b && good) ⦄ := by
          cases b <;> simp
        step with flag as ⟨g, eg⟩
        step as ⟨m, em⟩
        step as ⟨a1, ea1⟩
        step with add_sum_spec s _ m (G j) a1 h1 (em ▸ h _ hj') as ⟨s1, es⟩
        rw [at_eq (j := j.val) rfl] at ea ea1
        exact ⟨_, rfl, by rw [sum_range_succ, ← ea1]; exact es,
          by rw [eg, Bool.and_eq_true, eb, ea, forall_lt_succ]; exact and_congr_right fun _ => h2⟩
      · rintro it it' ⟨s, good⟩ e hI
        unfold digest.is_opening_loop.body
        simp only [e, bind_tc_ok]
        step*
    step with loop as ⟨s, good, h1, h2⟩
    split
    · rename_i c
      refine spec_mono (opens_spec s _ d h1) fun b hb => hb.trans ?_
      exact ⟨fun t => ⟨hl, fun i hi => h2.1 c i (mem_range.1 hi), t⟩, fun t => t.2.2⟩
    · rename_i c
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact fun t => c (h2.2 fun i hi => t.2.1 i (mem_range.2 hi))

/-- The test of one matrix, as the model words it. -/
def Fits (K : Trapdoor) (G : ℕ → KeyMatrix) (j i : ℕ) : Prop :=
  ∃ E : Matrix (Fin 2) (Fin 2) RZ, (∀ r a, Within (-6) 6 (E r a)) ∧
    (G i).toRows₂ = red K * (G i).toRows₁ + red E + if i = j then Λ • 1 else 0

theorem extract_spec (k : trapdoor.Trapdoor) (K : Trapdoor) (ms : Slice matrix.KeyMatrix) (G : ℕ → KeyMatrix)
    (j : Usize) (d : digest.Digest) (hk : HoldsTrapdoor k K) (hK : ∀ r t, Within (-1) 1 (K r t)) (h : HoldsAll ms G) :
    trapdoor.Trapdoor.extract k ms j d ⦃ r => (r.isSome ↔ IsTrapdoor G (range ms.val.length) j.val K) ∧
      ∀ x ∈ r, digits x = decode K (∑ i ∈ range ms.val.length, G i) (ofWords (words d)) ⦄ := by
  have hmax : trapdoor.MAX_SIGNATURES.val = 4096 := by simp [trapdoor.MAX_SIGNATURES]
  unfold trapdoor.Trapdoor.extract
  dsimp only
  split
  · refine (spec_ok _).2 ⟨iff_of_false (by simp) fun t => ?_, by simp⟩
    have := t.2.1; rw [card_range] at this; scalar_tac
  split
  · refine (spec_ok _).2 ⟨iff_of_false (by simp) fun t => ?_, by simp⟩
    have := mem_range.1 t.1; scalar_tac
  have hn : ms.val.length ≤ 4096 := by scalar_tac
  have hj : j.val < ms.val.length := by scalar_tac
  step with matrix_zero_spec as ⟨s0, h0⟩
  have loop : trapdoor.Trapdoor.extract_loop ⟨0#usize, Slice.len ms⟩ k ms j s0 true ⦃ r =>
      HoldsMatrix r.1 (∑ i ∈ range ms.val.length, G i) ∧ (r.2 = true ↔ ∀ i < ms.val.length, Fits K G j i) ⦄ := by
    refine index_loop _ (fun n (r : matrix.KeyMatrix × Bool) => HoldsMatrix r.1 (∑ i ∈ range n, G i) ∧
      (r.2 = true ↔ ∀ i < n, Fits K G j i)) _ _ _ _ (Nat.zero_le _) ⟨by simpa using h0, by simp⟩ ?_ ?_
    · rintro i it it' ⟨s, good⟩ hi e ⟨h1, h2⟩
      have hi' : i.val < ms.val.length := by simpa using hi
      unfold trapdoor.Trapdoor.extract_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨m, em⟩
      step with fits_spec k K m (G i) _ hk (em ▸ h _ hi') as ⟨b, eb⟩
      have flag : (if b = true then ok good else ok false : Result Bool) ⦃ g => g = (b && good) ⦄ := by
        cases b <;> simp
      step with flag as ⟨g, eg⟩
      step as ⟨m1, em1⟩
      step with matrix_add_spec s m1 _ (G i) h1 (em1 ▸ h _ hi') as ⟨s1, es⟩
      have same : mark (decide (i = j)) = if i.val = j.val then Λ • 1 else 0 := by
        simp only [mark, decide_eq_true_eq, UScalar.eq_equiv]
      exact ⟨_, rfl, by rw [sum_range_succ]; exact es,
        by rw [eg, Bool.and_eq_true, eb, same, forall_lt_succ]; exact and_congr_right fun _ => h2⟩
    · rintro it it' ⟨s, good⟩ e hI
      unfold trapdoor.Trapdoor.extract_loop.body
      simp only [e, bind_tc_ok]
      step*
  step with loop as ⟨s, good, h1, h2⟩
  split
  · rename_i c
    step with decode_spec k K s _ d hk h1 as ⟨x, ex⟩
    exact ⟨iff_of_true rfl ⟨mem_range.2 hj, by rwa [card_range], hK, fun i hi => h2.1 c i (mem_range.1 hi)⟩,
      fun y hy => Option.some.inj hy ▸ ex⟩
  · rename_i c
    exact (spec_ok _).2 ⟨iff_of_false (by simp) fun t => c (h2.2 fun i hi => t.2.2.2 i (mem_range.2 hi)), by simp⟩

theorem checked : Checked := by
  refine ⟨is_opening_spec, extract_spec, fun c k ms G xs j d x hk h hx ho => ?_⟩
  obtain ⟨k', e, hK⟩ := spec_imp_exists (from_coins_spec c)
  obtain rfl : k = k' := by rw [hk] at e; simpa using e
  obtain ⟨r, e, h1, h2⟩ := spec_imp_exists (extract_spec k _ ms G j d hK
    (fun r t => by simpa using small_within (coins 1 c.val (16 * r.val + t.val))) h)
  obtain rfl : r = some x := by rw [hx] at e; simpa using e.symm
  obtain ⟨b, e, h3⟩ := spec_imp_exists (is_opening_spec ms G xs d h)
  obtain rfl : b = true := by rw [ho] at e; simpa using e.symm
  exact (h2 x rfl).trans (_root_.Digest.decoding G _ _ _ _ _ (h1.1 rfl) (h3.1 rfl).2)

end Refine.Digest
