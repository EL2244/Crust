import ExactSeeds.Proof.ValuesExact
import Common.Tools.Verify
/-! # A signature of a pass is accepted, and the nonce 0 signs -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common
open LowerBounds.Exact (fixedHash)

/-- The message representative under a fixed function. -/
def muOf (H : Bytes → Out) (k : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H k.encode) ++ msg))
theorem digest_fixedHash (H : Bytes → Out) (k : PK) (msg : Bytes) : digest (fixedHash H) k msg = pure (muOf H k msg) := rfl
theorem accepts_fixedHash (H : Bytes → Out) (k : PK) (msg : Bytes) (σ : Sig) : accepts (fixedHash H) 55 k msg σ =
    pure ((size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H (muOf H k msg ++ w1Encode (w1At k σ (H σ.ct))))) ∧
      weight σ.h ≤ 55) := rfl
/-- The stock verifier accepts each signature of the standard's pass. -/
theorem pass_accepted (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (h2 : size s.2 ≤ 4) (msg : Bytes) {y : Vec 5 ℤ} {σ : Sig}
    (h : pass (fixedHash H) a.2 s (muOf H (.of a (image a.2 s)) msg) y = pure (some σ)) :
    accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True := by
  simp only [pass, challengeOf_fixed, Prog.pure_eq, Prog.ret_seq, Prog.ret.injEq] at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  have e := Stock.w1At_attempt a h2 (modq y) _
    (take 48 (H (muOf H (.of a (image a.2 s)) msg ++ w1Encode (highBits (a.2.app (modq y)))))) c.2.1
  rw [accepts_fixedHash]
  dsimp only at e ⊢
  rw [e]
  obtain ⟨c1, -, -, c4⟩ := c
  exact congrArg pure (eq_true ⟨⟨c1, rfl⟩, c4⟩)
/-- The same for the steps on true values, on a nonce and a gate in range. -/
theorem honest_accepted (H : Bytes → Out) (σ : Slots) {B : ℤ} (a : Rho × Mat) {s : Pair} (h1 : size s.1 ≤ 4)
    (h2 : size s.2 ≤ 4) (msg : Bytes) {y : Vec 5 ℤ} {m : Vec 6 ℤ} (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288)
    (hm : ∀ k, 0 ≤ m k ∧ m k ≤ B) {x : Sig}
    (h : honest (fixedHash H) σ B a.2 s (muOf H (.of a (image a.2 s)) msg) y m = pure (some x)) :
    accepts (fixedHash H) 55 (.of a (image a.2 s)) msg x = pure True := by
  rw [exact H σ B a.2 s _ y m h1 h2 hy hm] at h
  split_ifs at h
  · cases h
  · exact pass_accepted H a h2 msg h

theorem kappa_of_zero : kappa 0 = 261888 := by
  have := kappa_point (α := 0) (k := 261888) (.inl (by omega))
  rwa [point, ZMod.val_zero, show (523776 * ((0 : ℕ) : ℤ) + 261888 - 261888 : ℤ) = 0 from rfl, Int.cast_zero] at this
/-- The nonce 0 gives a signature in the standard's pass, for every hash, matrix and short key. -/
theorem zero_signs (H : Bytes → Out) (A : Mat) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (mu : Bytes) :
    ∃ σ, pass (fixedHash H) A s mu 0 = pure (some σ) := by
  have hA : (0 : Vec 6 Fq) = A.app (modq 0) := by rw [modq_zero, app_zero]
  refine ⟨_, (pass_fixed H A mu h1 h2 (fun _ => by simp) hA rfl rfl).trans (congrArg pure (if_pos ⟨fun k => ?_, fun i => ?_, ?_⟩))⟩
  · have e := abs_shift (H (take 48 (H (mu ++ w1Encode (tops 0))))) h2 k
    have := abs_le.1 e
    exact (passW_iff (0 : Fq) e).2 (by rw [kappa_of_zero]; omega)
  · have e := abs_shift (H (take 48 (H (mu ++ w1Encode (tops 0))))) h1 i
    have := abs_le.1 e
    exact (passY_iff (y := 0) (by omega) (by omega) e).2 (by omega)
  · rw [filter_false_of_mem fun k _ => ?_, card_empty]
    · omega
    · have := abs_le.1 (abs_shift (H (take 48 (H (mu ++ w1Encode (tops 0))))) h2 k)
      have := abs_le.1 (abs_hint_shift (H (take 48 (H (mu ++ w1Encode (tops 0))))) (image A s) k)
      simp only [Hints, G, Pi.zero_apply, kappa_of_zero]
      split_ifs <;> omega
/-- The nonce 0 has no near place, so no part overflows at the design's slots. -/
theorem zero_not_over (A : Mat) : ¬ design.Over (leakW (A.app (modq 0)) 0) (leakY 0 0) := by
  have fw : near (leakW 0 0) = ∅ := eq_empty_of_forall_notMem fun k hk =>
    (mem_near _ k).1 hk (by simp only [leakW, leakAt, Pi.zero_apply, kindW_far, kappa_of_zero]; omega)
  have fy {n : ℕ} : near (leakY (0 : Vec n ℤ) 0) = ∅ := eq_empty_of_forall_notMem fun k hk =>
    (mem_near _ k).1 hk ((kindY_far (y := 0) (by omega) (by omega)).2 (by omega))
  rw [modq_zero, app_zero, Slots.Over, fw, keptOf_leakY, freshOf_leakY, show keptOf (0 : Vec 5 ℤ) = 0 from rfl,
    show freshOf (0 : Vec 5 ℤ) = 0 from rfl, fy, fy]
  simp [design, tree]
/-- At the design's slots the steps on true values sign on the nonce 0, under each gate in range. -/
theorem zero_signs_honest (H : Bytes → Out) {B : ℤ} (A : Mat) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (mu : Bytes)
    {m : Vec 6 ℤ} (hm : ∀ k, 0 ≤ m k ∧ m k ≤ B) : ∃ σ, honest (fixedHash H) design B A s mu 0 m = pure (some σ) := by
  rw [exact H design B A s mu 0 m h1 h2 (fun _ => by simp) hm, if_neg (zero_not_over A)]
  exact zero_signs H A h1 h2 mu
/-- Each message has a signature that the stock verifier accepts, under each short key. -/
theorem exists_accepted (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (msg : Bytes) :
    ∃ σ, accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True :=
  let ⟨σ, h⟩ := zero_signs H a.2 h1 h2 (muOf H (.of a (image a.2 s)) msg)
  ⟨σ, pass_accepted H a h2 msg h⟩
end ExactSeeds.Proof
