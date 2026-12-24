import LowerBounds.Leak.Proof.Standard
/-! # Answer or abort: instances and controls -/
noncomputable section
namespace LowerBounds.Leak.Witness
open Classical Finset Common
open scoped ENNReal

/-- A stock key has an extractor with sizes 4 and 4100, so `OneNonce` speaks of MSIS at the bounds 1,048,574 and
1,449,354. -/
theorem stock_extractor (A : Mat) {s : Pair} (hs : s ∈ Stock.key.support) :
    Common.image A (seenKey A s) = scaleUp (high (Common.image A s)) ∧ size (seenKey A s).1 ≤ 4 ∧
      size (seenKey A s).2 ≤ 4100 ∧ 1048182 + 2 * 49 * 4 = 1048574 ∧ 1047554 + 2 * 49 * 4100 = 1449354 :=
  ⟨(seenKey_holds A s).1, (Stock.key_short hs).1, (seenKey_holds A s).2.1 (Stock.key_short hs).2, rfl, rfl⟩

/-- Each signature of a pass of the stock signer is valid in the sense of the claims. -/
theorem stock_valid (H : Bytes → Out) (ω : ℕ) (a : Rho × Mat) {s : Pair} (hs : size s.2 ≤ 4) (mu : Bytes) {σ : Sig}
    (h : some σ ∈ (fixed (Z := Empty) (V := fun _ => Unit) (fun _ => ())
      (Stock.attempt (fun x => pure (H x)) ω a.2 s mu)).support) :
    Valid a.2 (high (Common.image a.2 s)) (w1At (.of a (Common.image a.2 s)) σ (H σ.ct)) (sampleInBall (H σ.ct)) (σ.z, σ.h) :=
  ⟨(Stock.attempt_passes H _ ω a hs mu h).1, fun _ => rfl⟩

/-- A machine whose response is a function of its state and the challenge never strays from it. -/
theorem no_stray {W : World} {G : Type} (P : Session W G) (ν : PMF Poly) (r : G → Poly → Option Response)
    (h : ∀ g c, P.finish g c = pure (r g c)) : P.strays ν (fun _ g c => zOf (r g c)) = 0 := by
  unfold Session.strays World.Pr Env.Pr Env.law
  simp only [apply_true, LowerBounds.Leak.mean_bind, LowerBounds.Leak.mean_map, LowerBounds.Leak.mean_pure, LowerBounds.Leak.lawWith_bind,
    LowerBounds.Leak.lawWith_sample, LowerBounds.Leak.lawWith_pure, h, mean_pure']
  have e : ∀ (A : Mat) g c, LowerBounds.Leak.ind (∃ x, r g c = some x ∧ Valid A (P.t1 g) (P.w1 g) c x ∧ x.1 ≠ zOf (r g c)) = 0 :=
    fun A g c => if_neg fun ⟨x, h1, _, h2⟩ => h2 (by simp [h1, zOf])
  simp only [e, LowerBounds.Leak.mean_const, ENNReal.toReal_zero]

/-- **Control: MSIS is needed.** Under the matrix 0 and `t₁ = 0`, each short `z` is valid. -/
theorem valid_zero (c : Poly) (z : Vec 5 Fq) (hz : size (centred z) < 524288 - 196) :
    Valid 0 0 (highBits 0) c (z, fun _ => false) := by
  refine ⟨hz, fun i => ?_⟩
  have h1 : Mat.app 0 z = 0 := by funext i; simp [Mat.app, ringMul]
  have h2 : scaleUp 0 = 0 := by funext i; simp [scaleUp]
  simp only [h1, h2, scale_zero, sub_zero, highBits_form]

/-- A machine that tosses a coin after the challenge, and answers with `z = 0` or `z = 1`. -/
def coinSession : Session (.plain (fun _ _ => 0) fun _ => 0) Unit :=
  ⟨fun _ => pure (), fun _ => 0, fun _ => highBits 0,
    fun _ _ => (unif Bool).map fun b => some (modq fun _ => if b then 1 else 0, fun _ => false)⟩

/-- In the world whose matrix is 0, it strays from each function with chance at least 1/2. -/
theorem coin_strays (ν : PMF Poly) (f : Rho × Mat → Unit → Poly → Vec 5 Fq) : 1 / 2 ≤ coinSession.strays ν f := by
  have hv : ∀ (c : Poly) (b : Bool), Valid 0 0 (highBits 0) c (modq fun _ => if b then 1 else 0, fun _ => false) :=
    fun c b => valid_zero c _ ((size_centred_modq _).trans_lt
      (lt_of_le_of_lt (size_le_iff.2 fun _ => by cases b <;> simp : _ ≤ 1) (by norm_num)))
  have hne : (modq fun _ => 1 : Vec 5 Fq) ≠ modq fun _ => 0 := fun x => by
    have := congrFun x 0
    simp only [modq, Int.cast_one, Int.cast_zero] at this
    exact absurd this (by decide)
  unfold Session.strays World.Pr Env.Pr Env.law
  refine le_trans (le_of_eq (by simp)) (ENNReal.toReal_mono (a := 2⁻¹) (PMF.apply_ne_top _ _) ?_)
  simp only [apply_true, LowerBounds.Leak.mean_bind, LowerBounds.Leak.mean_map, LowerBounds.Leak.mean_pure, LowerBounds.Leak.lawWith_bind,
    LowerBounds.Leak.lawWith_sample, LowerBounds.Leak.lawWith_pure]
  refine le_mean _ fun _ _ => le_mean _ fun a ha => le_mean _ fun g _ => le_mean _ fun c _ => ?_
  have hA : a.1.2 = 0 := by
    change a ∈ ((unif Rho).bind fun b => PMF.pure ((b, 0), _)).support at ha
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
    obtain ⟨_, -, rfl⟩ := ha; rfl
  simp only [coinSession, LowerBounds.Leak.mean_map, hA]
  rw [mean, tsum_fintype, Fintype.sum_bool]
  by_cases h : (modq fun _ => 1 : Vec 5 Fq) = f a.1 g.1 c
  · refine le_trans ?_ le_add_self
    rw [LowerBounds.Leak.ind, if_pos ⟨_, rfl, hv c false, fun x => hne (h.trans (Eq.symm x))⟩]; simp
  · refine le_trans ?_ le_self_add
    rw [LowerBounds.Leak.ind, if_pos ⟨_, rfl, hv c true, h⟩]; simp

end LowerBounds.Leak.Witness
