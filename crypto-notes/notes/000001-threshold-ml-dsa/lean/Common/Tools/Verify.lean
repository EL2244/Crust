import Common.Tools.Rounding
import Common.Tools.Challenge
import Common.Tools.Encoding
/-! # What the verifier computes, and when a response passes it -/
noncomputable section
namespace Common
open Classical Finset Function
variable {Q : Type} {R : Q → Type}

/-- The `w₁` that Verify recomputes, from the answer `o` of the hash at `c~`. -/
def w1At (k : PK) (s : Sig) (o : Out) : Vec 6 (ZMod 16) := fun i =>
  useHint (s.h i) ((k.A.app s.z - scale (sampleInBall o) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
theorem w1At_eq (k : PK) (s : Sig) (o : Out) :
    w1At k s o = fun i => useHint (s.h i) ((k.A.app s.z - scale (sampleInBall o) (scaleUp k.t1)) i) := rfl
/-- The hints are fixed by `z`, `c` and `w₁`. -/
theorem hints_eq {k : PK} {s s' : Sig} {o : Out} (hz : s.z = s'.z) (h : w1At k s o = w1At k s' o) : s.h = s'.h := by
  funext i
  have e := congrFun h i
  simp only [w1At, hz] at e
  exact useHint_inj e
theorem size_w1At_near (k : PK) (s : Sig) (o : Out) : size (centred ((fun i => (523776 * (w1At k s o i).val : Fq)) -
    (k.A.app s.z - scale (sampleInBall o) (scaleUp k.t1)))) ≤ 523777 := size_useHint_near _ _
/-- `A z - c 2^d t₁ = (A z - c t) + c t₀`. -/
theorem verifier_point (A : Mat) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (z : Vec 5 Fq) :
    A.app z - scale c (scaleUp (high t)) = A.app z - scale c t + scale c (modq (low t)) := by
  rw [← sub_scaleUp_high, scale_sub]; abel
theorem size_challenge_low (o : Out) (t : Vec 6 Fq) : size (centred (scale (sampleInBall o) (modq (low t)))) ≤ 200704 :=
  size_scale_challenge o (η := 4096) ((size_centred_modq _).trans (size_low_le t))
/-- The `w₁` that Verify recomputes under the high part of `t` lies near `A z - c t`, so a forgery solves SelfTargetMSIS. -/
theorem solves (A : Mat) (tk : Vec 6 Fq) (z : Vec 5 Fq) (h : Vec 6 Bool) (o : Out) :
    let c := sampleInBall o
    let w1 := fun i => useHint (h i) ((A.app z - scale c fun i => ((high tk i).val * 2 ^ 13 : Fq)) i)
    size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c tk))) ≤ 724481 := by
  intro c w1
  have e : ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c tk)) =
      ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c (scaleUp (high tk)))) + scale c (modq (low tk)) := by
    rw [verifier_point]; abel
  rw [e]
  refine (size_add _ _).trans ?_
  have h0 := size_challenge_low o tk
  have h1 : size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c (scaleUp (high tk))))) ≤ 523777 :=
    size_useHint_near _ _
  simp only [c] at h1 ⊢
  omega
/-- Two decoded signatures with one `c` and one `w₁`, whose `z` differ by `x`, solve MSIS with `u = -A x`. -/
theorem two_signatures {k : PK} {s s' : Sig} {o : Out} (hw : w1At k s o = w1At k s' o)
    (hs : size (centred s.z) < 524288 - 196) (hs' : size (centred s'.z) < 524288 - 196) (hz : s.z ≠ s'.z) :
    let x := s.z - s'.z
    (x, -k.A.app x) ≠ 0 ∧ k.A.app x + -k.A.app x = 0 ∧ size (centred x) ≤ 1048182 ∧
      size (centred (-k.A.app x)) ≤ 1047554 := by
  intro x
  refine ⟨fun h => hz (sub_eq_zero.1 (congrArg Prod.fst h)), add_neg_cancel _, ?_, ?_⟩
  · have := size_sub s.z s'.z
    show size (centred (s.z - s'.z)) ≤ 1048182
    omega
  · have n1 := size_w1At_near k s o
    have n2 := size_w1At_near k s' o
    rw [← hw] at n2
    have e : -k.A.app (s.z - s'.z) = ((fun i => (523776 * (w1At k s o i).val : Fq)) -
        (k.A.app s.z - scale (sampleInBall o) (scaleUp k.t1))) - ((fun i => (523776 * (w1At k s o i).val : Fq)) -
        (k.A.app s'.z - scale (sampleInBall o) (scaleUp k.t1))) := by
      rw [app_sub]; abel
    show size (centred (-k.A.app (s.z - s'.z))) ≤ 1047554
    rw [e]
    exact (size_sub _ _).trans (by omega)

/-! ## Correctness -/
/-- A signer that knows `w` with `w₁ = HighBits(w)` sets the hint where the verifier's point has other high bits. The
verifier then recomputes `w₁` if its point lies within `γ₂ - 1` of `w`. -/
theorem w1At_of_close {k : PK} {ct : Bytes} {z : Vec 5 Fq} {o : Out} {w : Vec 6 Fq}
    (h : size (centred (w - (k.A.app z - scale (sampleInBall o) (scaleUp k.t1)))) < 261888) :
    let r := k.A.app z - scale (sampleInBall o) (scaleUp k.t1)
    w1At k ⟨ct, z, makeHint (w - r) r⟩ o = highBits w := by
  intro r
  have := useHint_makeHint_vec (r := r) h
  rw [add_sub_cancel] at this
  rw [w1At_eq, ← this]
/-- With a nonce `(y, y')` that masks both parts of the key, `w = A y + y'` and the verifier's point differ by `z' - c t₀`. -/
theorem gap_of_response (A : Mat) (c : Fin 256 → ℤ) (y s : Pair) :
    image A y - (A.app (modq (y.1 + scale c s.1)) - scale c (scaleUp (high (image A s)))) =
      modq (y.2 + scale c s.2) - scale c (modq (low (image A s))) := by
  rw [verifier_point]
  simp only [image, modq_add, modq_scale, app_add, app_scale, scale_add]
  abel
/-- The tests of one pass of the stock signer make the verifier recompute `HighBits(A y)`. -/
theorem Stock.w1At_attempt (a : Rho × Mat) {s : Pair} (hs : size s.2 ≤ 4) (y : Vec 5 Fq) (o : Out) (ct : Bytes) :
    let c := sampleInBall o
    let r := a.2.app y - scale c (modq s.2)
    let ct0 := scale c (modq (low (image a.2 s)))
    size (lowBits r) < 261888 - 196 →
    w1At (.of a (image a.2 s)) ⟨ct, y + scale c (modq s.1), makeHint (-ct0) (r + ct0)⟩ o = highBits (a.2.app y) := by
  intro c r ct0 hr
  have h0 : size (centred (-ct0)) < 261888 := by
    have := size_challenge_low o (image a.2 s)
    rw [size_neg]; simp only [ct0, c]; omega
  have e : a.2.app (y + scale c (modq s.1)) - scale c (scaleUp (high (image a.2 s))) = r + ct0 := by
    rw [verifier_point]
    simp only [r, ct0, image, app_add, app_scale, scale_add]
    abel
  have h1 := useHint_makeHint_vec (r := r + ct0) h0
  have h2 : size (centred (scale c (modq s.2))) ≤ 49 * 4 := size_scale_challenge o ((size_centred_modq _).trans hs)
  have h3 := highBits_stable (w := r) (s := scale c (modq s.2)) (by omega)
  rw [add_neg_cancel_right] at h1
  rw [show r + scale c (modq s.2) = a.2.app y by simp only [r]; abel] at h3
  rw [h3, ← h1, w1At_eq]
  simp only [PK.of]
  rw [e]
/-- Under a fixed hash function, Verify is this test. -/
theorem verify_fixed (H : Bytes → Out) (k : PK) (msg : Bytes) (s : Sig) :
    verify (fun x => (pure (H x) : Prog Q R Out)) k msg s = pure (size (centred s.z) < 524288 - 196 ∧
      s.ct = take 48 (H (take 64 (H (take 64 (H k.encode) ++ msg)) ++ w1Encode (w1At k s (H s.ct))))) := rfl
/-- Under a fixed hash function, each signature of a pass of the stock signer passes the verifier's tests. -/
theorem Stock.attempt_passes (H : Bytes → Out) (g : (x : Q) → R x) (ω : ℕ) (a : Rho × Mat) {s : Pair} (hs : size s.2 ≤ 4)
    (mu : Bytes) {σ : Sig} (h : some σ ∈ (fixed g (attempt (fun x => pure (H x)) ω a.2 s mu)).support) :
    size (centred σ.z) < 524288 - 196 ∧ weight σ.h ≤ ω ∧
      σ.ct = take 48 (H (mu ++ w1Encode (w1At (.of a (image a.2 s)) σ (H σ.ct)))) := by
  obtain ⟨y, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  have h := (PMF.mem_support_pure_iff _ _).1 h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  have e := Stock.w1At_attempt a hs (modq y) (H (take 48 (H (mu ++ w1Encode (highBits (a.2.app (modq y)))))))
    (take 48 (H (mu ++ w1Encode (highBits (a.2.app (modq y)))))) c.2.1
  dsimp only at e ⊢
  rw [e]
  obtain ⟨c1, -, -, c4⟩ := c
  exact ⟨c1, c4, rfl⟩
end Common
