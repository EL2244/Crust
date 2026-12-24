import ExactSeeds.Statement.Online
import LowerBounds.Exact.Proof.Law
import Common.Tools.Verify
/-! # The nonce 0 passes under every hash, matrix and short key

With `y = 0` the commitment is 0, no place is near a cut, the response is `c s₁`, and no place takes a hint. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Online
open LowerBounds.Exact (law fixedHash Plain)

theorem both_zero : both 0 = 4190208 := by
  have : (((4190208 : Fq) - 16 * 0).val : ℤ) = 4190208 := val_of_int (by push_cast; ring) (by norm_num) (by norm_num)
  simp only [both, this]
  norm_num
theorem top_zero : top 0 = 0 := by
  rw [top, both_zero]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).2 (by norm_num)
theorem kappa_zero : kappa 0 = 261888 := by rw [kappa, both_zero]; norm_num
theorem kindW_zero : kindW 0 = .far := by simp [kindW, distW, kappa_zero, both_zero, G]
theorem kindY_zero : kindY 0 = .far := by simp [kindY, distY]
theorem tops_zero : tops 0 = 0 := funext fun _ => top_zero
theorem leakW_zero (e : Vec 6 ℤ) : leakW 0 e = fun _ => (.far, 0) := by
  funext k; simp [leakW, leakAt, kindW_zero]
theorem leakY_zero {n : ℕ} (e : Vec n ℤ) : leakY 0 e = fun _ => (.far, 0) := by
  funext k; simp [leakY, leakAt, kindY_zero]
theorem clear_far {n J : ℕ} (pos : 0 < J) (nodes starts : List (ℕ × ℕ)) :
    (tree n J pos nodes starts).Clear fun _ => (.far, 0) := by
  have : near (n := n) (fun _ => (.far, 0)) = ∅ := by simp [near]
  refine ⟨?_, fun _ => by simp [Refused]⟩
  rw [this]
  simp [tree]
theorem join_zero : join 0 0 = 0 := by funext i; simp [join]
theorem zero_mem_nonce (n : ℕ) : (0 : Vec n ℤ) ∈ (nonce n).support := by
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => ⟨524287, by norm_num⟩, PMF.mem_support_uniformOfFintype _, ?_⟩
  funext i; simp
theorem highBits_zero : highBits 0 = 0 := by
  funext k; simp [highBits_form, useHint_form, decompose_form, modpm]
theorem lowBits_zero : lowBits 0 = 0 := by
  funext k; simp [lowBits_form, decompose_form, modpm]

section Signature
variable (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes)
/-- The commitment hash of the nonce 0. -/
def zeroHash : Bytes := take 48 (H (take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ msg)) ++ w1Encode 0))
/-- The signature on the nonce 0. -/
def zeroSig : Sig :=
  let c := sampleInBall (H (zeroHash H a s msg))
  assemble a.2 (image a.2 s) 0 (zeroHash H a s msg) c (scale c (modq s.1))
variable {s}

theorem verifier_high (o : Out) (h2 : size s.2 ≤ 4) :
    highBits (a.2.app (scale (sampleInBall o) (modq s.1)) - scale (sampleInBall o) (scaleUp (high (image a.2 s)))) = 0 := by
  have e : a.2.app (scale (sampleInBall o) (modq s.1)) - scale (sampleInBall o) (scaleUp (high (image a.2 s))) =
      0 + (scale (sampleInBall o) (modq (low (image a.2 s))) - scale (sampleInBall o) (modq s.2)) := by
    rw [verifier_point]
    simp only [Common.image, app_scale, scale_add]
    abel
  have b1 := size_challenge_low o (image a.2 s)
  have b2 : size (centred (scale (sampleInBall o) (modq s.2))) ≤ 49 * 4 :=
    size_scale_challenge o ((size_centred_modq _).trans h2)
  have b3 := size_sub (scale (sampleInBall o) (modq (low (image a.2 s)))) (scale (sampleInBall o) (modq s.2))
  rw [e, highBits_stable (by rw [lowBits_zero, size_zero]; omega), highBits_zero]

theorem zeroSig_hints (h2 : size s.2 ≤ 4) : (zeroSig H a s msg).h = fun _ => false := by
  funext k
  simp only [zeroSig, assemble, verifier_high a _ h2]
  simp

/-- The stock verifier accepts the signature on the nonce 0. -/
theorem zeroSig_accepts (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    (accepts (fixedHash H) 55 (.of a (image a.2 s)) msg (zeroSig H a s msg) : Plain Prop) = pure True := by
  have w : w1At (.of a (image a.2 s)) (zeroSig H a s msg) (H (zeroSig H a s msg).ct) = 0 := by
    rw [w1At_eq, zeroSig_hints H a msg h2]
    have := verifier_high a (H (zeroSig H a s msg).ct) h2
    rewrite [highBits_fun] at this; exact this
  have z : size (centred (zeroSig H a s msg).z) ≤ 49 * 4 := size_scale_challenge _ ((size_centred_modq _).trans h1)
  have v := verify_fixed (Q := Empty) (R := fun _ => Unit) H (.of a (image a.2 s)) msg (zeroSig H a s msg)
  rw [w] at v
  show (verify (fun x => (pure (H x) : Plain Out)) _ msg _ >>= fun b => pure (b ∧ weight (zeroSig H a s msg).h ≤ 55)) = _
  rw [v, LowerBounds.Exact.prog_pure_bind]
  refine congrArg pure (eq_true ⟨⟨by omega, rfl⟩, ?_⟩)
  rw [zeroSig_hints H a msg h2]
  simp [weight]
end Signature

section Core
variable (H : Bytes → Out) (f : ℕ) (carry : Bool) (a : Rho × Mat) {s : Pair} (msg : Bytes)
/-- The data of an attempt on the nonce 0 once it has taken the message. -/
def zeroData (s : Pair) : Online.Truth := ⟨0, zeroHash H a s msg, sampleInBall (H (zeroHash H a s msg))⟩

theorem app_modq_zero (A : Mat) : A.app (modq 0) = 0 := by rw [modq_zero, app_zero]
theorem top_at_zero (S : Setting) (ct : Bytes) (c : Chal) :
    (real (fixedHash H) S a s).top ⟨0, ct, c⟩ msg = pure (0, zeroData H a msg s) := by
  simp only [real, app_modq_zero, tops_zero, digest, challengeOf, fixedHash, LowerBounds.Exact.prog_pure_bind, zeroData, zeroHash]
theorem low_at_zero (ct : Bytes) (c : Chal) :
    (real (fixedHash H) ⟨design, f, carry⟩ a s).low ⟨0, ct, c⟩ none = pure none := by
  simp only [real, app_modq_zero, leakW_zero]
  exact congrArg pure (if_pos ⟨trivial, clear_far ..⟩)
theorem nonce_at_zero (ct : Bytes) (c : Chal) :
    (real (fixedHash H) ⟨design, f, carry⟩ a s).nonce ⟨0, ct, c⟩ true none = pure none := by
  simp only [real, leakY_zero]
  exact congrArg pure (if_pos ⟨trivial, trivial, clear_far .., clear_far ..⟩)
theorem release_at_zero (S : Setting) (h2 : size s.2 ≤ 4) :
    (real (fixedHash H) S a s).release (zeroData H a msg s) = some (zeroSig H a s msg) := by
  have none_hint (o : Out) (k) : ¬ Hints ((0 : Tops) k) (scale (sampleInBall o) (low (image a.2 s)) k)
      (kappa ((0 : Vec 6 Fq) k) + scale (sampleInBall o) s.2 k) := by
    have b1 := size_le_iff_abs.1 (size_scale_challenge_int o (size_low_le (image a.2 s))) k
    have b2 := size_le_iff_abs.1 (size_scale_challenge_int o h2) k
    rw [abs_le] at b1 b2
    simp only [Hints, Pi.zero_apply, kappa_zero, if_true, G]
    omega
  simp only [real, zeroData, modq_zero, app_zero, tops_zero, zero_add]
  rw [if_pos (by rw [filter_false_of_mem fun k _ => none_hint _ k]; simp)]
  rfl
end Core
end ExactSeeds.Witness
