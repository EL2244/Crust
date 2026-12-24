import Resets.Proof.Reuse
import Common.Ladder.Witness.Forgery
import Common.Tools.Verify
/-! # The premises on one commitment under two challenges are met, under each matrix and each stock key -/
noncomputable section
namespace Resets.Witness
open Classical Finset Common

/-- The response and the hint of a signer that holds the nonce y, with no test. -/
def reply (A : Mat) (s : Pair) (y : Vec 5 Fq) (c : Fin 256 → ℤ) : Vec 5 Fq × Vec 6 Bool :=
  let z := y + scale c (modq s.1); let r := A.app z - scale c (scaleUp (high (image A s)))
  (z, makeHint (A.app y - r) r)
/-- A copied signer: it answers two commitment hashes on one nonce. -/
def copied (H expandA) (s : Pair) (y : Vec 5 Fq) : System (.plain H expandA) := fun a =>
  let σ (ct : Bytes) : Sig := ⟨ct, (reply a.2 s y (sampleInBall (H ct))).1, (reply a.2 s y (sampleInBall (H ct))).2⟩
  pure (s, ([], σ []), ([], σ [0]))
/-- **The premises of Reuse are met.** Each reply on a nonce away from the edge is short and leads to the high bits of A y,
and two replies give the key part by the quotient. -/
def ReuseMet : Prop := ∀ (A : Mat) (s : Pair) y, size s.1 ≤ 4 → size s.2 ≤ 4 → size (centred y) < 524288 - 392 →
  (∀ c, ∑ k, |c k| ≤ 49 → size (centred (reply A s y c).1) < 524288 - 196 ∧
    recomputed A s c (reply A s y c).1 (reply A s y c).2 = highBits (A.app y)) ∧
  ∀ c c', ∑ k, |c k| ≤ 49 → ∑ k, |c' k| ≤ 49 → c ≠ c' → quotient c c' (reply A s y c).1 (reply A s y c').1 = s.1
/-- **The left side of Twice is reached for sure** by the copied signer, under each fixed hash that gives the two commitment
hashes two challenges, and such a hash exists. -/
def TwiceMet : Prop := (∃ H : Bytes → Out, sampleInBall (H []) ≠ sampleInBall (H [0])) ∧
  ∀ H expandA (s : Pair) y, size s.1 ≤ 4 → size s.2 ≤ 4 → size (centred y) < 524288 - 392 →
    sampleInBall (H []) ≠ sampleInBall (H [0]) → let W := World.plain H expandA
    W.Pr (do
      let a ← W.matrix; let (s, (σ, w, c), (σ', w', c')) ← (copied H expandA s y).run W a
      pure ((size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ size (centred σ.z) < 524288 - 196 ∧ size (centred σ'.z) < 524288 - 196 ∧
        w = w' ∧ c ≠ c') ∧ quotient c c' σ.z σ'.z = s.1)) = 1
/-- **The premises of Signs are met**: at the nonce 0 the response is short and the hint is empty. -/
def SignsMet : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) msg, size s.1 ≤ 4 → size s.2 ≤ 4 →
  let σ := signWith H (PK.of a (image a.2 s)) s.1 msg 0
  size (centred σ.z) < 524288 - 196 ∧ weight σ.h = 0

theorem near (A : Mat) (s : Pair) (y) (c : Fin 256 → ℤ) (h2 : size s.2 ≤ 4) (hc : ∑ k, |c k| ≤ 49) :
    size (centred (A.app y - (A.app (y + scale c (modq s.1)) - scale c (scaleUp (high (image A s)))))) < 261888 := by
  have e : scaleUp (high (image A s)) = A.app (modq s.1) + modq s.2 - modq (low (image A s)) :=
    eq_sub_of_add_eq (scaleUp_high_add_low _)
  have gap : A.app y - (A.app (y + scale c (modq s.1)) - scale c (scaleUp (high (image A s)))) =
      scale c (modq (s.2 - low (image A s))) := by
    rw [e, app_add, Common.app_scale, modq_sub, Common.scale_sub, Common.scale_add, Common.scale_sub]; abel
  have := size_centred_scale (w := 49) hc (modq (s.2 - low (image A s)))
  have := size_centred_modq (s.2 - low (image A s))
  have := size_sub_le s.2 (low (image A s))
  have := size_low_le (image A s)
  rw [gap]; omega
theorem short (s : Pair) (y : Vec 5 Fq) (c : Fin 256 → ℤ) (h1 : size s.1 ≤ 4) (hy : size (centred y) < 524288 - 392)
    (hc : ∑ k, |c k| ≤ 49) : size (centred (y + scale c (modq s.1))) < 524288 - 196 := by
  have := size_add y (scale c (modq s.1))
  have := size_centred_scale (w := 49) hc (modq s.1)
  have := size_centred_modq s.1
  omega
theorem reuseMet : ReuseMet := fun A s y h1 h2 hy => by
  have one (c) (hc : ∑ k, |c k| ≤ 49) : recomputed A s c (reply A s y c).1 (reply A s y c).2 = highBits (A.app y) := by
    have := useHint_makeHint_vec (r := A.app (y + scale c (modq s.1)) - scale c (scaleUp (high (image A s)))) (near A s y c h2 hc)
    rw [add_sub_cancel] at this
    funext i; simpa only [recomputed, reply] using congrFun this i
  refine ⟨fun c hc => ⟨short s y c h1 hy hc, one c hc⟩, fun c c' hc hc' ne => ?_⟩
  rcases reuse_holds A s 4 c c' _ _ _ _ (by decide) h1 h2 hc hc' ne (short s y c h1 hy hc) (short s y c' h1 hy hc')
    ((one c hc).trans (one c' hc').symm) with h | h
  · exact (h _).1 (epsilon_spec (p := fun x => scale (c - c') x = centred (reply A s y c).1 - centred (reply A s y c').1)
      ⟨s.1, (h s.1).2 (Eq.refl s.1)⟩)
  · exact absurd (by rw [Common.sub_scale]; abel) h.1
theorem twiceMet : TwiceMet := by
  refine ⟨⟨fun x => if x = [] then Ladder.Witness.heavy else Ladder.Witness.light, fun e => ?_⟩, fun H E s y h1 h2 hy ne => ?_⟩
  · have := Ladder.Witness.sum_heavy
    simp only [if_true, List.cons_ne_self, if_false, Ladder.Witness.light_zero] at e
    simp [e] at this
  refine Ladder.Witness.pr_eq_one _ fun t r hr => ?_
  obtain ⟨rho, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  have m := reuseMet (E rho) s y h1 h2 hy
  have a := m.1 _ (sampleInBall_sum (H [])); have b := m.1 _ (sampleInBall_sum (H [0]))
  refine ⟨⟨h1, h2, a.1, b.1, ?_, ne⟩, m.2 _ _ (sampleInBall_sum _) (sampleInBall_sum _) ne⟩
  have := a.2.trans b.2.symm
  funext i; have := congrFun this i
  unfold recomputed scaleUp at this
  simpa only [PK.of, Pi.sub_apply] using this
theorem signsMet : SignsMet := fun H a s msg h1 h2 => by
  intro σ
  refine ⟨short s 0 _ h1 (by rw [Ladder.Witness.size_zero]; omega) (sampleInBall_sum _), ?_⟩
  have low : size (lowBits 0) = 0 := size_eq_zero.2 (funext fun _ => show (decompose 0).2 = 0 by decide)
  have key (r : Vec 6 Fq) (h : size (centred (a.2.app 0 - r)) < 261888) : weight (makeHint (a.2.app 0 - r) r) = 0 := by
    rw [app_zero, zero_sub, size_neg] at h
    have := highBits_stable (w := 0) (s := r) (by omega)
    rw [zero_add] at this
    simp [weight, makeHint_form, app_zero, this]
  have := key _ (near a.2 s 0 _ h2 (sampleInBall_sum (H σ.ct)))
  simpa only [σ, signWith, PK.of] using this
end Resets.Witness
