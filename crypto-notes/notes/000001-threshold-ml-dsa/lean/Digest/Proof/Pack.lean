import Digest.Proof.PackDigits
import Digest.Proof.Encoding
import Fips204.Proof.Canonical

/-!
# Packing

The verifier's own run gives all that unpacking computes, so an accepted signature returns whole.
-/

namespace Digest

open Fips204

theorem packing : Packing := by
  intro H b pk M' sig hv
  rcases hd : sigDecode ml65 sig with ⟨ct, z, oh⟩
  rcases hp : pkDecode ml65 pk with ⟨rho, t1⟩
  rewrite [verifyInternal, verifyMu, hd, hp] at hv
  simp only [bind, pure] at hv
  split_ifs at hv with hl
  · cases hv
  cases oh with
  | none => cases hv
  | some h =>
    simp only [Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at hv
    obtain ⟨A, hA, c, hc, hz, hct⟩ := hv
    have hlen : sig.length = ml65.sigLen := by tauto
    have hz' := coefficient_lt_of_norm hz
    obtain ⟨henc, hw⟩ := sigEncode_sigDecode (p := ml65) (.inr (.inl rfl)) hlen hd
    have hw : (h.toList.map (·.count true)).sum ≤ 55 := hw
    refine ⟨digitsOf z h c, ?_, inRange_digitsOf h hz', ?_⟩
    · simp only [pack, hd, bind, pure]
      rw [if_neg (by tauto)]
      simp [hc]
    · simp only [unpack, hp, hA]
      rw [response_digitsOf h hz', hint_digitsOf, challenge_digitsOf h (ball_small hc), if_neg (by omega)]
      rw [← henc]
      congr 1
      exact hct.symm

end Digest
