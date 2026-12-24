import Sponge.VerifyCalls
/-! The calls of the permutation that the verifier needs. -/
namespace Threshold.Sponge
open Skel
open Signer.Join (verify_beyond)
variable {O : XQ → E2E.Y} {x M σ : Bytes}
attribute [local irreducible] Threshold.hash

theorem verify_spends (h : IsBytes x ∧ IsBytes M ∧ IsBytes σ) :
    Spends Short O (fun _ => True) (Fips.verify x M σ) [] (500 + M.length / 136) := by
  by_cases hx : x.length ≤ 2592
  · refine (Beyond.spends (l := [(.shake256, x, 0)] ++ [(.shake256, Lang.stream O .shake256 x 64 ++ M, 0)]) (n := 20 + (2 + M.length / 136))
      (verify_beyond h (by simp) (by simp)) ?_).mono (by omega) fun _ h => h
    refine Covered.append (Covered.le (Covered.one (d := .shake256) (x := x) (j := 0) (by simp)) ?_)
      (Covered.le (Covered.one (d := .shake256) (x := Lang.stream O .shake256 x 64 ++ M) (j := 0) (by simp)) ?_)
    · rw [calls_eq]; simp only [rate, reduceCtorEq, if_false]; omega
    · rw [calls_eq, List.length_append, Lang.length_stream]; simp only [rate, reduceCtorEq, if_false]; omega
  · rw [Orc.verify_eq, if_pos (.inl (by omega))]
    exact .ret trivial _
end Threshold.Sponge
