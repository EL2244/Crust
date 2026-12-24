import Proof.Port.DsaJobs
/-! # The NTT of the challenge c -/
namespace PQ.Dsa.Portable
open Spec.Dsa Isa Lanes Math.Dsa

set_option maxRecDepth 100000 in
theorem transform_done {f : Fn} (ok : (ordered 256 (bytesClaim id S.cScale S.cBound 0 1 []).lines && below id && plain f.body) = true)
    (m : (bytesClaim id S.cScale S.cBound 0 1 []).Met f) : Done readyHat f := fun x _ => by
  simp only [Bool.and_eq_true] at ok
  refine ⟨pre_of_plain ok.2 _ _, ?_⟩
  rw [Kem.cut_words readyHat.sig (by decide +kernel), show readyHat.sig.inSizes = [256] from rfl,
    show readyHat.sig.outSizes = [1024] from rfl]
  intro h
  obtain ⟨ν, p, -, k⟩ := bytes_gives (w := 0) (size := 1) ok.1.1 ok.1.2 x (by rw [List.drop_zero]; exact h)
  rw [List.drop_zero] at k
  exact (k _ (m _ ν x p).2).1

end PQ.Dsa.Portable
