import NistP.OverScript.Kernel
import NistP.Cores.P384Ifma256.Model.Common
/-! # The comb with the table of 82,944 bytes computes [k]G -/
namespace NistP.P384Ifma256
open Sched OverScript

def largeClaims : List Fact :=
  [.over (linAdd (-1) (schedReg p384_ifma256_large_signed p384_ifma256_large_signed.out) []) (.var 2) (.var 0) (.smul 2 (.var 1)),
   .nz (.var 2)]

theorem large_script : (script% "large.script").proves params384.p params384.n a b largeChain
    (lookFacts (.const 1) p384_ifma256_large_signed.steps 0 0 ++ schedNz p384_ifma256_large_signed) largeClaims = true := by
  over_script

/-- STATUS: the field-level model of the large P-384 comb for IFMA on 256 bits gives [k]G in Jacobian coordinates, for
1 ≤ k < n.
It is stated given tables that hold the multiples of G that the schedule names. -/
theorem coreLargeF_correct {Tx Ty : ℕ → ℕ → F} (hT : TablesAff p384_ifma256_large_signed P384.G Tx Ty) {k : ℕ}
    (h1 : 1 ≤ k) (hk : k < P384.n) :
    Rep.jac (k • P384.G) ((coreLargeF Tx Ty k).getD 0 0) ((coreLargeF Tx Ty k).getD 1 0) ((coreLargeF Tx Ty k).getD 2 0) := by
  revert hT
  refine transfer (M := fun _ _ G => G ≠ 0 → TablesAff p384_ifma256_large_signed G Tx Ty → Rep.jac (k • G) _ _ _)
    (fun ho G hG hT => ?_) P384.G P384.G_ne_zero
  obtain ⟨r1, r2⟩ := p384_ifma256_large_signed.certified.sound (T := fun m i =>
    (p384_ifma256_large_signed.tables.getD m default).entry i • G) (ho G hG) (one_smul _ G) (fun _ _ _ _ => rfl) h1 hk
  change sgn (makeOdd params384.n k).2 • p384_ifma256_large_signed.result _ ((Recoding.triple 384 3).x params384.n k) = _ at r1
  have safe := r2 (by simp [p384_ifma256_large_signed.except])
  change p384_ifma256_large_signed.Safe _ ((Recoding.triple 384 3).x params384.n k) at safe
  unfold coreLargeF
  generalize (Recoding.triple 384 3).x params384.n k = s at r1 safe ⊢
  obtain ⟨g, key⟩ := checkChain_sound (m := params384.p) two_ne (orders ho) large_script
    (picks Tx Ty s p384_ifma256_large_signed.steps) (by rw [length_picks]; decide +kernel) _ (hT.given (by decide +kernel) safe)
  generalize hy : largeChain.eval (picks Tx Ty s p384_ifma256_large_signed.steps) = y at key ⊢
  have : y.length = 3 := by rw [← hy, eval_length]; rfl
  obtain ⟨y0, y1, y2, rfl⟩ : ∃ y0 y1 y2, y = [y0, y1, y2] := by
    match y, this with
    | [_, _, _], _ => exact ⟨_, _, _, rfl⟩
  simp only [All, largeClaims, List.forall_mem_cons, Fact.Holds, eval_linAdd, schedReg_eval, ev, Lin.eval, zero_add,
    neg_smul, one_smul] at key
  obtain ⟨⟨x, y, ha, hx, hn⟩, hz, -⟩ := key
  simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at hx hn hz
  have hy : y1 = y * y2 ^ 3 := mul_left_cancel₀ two_ne (by push_cast at hn; linear_combination hn)
  rw [← r1]
  change IsAff (-p384_ifma256_large_signed.result _ s) x y at ha
  by_cases hp : k % 2 = 1
  · refine ⟨x, -y, by simpa [sgn, makeOdd, hp] using ha.neg, ?_⟩
    simp [largeFinish, largeFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag, hp]
    exact ⟨hz, hx, by linear_combination -hy⟩
  · refine ⟨x, y, by simpa [sgn, makeOdd, hp] using ha, ?_⟩
    simp [largeFinish, largeFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag, hp]
    exact ⟨hz, hx, hy⟩

end NistP.P384Ifma256
