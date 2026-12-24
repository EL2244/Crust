import NistP.OverScript.Kernel
import NistP.Cores.P384Ifma256.Model.Common
/-! # The comb with the table of 24,576 bytes computes [k]G -/
namespace NistP.P384Ifma256
open Sched OverScript

def baseGiven : List Fact := lookFacts (.const 1) p384_ifma256_base_signed.steps 0 0 ++ schedNz p384_ifma256_base_signed

def baseClaims : List Fact :=
  [.over (schedReg p384_ifma256_base_signed p384_ifma256_base_signed.out) (.var 6) (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)),
   .nz (.var 6), .zero (.sub (.var 4) (.sq (.var 6))), .zero (.sub (.smul 2 (.var 5)) (cube (.var 6)))]

theorem base_script : (script% "base.script").proves params384.p params384.n a b baseChain
    baseGiven baseClaims = true := by over_script

/-- STATUS: the field-level model of the P-384 comb for IFMA on 256 bits gives [k]G in XYZZ coordinates, for 1 ≤ k < n.
It is stated given tables that hold the multiples of G that the schedule names. -/
theorem coreBaseF_correct {Tx Ty : ℕ → ℕ → F} (hT : TablesAff p384_ifma256_base_signed P384.G Tx Ty) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k < P384.n) :
    Rep.xyzz (k • P384.G) ((coreBaseF Tx Ty k).getD 0 0) ((coreBaseF Tx Ty k).getD 1 0)
      ((coreBaseF Tx Ty k).getD 2 0) ((coreBaseF Tx Ty k).getD 3 0) := by
  revert hT
  refine transfer (M := fun _ _ G => G ≠ 0 → TablesAff p384_ifma256_base_signed G Tx Ty → Rep.xyzz (k • G) _ _ _ _)
    (fun ho G hG hT => ?_) P384.G P384.G_ne_zero
  obtain ⟨r1, r2⟩ := p384_ifma256_base_signed.certified.sound (T := fun m i =>
    (p384_ifma256_base_signed.tables.getD m default).entry i • G) (ho G hG) (one_smul _ G) (fun _ _ _ _ => rfl) h1 hk
  have safe := r2 (by simp [p384_ifma256_base_signed.except])
  have key := checkChain_sound (m := params384.p) two_ne (orders ho) base_script
    (picks Tx Ty (signs k) p384_ifma256_base_signed.steps) (by rw [length_picks]; decide +kernel) _
    (hT.given (by decide +kernel) safe)
  obtain ⟨g, key⟩ := key
  unfold coreBaseF
  generalize hy : baseChain.eval (picks Tx Ty (signs k) p384_ifma256_base_signed.steps) = y at key ⊢
  have : y.length = 6 := by rw [← hy, eval_length]; rfl
  obtain ⟨y0, y1, y2, y3, y4, y5, rfl⟩ : ∃ y0 y1 y2 y3 y4 y5, y = [y0, y1, y2, y3, y4, y5] := by
    match y, this with
    | [_, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  simp only [All, baseClaims, List.forall_mem_cons, Fact.Holds, schedReg_eval, ev, cube] at key
  obtain ⟨⟨x, y, ha, hx, hn⟩, hz, e1, e2, -⟩ := key
  simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero, List.nil_append] at hx hn hz e1 e2
  generalize g.getD 0 0 = f at *
  have hzz : 4 * y4 ≠ 0 := by
    rw [show 4 * y4 = (2 * f) ^ 2 by linear_combination 4 * e1]; exact pow_ne_zero _ (mul_ne_zero two_ne hz)
  push_cast at e2
  rw [← r1]
  change IsAff (p384_ifma256_base_signed.result _ (p384_ifma256_base_signed.recoding.x params384.n k)) x y at ha
  by_cases hp : k % 2 = 1
  · have : p384_ifma256_base_signed.recoding.neg params384.n k = false := by
      simp [p384_ifma256_base_signed.recoding, Recoding.neg, makeOdd, hp]
    rw [this]
    refine ⟨x, y, by simpa [sgn] using ha, ?_⟩
    simp [baseFinish, baseFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag, hp]
    refine ⟨by simpa using hzz, ?_, ?_, ?_⟩
    · linear_combination 64 * (y4 ^ 2 + y4 * f ^ 2 + f ^ 4) * e1 - 64 * (2 * y5 + f ^ 3) * e2
    · linear_combination 4 * hx - 4 * x * e1
    · linear_combination 4 * hn - 8 * y * e2
  · have : p384_ifma256_base_signed.recoding.neg params384.n k = true := by
      simp [p384_ifma256_base_signed.recoding, Recoding.neg, makeOdd, hp]
    rw [this]
    refine ⟨x, -y, by simpa [sgn] using ha.neg, ?_⟩
    have hp' : k % 2 = 0 := by omega
    simp [baseFinish, baseFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag, hp']
    refine ⟨by simpa using hzz, ?_, ?_, ?_⟩
    · linear_combination 64 * (y4 ^ 2 + y4 * f ^ 2 + f ^ 4) * e1 - 64 * (2 * y5 + f ^ 3) * e2
    · linear_combination 4 * hx - 4 * x * e1
    · linear_combination -4 * hn + 8 * y * e2

end NistP.P384Ifma256
