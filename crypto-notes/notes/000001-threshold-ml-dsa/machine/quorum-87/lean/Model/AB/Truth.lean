import Model.AB.TrA2
import Model.AB.TrB
set_option linter.unusedSectionVars false
/-! Entries on the line are true shares, so legal arguments are true values. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ : Tb} (A : At c h s σ z τ)
include A
variable {n b : Nat} {r : VS} {c0 B V} (e : s.runs[n]? = some r) (bk : σ.blk n = some b) (hB : Bat c.E c.k σ z n b r c0 B V)
include e bk hB
theorem At.ld : Ld c (flat h) s σ z n r :=
  let ⟨m, _, k', x, p, _, _, _, _, _, _, a, b, d, _, f⟩ := A.loads (A.r.blk n _ bk).1 e (by rw [hB.kind]; decide)
  ⟨m, k', x, p, a, b, d, f⟩
theorem At.load {i ρ K} (hw : WL c (flat h) n i (.load ρ K)) : ρ = c.k.rho ∧ K = 32 := tb_load A e hB (A.ld e bk hB) hw
theorem At.psi {i I M} (hw : WL c (flat h) n i (.psi I M)) : Shape I ∧ phNo I < min nPh (V.vt.length / 3) ∧ Fresh ((flat h).Formed n) I M := by
  rw [hB.pub.2.1]; exact tb_psi A e hB hw
theorem At.v {i st I L} (hw : WL c (flat h) n i (.v st I L)) :
    st = (tab 3840 fun m => (B.d.sh m : FP)) ∧ ∃ i' M v tr μ x, ∃ o : List (Sig.NP Int × Sig.NP Int), z.1.h.kr.e = some x ∧
      (flat h).Formed n i' (.psi I M) v ∧ look τ (c.k.key c.E x).pk = some tr ∧ look τ (bytesOf tr ++ M) = some μ ∧
      SeedT c.E τ (c.E.xa c.k.rho) μ (psiOf B I) ((nonces I).map fun a m => B.w c.E c.k a m + V.kn a m) (o.map some) ∧
      L = V.rows I (flatP o) := tb_v A e hB (A.ld e bk hB) hw
theorem At.row {i G I L} (hw : WL c (flat h) n i (.row G I L)) : G = V.partySlot B i ∧ Tested ((flat h).Formed n) I ∧
    ∀ cs, (∀ j st L' v, (flat h).Formed n j (.v st I L') v → L' = V.rows I cs) → L = V.opens c.k B I cs := tb_row A e hB (A.ld e bk hB) hw
theorem At.chk {i G I l ys} (hw : WL c (flat h) n i (.chk G I l ys)) : G = V.partySlot B i ∧ l < (nonces I).length ∧ Tested ((flat h).Formed n) I :=
  tb_chk A e hB hw
theorem At.gate {i I l y} (hw : WL c (flat h) n i (.key I l y)) : l < 2 * (nonces I).length ∧ Tested ((flat h).Formed n) I := tb_gate A e hB hw

end E2E.AB
