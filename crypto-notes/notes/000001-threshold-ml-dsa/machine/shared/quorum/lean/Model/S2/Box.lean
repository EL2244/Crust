import Model.S2.Box1
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec}

section
variable {e₁ e₂ e₃ : Rat} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃)
include h₁ h₂ h₃ in
theorem fac_one (q np d : Nat) : 1 ≤ facB e₁ e₂ e₃ q np d :=
  one_mul2 (one_mul2 (one_pw (one_add h₁) _) (one_pw (one_add h₂) _)) (one_pw (one_add h₃) _)
theorem p_nn (M : Nat) : (0 : Rat) ≤ w256 + M * w384 := Rat.add_nonneg w256_nn (cast_nn _ w384_nn)
theorem fac_add (q np d x y : Nat) :
    facB e₁ e₂ e₃ q (np + x) (d + y) = (1 + e₁) ^ y * ((1 + e₂) ^ (2 * x) * (1 + e₃) ^ y * facB e₁ e₂ e₃ q np d) := by
  unfold facB
  rw [← Nat.add_assoc, Nat.mul_add, pw_add, pw_add (1 + e₂), pw_add (1 + e₃)]; grind
theorem fac_qry (q np d : Nat) : facB e₁ e₂ e₃ (q + 1) np d = (1 + e₁) * ((1 + e₁) * facB e₁ e₂ e₃ q np d) := by
  unfold facB
  rw [show 2 * (q + 1) + d = 2 * q + d + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]; grind
end

theorem U_weight {s : ISt K} {g : Gh K} {k : SB.KS K} {h : BH K} {c o : Nat} (H : SB.Full cd h s g k c o) (hu : ∀ x ∈ R.pts, ¬ Unread s x)
    (Ψ : Fam R) : U s g k (fun r => (tabs (univ Big) R.y0 zs).E fun t => Skel.lsum R.uB fun b =>
      (if look r.1.ro (R.pt b) = look (ovl R.pts s) (R.pt b) then 0 else 1) * (Ψ t b * Ψ t b)) ≤
      (w256 + s.names.length * w384) * Nf (univ Big) zs Ψ := by
  rw [U_E]
  unfold Nf Reg.nrm
  rw [← E_mul_left]
  refine E_mono _ fun t => ?_
  rw [U_lsum, ← Skel.lsum_mul_left]
  refine lsum_le fun b _ => ?_
  have e : (fun r : RS K => (if look r.1.ro (R.pt b) = look (ovl R.pts s) (R.pt b) then (0 : Rat) else 1) * (Ψ t b * Ψ t b)) =
      fun r => (Ψ t b * Ψ t b) * (if look r.1.ro (R.pt b) = look (ovl R.pts s) (R.pt b) then (0 : Rat) else 1) :=
    funext fun r => Rat.mul_comm _ _
  rw [e, U_smul, Rat.mul_comm]
  exact Rat.mul_le_mul_of_nonneg_right (U_diff H (pt_mem b) (hu _ (pt_mem b))) (fam_sq _)

end E2E.S2.Bx
