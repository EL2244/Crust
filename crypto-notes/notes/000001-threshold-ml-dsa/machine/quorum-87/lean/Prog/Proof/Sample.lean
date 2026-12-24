import Prog.Proof.Mul
import Prog.Proof.Expand
import Prog.Proof.Sample1
import Prog.Code.Parts
/-! Contracts of SampleInBall. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
variable (O : Oracle)

theorem sib_swaps (ct : Bytes) : ∃ sg l, l.length ≤ 60 ∧ (∀ n, n < l.length → l.getD n 0 ≤ 196 + n) ∧
    ∀ k, k < 256 → (sib O ct).coeff k = swaps sg l 60 k :=
  ⟨_, _, (accepted_inv _ 376).1, (accepted_inv _ 376).2, fun _ hk =>
    sib_coeff O (s := (stream O .shake256 ct 384).toArray) (by simp [length_stream]) rfl hk⟩
theorem sib_tern (ct : Bytes) : Tern (sib O ct).coeff := fun k hk => by
  obtain ⟨sg, l, _, _, h⟩ := sib_swaps O ct
  rw [h k hk]
  rcases swaps_tern sg l 60 k with e | e | e <;> rw [e] <;> decide

theorem coefs_toq {c : Vec} {C : Sig.NP Int} (h : Res c 256 C.coeff) : Coefs c 1 fun _ => toq C :=
  Is.congr h fun k hk => by
    show _ = (coef (toq C) (k % 256)).toNat
    rw [Sig.Assemble.coef_toq, Nat.mod_eq_of_lt hk]
theorem ballt.spec (c ct : Vec) (hc : c.size = 256) (ht : ct.size = 64) :
    ballt.Does O [] [c, ct] fun _ out => IsC (out 0) (sib O ct.toList) := by
  vc_start
  vc_step 1
  have hq := coefs_toq h_ball
  vc
  exact h_ntt
end Threshold.Code
