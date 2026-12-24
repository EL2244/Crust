import Sylvanite.Spec.Lemmas.Math.PkCert.CertMore
import Sylvanite.Spec.Lemmas.Math.PkCert.Tables
import Sylvanite.Spec.Lemmas.Math.Privacy.Embed
import Sylvanite.Spec.Protocol
import Sylvanite.Spec.Lemmas.Eqns.Spec.Protocol
/-!
Including degree-d ring elements into degree N = s·d: coefficients at indices not divisible by s vanish, and embedding
norms and squared vector norms are preserved.
-/
namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset Matrix

theorem coeff_incl {A : Type} [CommRing A] [Nontrivial A] {N s d : ℕ} [NeZero N] [NeZero d]
    (h : N = s * d) (hs : 0 < s) (a : Neg A d) (j : Fin N) (hj : ¬ s ∣ j) :
    coeff (incl h a) j = 0 := by
  rw [incl, evalAt_eq_sum, map_sum, Finset.sum_apply]
  refine sum_eq_zero fun k _ => ?_
  have e := coeff_x_pow (A := A) (pos h ⟨0, hs⟩ k) j
  rw [if_neg (by rintro rfl; exact hj ⟨k, by simp [pos]⟩)] at e
  simp only [pos, zero_add, pow_mul] at e
  rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, Pi.smul_apply, e, smul_zero]

variable {P : Params}

theorem s_pos (P : Params) : 0 < P.s :=
  Nat.pos_of_ne_zero fun e => NeZero.ne P.N (by rw [P.hN, e, zero_mul])

namespace KeyCert
theorem norm_tz (k : ℕ) :
    ‖emb _ (root_pow k) P.tz‖ = ‖emb _ (root_pow (N := P.d) (k % P.d)) P.t‖ := by
  rw [Params.tz, Params.incl, Privacy.emb_incl]
  congr 3
  rw [root_pow_s P.hN, root_mod]

theorem le_of_sq_le {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (abs_le_of_sq_le_sq' h hb).2

theorem nsqV_incl (k : P.Blk → P.Rd) : nsqV (fun b => P.incl (k b)) = nsqV k := by
  simp only [nsqV, Params.incl, Privacy.nsq_incl]

end KeyCert
end Sylvanite.Math.PkCert
