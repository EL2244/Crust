import Gyre.Async.Proof.Arith.AheadRun
import Gyre.Async.Proof.Circuit.Base
import Gyre.Async.Proof.Circuit.ForwardRound
import Gyre.Async.Statement.Circuit.Online
import Gyre.Online.Main
open Gyre.Async.Arith Common
noncomputable section
namespace Gyre.Async.Circuit.Same
open Classical Finset
variable {n : ℕ} (H : Bytes → Out)

theorem app_eq (A : Arith.Mat) (v : Vec 5 Fq) : A.app v = Common.Mat.app A v := rfl
theorem ball_eq (o : Out) : Arith.sampleInBall o = fun k => ((Common.sampleInBall o k : ℤ) : Fq) := by
  funext k
  unfold Arith.sampleInBall Common.sampleInBall
  generalize List.drop 8 (List.ofFn o) = l
  rfl
theorem scale_eq (c : Fin 256 → ℤ) (v : Vec n Fq) : Arith.scale (fun k => (c k : Fq)) v = Common.scale c v := rfl
theorem norm_eq (v : Vec n Fq) : infNorm v = Common.size (Common.centred v) := rfl
theorem high_eq (t : Vec 6 Fq) (i : Fin (6 * 256)) : (Common.high t i).val = Arith.high (t i) := by
  have h : (t i).val < 8380417 := ZMod.val_lt _
  refine Nat.mod_eq_of_lt (?_ : Arith.high (t i) < 1024)
  (rewrite [Arith.high_fun]; beta_reduce; unfold modpm)
  split_ifs <;> omega
theorem up_eq (t : Vec 6 Fq) : (fun i => (Arith.high (t i) * 2 ^ 13 : Fq)) = Common.scaleUp (Common.high t) :=
  funext fun i => by rw [Common.scaleUp, high_eq]
theorem encode_eq (rho : Seed) (A : Arith.Mat) (t : Vec 6 Fq) : pkEncode rho t = (Common.PK.of (rho, A) t).encode := by
  simp only [pkEncode_form, Common.PK.encode_form, Common.PK.of, high_eq]
theorem mu_eq (rho : Seed) (A : Arith.Mat) (t : Vec 6 Fq) (m : Bytes) :
    muOf H rho t m = Gyre.Online.muOf H (.of (rho, A) t) m := by
  rw [muOf, encode_eq rho A]
  rfl
theorem ct_eq (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : ctOf H mu w1 = Gyre.Online.ctOf H mu w1 := rfl
theorem low_eq (t : Vec 6 Fq) : low t = Common.modq (Common.low t) := rfl
theorem carry_eq (o : Out) (t : Vec 6 Fq) (k : Fin (6 * 256)) :
    (Arith.scale (Arith.sampleInBall o) (low t) k).valMinAbs = Common.scale (Common.sampleInBall o) (Common.low t) k := by
  have h := Common.abs_scale_challenge o (Common.low t) 4096 (fun i => by
    have := Common.size_le_iff_abs.1 (Common.size_low_le t) i
    exact_mod_cast this) k
  rw [abs_le] at h
  rw [ball_eq, scale_eq, low_eq, ← Common.modq_scale]
  exact centred rfl (by omega) (by omega)
theorem accepts_iff (o : Out) (t : Vec 6 Fq) (v : View) :
    accepts t (Arith.sampleInBall o) v ↔ Gyre.Online.Passes t (Common.sampleInBall o) v := by
  simp only [accepts, Gyre.Online.Passes, carry_eq]
theorem x_eq (A : Arith.Mat) (xi : Vec 5 Fq) (U : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : xOf A xi U u = Gyre.Online.scaled A xi U u := by
  funext k
  have e : A.app (yOf xi) = Common.Mat.app A fun i => (((xi i).val / 8 : ℕ) : Fq) - 523776 := rfl
  rw [xOf, Gyre.Online.scaled, e]
  simp [const, mul_add]
theorem w1_eq (d x : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : w1Of d x u = Gyre.Online.rounded d x u := rfl
theorem hidden_eq (A : Arith.Mat) (m : Common.Pair) :
    A.app (Common.modq m.1) - Common.modq m.2 = Gyre.Online.maskSample A m := by
  rw [Gyre.Online.maskSample, Common.image, Common.modq_neg, sub_eq_add_neg]
  rfl
theorem sig_eq (A : Arith.Mat) (t : Vec 6 Fq) (m ct : Bytes) (o : Out) (v : View) (l : Vec 5 ℤ) :
    pair (sigOf A t m ct (Arith.sampleInBall o) v (Common.modq l)) =
      (m, Gyre.Online.signature A t ct (Common.sampleInBall o) v l) := by
  simp only [pair, sigOf, Gyre.Online.signature, up_eq, ball_eq, scale_eq, app_eq, Common.highBits_form]
  rfl
theorem pair_injective : Function.Injective pair := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
  simp only [pair, Prod.mk.injEq, Common.Sig.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl
theorem sig_back (A : Arith.Mat) (t : Vec 6 Fq) (m ct : Bytes) (o : Out) (v : View) (l : Vec 5 ℤ) :
    sigOf A t m ct (Arith.sampleInBall o) v (Common.modq l) = (fun σ : Common.Sig => (⟨m, σ.ct, σ.z, σ.h⟩ : Forgery))
      (Gyre.Online.signature A t ct (Common.sampleInBall o) v l) := by
  have h := sig_eq A t m ct o v l
  generalize Gyre.Online.signature A t ct (Common.sampleInBall o) v l = σ at h ⊢
  generalize sigOf A t m ct (Arith.sampleInBall o) v (Common.modq l) = f at h ⊢
  exact pair_injective h
theorem pure_and (p p' b : Prop) [Decidable p] [Decidable p'] [Decidable b] :
    PMF.pure (decide p && decide p' && decide b) true = PMF.pure (p ∧ p') True * Common.ind b := by
  by_cases h : p <;> by_cases h' : p' <;> by_cases hb : b <;> simp [h, h', hb, Common.ind]
theorem verify_eq (rho : Seed) (A : Arith.Mat) (t : Vec 6 Fq) (f : Forgery) (b : Prop) [Decidable b] :
    probH H (verify rho A t f >>= fun r => pure (r && decide b)) =
      Gyre.Online.valid H (.of (rho, A) t) (pair f) * Common.ind b := by
  rw [Gyre.Online.valid, Gyre.Online.accepts_fixed, Gyre.Online.law_pure]
  unfold verify Arith.verify Arith.recompute probH
  simp only [bind_assoc, pure_bind, distH_call_bind, distH_pure, up_eq, encode_eq rho A, ball_eq, scale_eq, app_eq, norm_eq]
  exact pure_and _ _ _
end Gyre.Async.Circuit.Same
