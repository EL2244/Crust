import Common.Tools.Verify
import Common.Tools.Prog
import Common.Tools.Law
import Common.OracleGames.Proof.Mean
/-! # Sure wins, and the zero key

A program that returns a true value under every fixed choice of its oracles does so under random oracles. Under the key
vector 0 anyone signs: with `z = 0` and no hint the verifier recomputes `w₁ = 0`, whatever the challenge. The controls use
both facts. -/
noncomputable section
namespace ShortLived.Witness
open Common Classical Function
variable {Q α β : Type} {R : Q → Type} (g : (x : Q) → R x)

theorem fixed_bind (p : Prog Q R α) (f : α → Prog Q R β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_pure (a : α) : fixed g (pure a : Prog Q R α) = .pure a := rfl
theorem fixed_sample (p : PMF α) : fixed g (sample p : Prog Q R α) = p := PMF.bind_pure p
theorem fixed_call (x : Q) : fixed g (call x) = .pure (g x) := rfl
theorem fixed_map (p : Prog Q R α) (f : α → β) : fixed g (f <$> p) = (fixed g p).bind fun a => .pure (f a) :=
  fixed_bind g p _

/-- What is sure under each fixed choice of the oracles is sure under random oracles. -/
theorem sure [∀ z, Countable (R z)] (ν : (z : Q) → PMF (R z)) {p : Prog Q R Prop} (h : ∀ g, fixed g p = .pure True) :
    (lazy ν p (fun _ => none) True).toReal = 1 := by
  have := averaged Q Unit Prop R ν (.ret ()) p (fun _ => 1) ind fun g => by
    rw [h g]; exact le_of_eq ((mean_const (fixed g (.ret ())) 1).trans (by rw [← ind_pos trivial]; exact (mean_pure True ind).symm))
  have e : lazy ν p (fun _ => none) True = 1 :=
    le_antisymm (PMF.coe_le_one _ _) ((mean_const _ 1).symm.le.trans (this.trans (mean_ind_true _).le))
  rw [e]; rfl

section Zero
variable {M : Type → Type 1} [Monad M]
/-- A signature under the key vector 0, from three calls of the hash. -/
def zeroSig (hash : Bytes → M Out) (a : Rho × Mat) (msg : Bytes) : M Sig := do
  let mu ← digest hash (PK.of a 0) msg
  pure ⟨take 48 (← hash (mu ++ w1Encode 0)), 0, fun _ => false⟩
end Zero
/-- The same for a fixed hash function. -/
def muAt (H : Bytes → Out) (k : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H k.encode) ++ msg))
def zeroAt (H : Bytes → Out) (a : Rho × Mat) (msg : Bytes) : Sig :=
  ⟨take 48 (H (muAt H (PK.of a 0) msg ++ w1Encode 0)), 0, fun _ => false⟩

theorem w1At_zero (a : Rho × Mat) (ct : Bytes) (o : Out) : w1At (PK.of a 0) ⟨ct, 0, fun _ => false⟩ o = 0 := by
  have h : scaleUp (high 0) = 0 := by funext i; simp [scaleUp, high_form, modpm]
  funext i
  rw [w1At_eq]
  simp only [PK.of, h, app_zero, scale_zero, sub_zero, Pi.zero_apply]
  simp [useHint_form, decompose_form, modpm, q]

variable {g} {hash : Bytes → Prog Q R Out} {H : Bytes → Out} (e : ∀ x, fixed g (hash x) = .pure (H x))
include e
theorem fixed_digest (k : PK) (msg : Bytes) : fixed g (digest hash k msg) = .pure (muAt H k msg) := by
  simp only [digest, fixed_bind, e, PMF.pure_bind, fixed_pure, muAt]
theorem fixed_recompute (k : PK) (msg : Bytes) (s : Sig) :
    fixed g (recompute hash k msg s) = .pure (muAt H k msg, w1At k s (H s.ct), sampleInBall (H s.ct)) := by
  simp only [recompute, fixed_bind, fixed_digest e, e, PMF.pure_bind, fixed_pure]; rfl
theorem fixed_zeroSig (a : Rho × Mat) (msg : Bytes) : fixed g (zeroSig hash a msg) = .pure (zeroAt H a msg) := by
  simp only [zeroSig, fixed_bind, fixed_digest e, e, PMF.pure_bind, fixed_pure, zeroAt]
/-- The stock verifier takes the signature under the zero key. -/
theorem accepts_zero (a : Rho × Mat) (msg : Bytes) :
    fixed g (accepts hash 55 (PK.of a 0) msg (zeroAt H a msg)) = .pure True := by
  have z : size (centred (0 : Vec 5 Fq)) < 524288 - 196 := by
    rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
  simp only [accepts, verify, fixed_bind, fixed_recompute e, e, PMF.pure_bind, fixed_pure]
  congr 1
  simp only [zeroAt, w1At_zero, z, weight]
  simp
end ShortLived.Witness
