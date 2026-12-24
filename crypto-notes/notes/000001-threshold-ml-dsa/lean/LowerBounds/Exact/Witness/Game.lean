import LowerBounds.Exact.Proof.Game
/-! # Witnesses: the game can be won, and its log counts

Under a constant hash the verifier accepts one fixed signature on every message. A forger that gives no message wins with
it surely, and a forger that first gives its message to an attempt never wins the ordinary game. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Common

/-- A constant hash, and a signature that it lets pass. -/
def flatHash : Bytes → Out := fun _ _ => 0
def flatSig : Sig := ⟨take 48 fun _ => 0, 0, fun _ => false⟩
/-- The forger that gives no message, and the forger that first gives its message to an attempt. -/
def idle (e : Rho → Mat) (full : Bool) : Forger (plainWorld flatHash e) full := fun _ => pure ([], flatSig)
def echo (e : Rho → Mat) (full : Bool) : Forger (plainWorld flatHash e) full := fun _ =>
  call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Shown) (Sum.inr []) >>= fun _ => pure ([], flatSig)

theorem flat_accepts (e : Rho → Mat) (full : Bool) (pk : (Rho × Mat) × Vec 6 Fq) (m : Bytes) :
    ((stock (plainWorld flatHash e) full 0).verify pk m flatSig : Plain Prop) = pure True := by
  show (pure ((size (centred (0 : Vec 5 Fq)) < 524288 - 196 ∧ flatSig.ct = take 48 (flatHash _)) ∧ weight flatSig.h ≤ 55) :
    Plain Prop) = _
  congr 1
  refine eq_true ⟨⟨?_, by simp only [flatSig]; congr 1⟩, by simp [weight, flatSig]⟩
  have : size (centred (0 : Vec 5 Fq)) = 0 := by simp [size, centred]
  omega

theorem idle_wins (e : Rho → Mat) (full strong : Bool) : law (game (plainWorld flatHash e) full strong (idle e full)) = PMF.pure True := by
  refine (law_bind _ _).trans ((congrArg _ (funext fun k => ?_)).trans (PMF.bind_const _ _))
  show law (((stock (plainWorld flatHash e) full 0).verify k.1 [] flatSig : Plain Prop) >>= fun v => pure (v ∧ _)) = _
  rw [flat_accepts e full k.1 [], prog_pure_bind, law_pure]
  cases strong <;> simp

theorem echo_loses (e : Rho → Mat) (full : Bool) : law (game (plainWorld flatHash e) full false (echo e full)) = PMF.pure False := by
  refine (law_bind _ _).trans ((congrArg _ (funext fun k => ?_)).trans (PMF.bind_const _ _))
  show law (((attempt (fixedHash flatHash) k.2.1.2 k.2.2 (muOf flatHash k.2.1 (image k.2.1.2 k.2.2) []) >>= fun r =>
    pure (r, [(([] : Bytes), r.2)])) >>= fun r => pure ((([] : Bytes), flatSig), r.2)) >>= fun x =>
      ((stock (plainWorld flatHash e) full 0).verify k.1 x.1.1 x.1.2 : Plain Prop) >>= fun v =>
        pure (v ∧ x.1.1 ∉ x.2.map Prod.fst)) = _
  simp only [prog_bind_assoc, prog_pure_bind, law_bind, law_pure]
  simp [PMF.bind_const]

end LowerBounds.Exact
