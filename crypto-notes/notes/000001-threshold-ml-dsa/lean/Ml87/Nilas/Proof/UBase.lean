import Ml87.Nilas.Proof.UPlan
import Ml87.ShortLived.Proof.Until
import Ml87.Nilas.Proof.Steps.LateBase
import Ml87.ShortLived.Proof.ManyLate
-- A copy of `Nilas.Proof.UBase` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The layer and the signers as one game on fixed tables -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable (P : Params) (I : SigScheme Bytes fun _ => Out) (U : ℕ) (W : Widths)

/-- The signers, with the seed and the matrix. -/
abbrev Signers := (Rho × Mat) × Many.Desk (signer P)
def manyFirst : Prg ((Rho × Mat) × Signers P) := do let a ← sample (unif (Rho × Mat)); pure (a, a, .empty)
def manyHost (s : ℕ) (x : Many.Move (Pad P.b) (Mat × Pad P.b)) (t : Signers P) : Prg (x.Reply × Signers P) :=
  (fun r => (r.1, t.1, r.2)) <$> Many.simHost (signer P) U t.1 (Many.Plan.makeAt (signer P) W s) x t.2
theorem hybT_on (s : ℕ) (𝒜 : Many.Judged (signer P)) : Pr (Many.Plan.hybT (signer P) W U s 𝒜) =
    (Game.on (fun _ => unif Out) (manyFirst P) (manyHost P U W s) fun o _ => pure (decide o.1)).chance 𝒜 := by
  rw [chance_on, Pr, Ladder.law_eq_lazy, ← lazy_decide]
  refine congrArg (fun p => (lazy (fun _ => unif Out) p (fun _ => none) true).toReal) ?_
  unfold Many.Plan.hybT play manyFirst
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg (sample (unif (Rho × Mat)) >>= ·) (funext fun a => ?_)
  have e := serve_const (fun (c : Rho × Mat) x st => Many.simHost (signer P) U c (Many.Plan.makeAt (signer P) W s) x st) a (𝒜 a) .empty
  refine Eq.trans ?_ (congrArg (· >>= fun r => pure (decide r.1.1)) e).symm
  simp only [Functor.map_map, bind_pure_comp]

/-- All oracles: the private points and `H`. -/
abbrev All := Local P I ⊕ Bytes
abbrev All.Ans : All P I → Type := Two (Local.Ans P I) fun _ => Out
instance : (z : All P I) → Countable (All.Ans P I z)
  | .inl (.inl (.h _)) | .inl (.inl (.list _)) | .inl (.inl (.share ..)) | .inl (.inl (.key ..)) | .inl (.inl (.turn _))
  | .inl (.inl (.nonce ..)) | .inl (.inl (.spin ..)) | .inl (.inr (.inl _)) | .inl (.inr (.inr (.share .., _)))
  | .inl (.inr (.inr (.nonce .., _))) | .inr _ => inferInstance
/-- The layer's code with the signers below it. -/
def below (s : ℕ) {α : Type} (p : Low P I α) (t : Signers P) : Prog (All P I) (All.Ans P I) (α × Signers P) :=
  p.serve (under (Local.Ans P I) (manyHost P U W s)) t
def startAt (n : ℕ) (grp : Option (ℕ × ℕ)) (s : ℕ) :
    Prog (All P I) (All.Ans P I) (((Rho × Mat) × List I.PK) × Desk P I U × Signers P) :=
  second (manyFirst P) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> below P I U W s (first P I U n grp y.1) y.2
def stepAt (J : Set (Handle P U)) (pick start s : ℕ) (x : Move P I) (e : Desk P I U × Signers P) :
    Prog (All P I) (All.Ans P I) (x.Reply × Desk P I U × Signers P) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> below P I U W s (host P I J pick start x e.1) e.2
def endAt (n s : ℕ) (o : Output I) (e : Desk P I U × Signers P) : Prog (All P I) (All.Ans P I) Bool :=
  (fun r => decide r.1.1) <$> below P I U W s (last P I n o e.1) e.2
/-- The chance of the verdict, as one game on all oracles. -/
theorem worth_on (n J grp pick start s) (𝒜 : Adversary P I) : worth P I U W n J grp pick start s 𝒜 =
    (Game.on (laws (Local.law P I) fun _ => unif Out) (startAt P I U W n grp s) (stepAt P I U W J pick start s)
      (endAt P I U W n s)).chance 𝒜 := by
  rw [worth, hybT_on, comp_on]
  rfl

/-! ## At a fixed table -/
variable {P I} (γ : (z : All P I) → All.Ans P I z) (s : ℕ) {α β : Type}
/-- The distribution of the layer's code at the table `γ`. -/
def ran (p : Low P I α) (t : Signers P) : PMF (α × Signers P) := fixed γ (below P I U W s p t)
theorem ran_pure (a : α) (t) : ran U W γ s (pure a) t = .pure (a, t) := rfl
theorem ran_bind (p : Low P I α) (f : α → Low P I β) (t) :
    ran U W γ s (p >>= f) t = (ran U W γ s p t).bind fun y => ran U W γ s (f y.1) y.2 :=
  (congrArg (fixed _) (Law.serve_bind p f t)).trans (fixed_bind ..)
theorem ran_map (p : Low P I α) (f : α → β) (t) : ran U W γ s (f <$> p) t = (ran U W γ s p t).map fun y => (f y.1, y.2) :=
  ran_bind U W γ s p _ t
theorem ran_sample (q : PMF α) (t) : ran U W γ s (sample q : Low P I α) t = q.map (·, t) := rfl
theorem ran_many (x) (t) : ran U W γ s (many P I x) t = fixed (fun y => γ (.inr y)) (manyHost P U W s x t) :=
  (congrArg (fixed _) (bind_pure _)).trans (fixed_second ..)
theorem ran_side (z) (t) : ran U W γ s (side P I z) t = .pure (γ (.inl z), t) := rfl
end Nilas.U
