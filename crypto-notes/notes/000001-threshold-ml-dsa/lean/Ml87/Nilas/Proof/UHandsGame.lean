import Ml87.Nilas.Proof.UHandsLive
import Ml87.ShortLived.Proof.ManySimLate
-- A copy of `Nilas.Proof.UHandsGame` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the two games on one family of oracles

The left game is `worth n (ofRun u) none u (u + 1) (u + 1)`; the right game is `worth n ∅ none u u (u + 1)` with the real
signers drawing their shares at their keys' requests (`ShortLived.Many.hybT_late`). -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable (P : Params) (I : SigScheme Bytes fun _ => Out) (U : ℕ) (W : Widths)

/-- The signers of the right game. -/
def manyHostL (s : ℕ) (x : Many.Move (Pad P.b) (Mat × Pad P.b)) (t : Signers P) : Prg (x.Reply × Signers P) :=
  (fun r => (r.1, t.1, r.2)) <$> Many.simHostL (signer P) U t.1 (Many.makeLate (signer P) W s) x t.2
theorem hybTL_on (s : ℕ) (𝒜 : Many.Judged (signer P)) : Pr (Many.hybTL (signer P) W U s 𝒜) =
    (Game.on (fun _ => unif Out) (manyFirst P) (manyHostL P U W s) fun o _ => pure (decide o.1)).chance 𝒜 := by
  rw [chance_on, Pr, Ladder.law_eq_lazy, ← lazy_decide]
  refine congrArg (fun p => (lazy (fun _ => unif Out) p (fun _ => none) true).toReal) ?_
  unfold Many.hybTL play manyFirst
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg (sample (unif (Rho × Mat)) >>= ·) (funext fun a => ?_)
  have e := serve_const (fun (c : Rho × Mat) x st => Many.simHostL (signer P) U c (Many.makeLate (signer P) W s) x st) a (𝒜 a) .empty
  refine Eq.trans ?_ (congrArg (· >>= fun r => pure (decide r.1.1)) e).symm
  simp only [Functor.map_map, bind_pure_comp]
def belowL (s : ℕ) {α : Type} (p : Low P I α) (t : Signers P) : Prog (All P I) (All.Ans P I) (α × Signers P) :=
  p.serve (under (Local.Ans P I) (manyHostL P U W s)) t
def startAtL (n : ℕ) (grp : Option (ℕ × ℕ)) (s : ℕ) :
    Prog (All P I) (All.Ans P I) (((Rho × Mat) × List I.PK) × Desk P I U × Signers P) :=
  second (manyFirst P) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> belowL P I U W s (first P I U n grp y.1) y.2
def stepAtL (J : Set (Handle P U)) (pick start s : ℕ) (x : Move P I) (e : Desk P I U × Signers P) :
    Prog (All P I) (All.Ans P I) (x.Reply × Desk P I U × Signers P) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> belowL P I U W s (host P I J pick start x e.1) e.2
def endAtL (n s : ℕ) (o : Output I) (e : Desk P I U × Signers P) : Prog (All P I) (All.Ans P I) Bool :=
  (fun r => decide r.1.1) <$> belowL P I U W s (last P I n o e.1) e.2
/-- The right game, as one game on all oracles. -/
theorem worthL_on (n J grp pick start s) (𝒜 : Adversary P I) : worth P I U W n J grp pick start s 𝒜 =
    (Game.on (laws (Local.law P I) fun _ => unif Out) (startAtL P I U W n grp s) (stepAtL P I U W J pick start s)
      (endAtL P I U W n s)).chance 𝒜 := by
  rw [worth, Many.hybT_late, hybTL_on, comp_on]
  rfl
end Nilas.U.Hands
