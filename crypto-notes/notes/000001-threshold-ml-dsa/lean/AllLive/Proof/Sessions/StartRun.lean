import AllLive.Proof.Sessions.StartEarly
import Rime.Proof.Sessions.Base
import Common.Tools.Mean
/-! # The session game on the same draws, and the step at fixed tables -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (Key)
open scoped ENNReal
variable {G : Setting}

/-- The point of the protocol, or of the hash of FIPS 204, as a cell of the session games. -/
def lowOf : (z : Ora G.r G.κ) → Low G
  | .inl y => .f y
  | .inr x => .s x
def lowAns : (z : Ora G.r G.κ) → (lowOf z).Ans → z.Ans
  | .inl _, a => a
  | .inr _, a => a
def toLow (z : Ora G.r G.κ) : Prog (Low G) Low.Ans z.Ans := lowAns z <$> call (lowOf z)
theorem lowOf_injective : Injective (lowOf (G := G)) := by
  intro a b e; rcases a with y | x <;> rcases b with y' | x' <;> simp_all [lowOf]
instance countable_low (z : Low G) : Countable z.Ans := by
  cases z with
  | s x =>
    cases x <;> (dsimp only [Low.Ans, Point.Ans]; try infer_instance)
    rename_i u; cases u <;> (dsimp only [Use.Ans]; infer_instance)
  | under n u => cases u <;> (dsimp only [Low.Ans, Under.Ans]; infer_instance)
  | _ => dsimp only [Low.Ans]; infer_instance
theorem lazy_low {α} (p : G.Code α) : lazy (Low.law false) (p.via toLow) (fun _ => none) = lazy Ora.law p (fun _ => none) :=
  tables.1 _ _ _ _ _ Ora.law (Low.law false) lowOf lowAns p lowOf_injective fun z => by
    rcases z with y | x <;> (simp only [lowOf, lowAns, Low.law, Ora.law]; exact PMF.map_id _)

theorem sample_bind_lazy {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : PMF β) (f : β → Prog Z V α) (T : Tab V) :
    lazy ν ((sample p).bind f) T = p.bind fun b => lazy ν (f b) T := rfl
/-- The start of the session game from the dealer's draws. -/
def startOf (v : Vals G) (M : Mat) : Start G.r := ⟨(v.rho, M), fun i => (v.x i).getD 0, decide (∃ i, v.x i = none)⟩
def front0 : Front G := ⟨false, none, fun _ => none, [], []⟩
def storedRun (A : Adversary G) (seeds : G.Party → Dig) (v : Vals G) (M : Mat) : L G Bool :=
  (A (shown (eks seeds))).serve (reply (tokened byKey true)) (⟨startOf v M, eks seeds, v.table⟩, front0, .empty) >>= fun r =>
    final (tokened byKey true) false r.1 r.2
theorem stored_chance (A : Adversary G) : ENNReal.ofReal ((stored (startDealt G.r) false (tokened byKey true) false).chance A) =
    avg (unif (G.Party → Dig)) fun seeds => avg (valsLaw G) fun v => avg (unif Mat) fun M =>
      lazy (Low.law false) (storedRun A seeds v M) (fun _ => none) true := by
  rw [stored, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp only [play, begin, bind_eq, Law.bind_assoc]
  simp only [sample_bind_lazy, pure, Prog.bind]
  simp only [bind_true, Common.avg_eq_mean, startDealt, valsLaw, mean_bind', mean_pure', unif_prod (α := Rho) (β := Mat),
    mean_map', mean_bind, mean_map]
  simp only [mean_comm (each G.r.N fun i => G.r.dealtLaw i 32) (unif (G.Party → Dig))]
  simp only [mean_comm (unif Mat) (unif (G.Party → Dig))]
  simp only [mean_comm (unif Rho) (unif (G.Party → Dig))]
  simp only [mean_comm (unif Mat) (each G.r.N fun i => G.r.dealtLaw i 32)]
  simp only [mean_comm (unif Mat) (unif (G.Party → G.Party → Key))]
  rfl
end AllLive.Proof
