import Graupel.Flat.Proof.Outer.Base
open Common.Hop
/-! # Flat Graupel: the game with random functions, as code on its oracles -/
noncomputable section
namespace Graupel.Flat.Outside
open Classical Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
def cell (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
def tabled (c : PrfCall) : Prog Cell Cell.Ans c.Ans := call (Sum.inr c)
/-- Openers of the coin are fresh draws. -/
def renewed : (c : PrfCall) → Prog Cell Cell.Ans c.Ans
  | (_, .coins _ _ .opener _) => sample (unif Opener)
  | c => call (Sum.inr c)
abbrev Hashed (E : Evaluator) := List (HashInput E)
/-- The point of the hash of FIPS 204 at y. -/
abbrev pointH (y : Bytes) : Oracle := .inl (.inner (.inl (.H y)))
def mu (pk : PK) (m : Bytes) : Prog Cell Cell.Ans Bytes := digest (fun x => cell (pointH x)) pk m
def others (f : Forgery types) (w : Log (scheme F T N)) : List Bytes := w.events.filterMap fun
  | .step _ _ (.inl (.sign r)) (.keyShares _) _ => if r.msg = f.msg then none else some r.msg | _ => none
def closing (strict b : Bool) (f : Forgery types) (g : Scene F T N (Hashed E)) : Prog Cell Cell.Ans Bool :=
  mu g.1.1.pub.pk f.msg >>= fun own => (others F T N f g.1.1).mapM (mu g.1.1.pub.pk) >>= fun os =>
    pure (b && decide (Apart F g.2.2 ∧ (strict → own ∉ os)))
def ends (strict : Bool) (f : Forgery types) (g : Scene F T N (Hashed E)) : Prog Cell Cell.Ans Bool :=
  verdict F T N cell f (conf F T N g) >>= fun b => closing F T N strict b f g
def plain (strict : Bool) : Game (Given E) (Moves F T N) (Forgery types) :=
  .on Cell.dist (opening F T N C cell []) (host F T N cell (listing F C cell renewed)) (ends F T N strict)
theorem via_mapM {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (f : α → Prog Z V β) :
    ∀ l : List α, (l.mapM f).via r = l.mapM fun a => (f a).via r
  | [] => rfl
  | a :: l => by simp only [List.mapM_cons, Hop.via_bind, via_mapM r f l, Hop.via_pure]
theorem ideal_eq (strict : Bool) : ideal F T N C strict = plain F T N C strict := by
  let r (z : Cell) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr z)
  have e₁ : (fun z => (cell z).via r) = fun z => call (Sum.inr (Sum.inl z)) := rfl
  have e₂ : (fun c => (renewed c).via r) = freshly := funext fun c => by rcases c with ⟨_, _ | ⟨_, _, _ | _, _⟩⟩ <;> rfl
  unfold ideal plain playing Game.on lower
  dsimp only
  congr 1
  · funext x s
    refine Eq.trans ?_ (host_via F T N cell _ r x s).symm
    simp only [listing_via, e₁, e₂]; rfl
  · funext f g
    simp only [ends, closing, Hop.via_bind, verdict_via, via_mapM, Hop.via_pure]
    rfl
end Graupel.Flat.Outside
