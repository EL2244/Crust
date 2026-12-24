import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Witness.Runs.Pass
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type}

def shapeSent (m : Outgoing G O) : Outgoing G Unit := { echo := m.echo, spread := m.spread, step := m.step }
def shape : PartySteps G O Q R β → PartySteps G Unit Q R β
  | .done b => .done b
  | .fail => .fail
  | .send m k => .send (shapeSent m) fun r l => shape (k r l)
  | .ask x k => .ask x fun y => shape (k y)

theorem shape_bind (p : PartySteps G O Q R α) (f : α → PartySteps G O Q R β) : shape (p.bind f) = (shape p).bind fun a => shape (f a) := by
  induction p with
  | done a => rfl
  | fail => rfl
  | send m k ih => simp only [PartySteps.bind, shape, ih]
  | ask x k ih => simp only [PartySteps.bind, shape, ih]

theorem shape_bind' (p : PreCommit G α) (f : α → PreCommit G β) : shape (p >>= f) = (shape p).bind fun a => shape (f a) :=
  shape_bind p f

theorem shape_after (p : PartySteps G O Q R β) : ∀ γ, shape (p.after γ) = (shape p).after γ := by
  intro γ
  induction γ generalizing p with
  | nil => rw [PartySteps.after_nil, PartySteps.after_nil]
  | cons r γ ih =>
    cases p with
    | send m k => simp only [PartySteps.after_fly_cons, shape]; exact ih _
    | done b => simp [shape]
    | fail => simp [shape]
    | ask x k => simp [shape]

variable (t : Task G)
def shapeShows (P : Plan) : Program Affine β → (Bool → ℕ) → List OpenedRelation → ℕ → PartySteps G Unit Empty (fun _ => Unit) (β × List OpenedRelation × ℕ)
  | .done b, _, seen, n => .done (b, seen, n)
  | .fail, _, _, _ => .fail
  | .step c k, at', seen, n => let m := assign c at'; let l := List.zipWith (fun c r => (c.pairs, c.v - r)) c m.1
    .send {} fun r _ => let y := (List.range l.length).map fun j => (r.sum j).1
      shapeShows P (k (List.zipWith (fun r y => (y, r + y • (1 : Affine))) m.1 y)) m.2 (seen ++ l.zip y) (n + 1)

theorem shape_shows (P : Plan) (i : Party G) : ∀ (F : Program Affine β) (at' : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ)
    (x : PartyState G → Message G), shape (P.openings t i F at' seen n x) = shapeShows P F at' seen n := by
  intro F
  induction F with
  | done b => intro _ _ _ _; rfl
  | fail => intro _ _ _ _; rfl
  | step c k ih =>
    intro at' seen n x
    simp only [Plan.openings, shapeShows, shape, shapeSent]
    congr 1
    funext r l
    exact ih _ _ _ _ _

theorem same_bind {p q : PreCommit G α} {f g : α → PreCommit G β} (h : shape p = shape q) (h' : ∀ a, shape (f a) = shape (g a)) :
    shape (p >>= f) = shape (q >>= g) := by
  rw [shape_bind', shape_bind', h]; congr 1; funext a; exact h' a

variable (i j : Party G)

theorem same_listing (s e : Finset (Party G)) (x x' : PartyState G → Vals) (st : Step) :
    shape (listing i s e x st : PreCommit G _) = shape (listing j s e x' st : PreCommit G _) := rfl

theorem same_coin (x x' : PartyState G → Vals) : shape (openCoin t i x) = shape (openCoin t j x') := by
  unfold openCoin
  exact same_bind (same_listing i j _ _ _ _ _) fun _ => same_bind rfl fun _ => rfl

theorem same_summing (n : ℕ) (R : Fold) (x x' : PartyState G → ℕ → Kp) :
    shape (foldRound t i n R x) = shape (foldRound t j n R x') := by
  unfold foldRound
  exact same_bind rfl fun _ => rfl

theorem same_check (P : Plan) (l : List OpenedRelation) (n : ℕ) : shape (P.check t i l n) = shape (P.check t j l n) := by
  unfold Plan.check
  refine same_bind (same_coin t i j _ _) fun r₀ => ?_
  refine same_bind (same_summing t i j _ _ _ _) fun τ₂ => ?_
  refine same_bind (same_coin t i j _ _) fun x => ?_
  obtain ⟨r₁, _⟩ := x
  refine same_bind (same_summing t i j _ _ _ _) fun τ₄ => ?_
  refine same_bind (same_coin t i j _ _) fun y => ?_
  obtain ⟨r₂, _⟩ := y
  refine same_bind rfl fun _ => ?_
  refine same_bind (same_listing i j _ _ _ _ _) fun l => ?_
  refine same_bind rfl fun v => ?_
  exact same_bind rfl fun _ => same_bind rfl fun _ => rfl

theorem same_engine (P : Plan) : shape (P.engine t i) = shape (P.engine t j) := by
  unfold Plan.engine
  refine same_bind rfl fun x => ?_
  obtain ⟨r, _⟩ := x
  refine same_bind rfl fun _ => ?_
  refine same_bind (by rw [shape_shows, shape_shows]) fun y => ?_
  obtain ⟨out, seen, n⟩ := y
  refine same_bind (same_check t i j P _ _) fun _ => ?_
  exact same_bind rfl fun _ => rfl

theorem same_member (P : Plan) (hk : t.slots = 0 := by first | rfl | assumption) : shape (P.party t i) = shape (P.party t j) := by
  unfold Plan.party
  refine same_bind rfl fun _ => ?_
  rw [if_neg (not_not.2 hk), if_neg (not_not.2 hk)]
  refine same_bind rfl fun _ => ?_
  split
  · exact same_engine t i j P
  · exact same_bind rfl fun _ => rfl
end MoulinMajority.Witness
