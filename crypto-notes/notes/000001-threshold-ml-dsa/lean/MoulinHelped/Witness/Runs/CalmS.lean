import MoulinHelped.Witness.Runs.Every
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type}

def Calm1 (S : Finset (Party G)) (m : Outgoing G (PartyState G)) : Prop :=
  m.spread = false ∧ m.echo ⊆ S ∧ ∀ o j j', (m.body o).entry j = (m.body o).entry j'

theorem Every.bind' {P : Outgoing G (PartyState G) → Prop} {p : PreCommit G α} {f : α → PreCommit G β} (hp : Every P p)
    (hf : ∀ a, Every P (f a)) : Every P (p >>= f) := Every.bind hp hf
theorem Every.map' {P : Outgoing G (PartyState G) → Prop} {p : PreCommit G α} (f : α → β) (hp : Every P p) : Every P (f <$> p) :=
  Every.bind hp fun _ => trivial

variable (t : Task G) (i : Party G) (S : Finset (Party G))

theorem every_listing (s echo : Finset (Party G)) (x : PartyState G → Vals) (step : Step) (h : echo ⊆ S) :
    Every (Calm1 S) (listing i s echo x step : PreCommit G _) :=
  Every.map' _ (Every.flight ⟨rfl, h, fun _ _ _ => rfl⟩)

theorem every_coin (x : PartyState G → Vals) : Every (Calm1 S) (openCoin t i x) := by
  unfold openCoin
  exact Every.bind' (every_listing i S _ _ _ _ (empty_subset _)) fun _ => Every.bind' (Every.fitted _ _ _) fun _ => trivial

theorem every_summing (n : ℕ) (R : Fold) (x : PartyState G → ℕ → Kp) :
    Every (Calm1 S) (foldRound t i n R x) := by
  unfold foldRound
  exact Every.bind' (Every.flight ⟨rfl, empty_subset _, fun _ _ _ => rfl⟩) fun _ => trivial

theorem every_check (P : Plan) (l : List OpenedRelation) (n : ℕ) (hS : t.parties ⊆ S) : Every (Calm1 S) (P.check t i l n) := by
  unfold Plan.check
  refine Every.bind' (every_coin t i S _) fun r₀ => ?_
  refine Every.bind' (every_summing t i S _ _ _) fun τ₂ => ?_
  refine Every.bind' (every_coin t i S _) fun x => ?_
  obtain ⟨r₁, _⟩ := x
  refine Every.bind' (every_summing t i S _ _ _) fun τ₄ => ?_
  refine Every.bind' (every_coin t i S _) fun y => ?_
  obtain ⟨r₂, _⟩ := y
  refine Every.bind' (Every.require _) fun _ => ?_
  refine Every.bind' (every_listing i S _ _ _ _ hS) fun l => ?_
  refine Every.bind' (Every.fitted _ _ _) fun v => ?_
  refine Every.bind' (Every.require _) fun _ => ?_
  exact Every.bind' (Every.fitted _ _ _) fun _ => trivial

theorem every_shows (P : Plan) : ∀ (F : Program Affine β) (at' : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ) (x : PartyState G → Message G),
    (∀ o j j', (x o).entry j = (x o).entry j') → Every (Calm1 S) (P.openings t i F at' seen n x) := by
  intro F
  induction F with
  | done b => intro _ _ _ _ _; trivial
  | fail => intro _ _ _ _ _; trivial
  | step c k ih =>
    intro at' seen n x hx
    simp only [Plan.openings]
    exact ⟨⟨rfl, empty_subset _, fun o j j' => hx o j j'⟩, fun _ _ => ih _ _ _ _ _ fun _ _ _ => rfl⟩

theorem every_engine (P : Plan) (hS : t.parties ⊆ S) : Every (Calm1 S) (P.engine t i) := by
  unfold Plan.engine
  refine Every.bind' (Every.flight ⟨rfl, hS, fun _ _ _ => rfl⟩) fun x => ?_
  obtain ⟨r, _⟩ := x
  refine Every.bind' (Every.require _) fun _ => ?_
  refine Every.bind' (every_shows t i S P _ _ _ _ _ fun o j j' => by split_ifs <;> rfl) fun y => ?_
  obtain ⟨out, seen, n⟩ := y
  refine Every.bind' (every_check t i S P _ _ hS) fun _ => ?_
  exact Every.bind' (Every.flight ⟨rfl, hS, fun _ _ _ => rfl⟩) fun _ => trivial

theorem every_member (P : Plan) (hk : t.slots = 0 := by first | rfl | assumption) : Every (Calm1 (t.parties ∪ t.receivers)) (P.party t i) := by
  unfold Plan.party
  refine Every.bind' (Every.flight ⟨rfl, empty_subset _, fun _ _ _ => rfl⟩) fun _ => ?_
  rw [if_neg (not_not.2 hk)]
  refine Every.bind' (Every.flight ⟨rfl, empty_subset _, fun _ _ _ => rfl⟩) fun _ => ?_
  split
  · exact every_engine t i _ P subset_union_left
  · exact Every.bind' (Every.flight ⟨rfl, subset_rfl, fun _ _ _ => rfl⟩) fun _ => trivial
end MoulinHelped.Witness
