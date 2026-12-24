import MoulinHelped.Witness.Runs.Depth
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type}

theorem depth_flight {O Q : Type} {R : Q → Type} (m : Outgoing G O) : Depth 1 (exchange m : PartySteps G O Q R _) := fun _ _ => trivial
theorem Depth.bind' {d d' : ℕ} {p : PreCommit G α} {f : α → PreCommit G β} (hp : Depth d p) (hf : ∀ a, Depth d' (f a)) :
    Depth (d + d') (p >>= f) := Depth.bind hp hf
theorem depth_require (p : Prop) : Depth 0 (require p : PreCommit G Unit) := by unfold require; split <;> trivial
theorem depth_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : Depth 0 (fitted s f l : PreCommit G _) := by
  unfold fitted; cases fit G.point s f l <;> trivial

theorem depth_pure {O Q : Type} {R : Q → Type} (a : β) : Depth 0 (pure a : PartySteps G O Q R β) := trivial

theorem assign_length : ∀ (c : List (Relation Affine)) (n : Bool → ℕ), (assign c n).1.length = c.length
  | [], _ => rfl
  | _ :: c, n => by simp [assign, assign_length c]

variable (t : Task G) (i : Party G)

theorem depth_listing (s e : Finset (Party G)) (x : PartyState G → Vals) (st : Step) : Depth 1 (listing i s e x st : PreCommit G _) :=
  Depth.bind (depth_flight _) fun _ => depth_pure _

theorem depth_coin (x : PartyState G → Vals) : Depth 1 (openCoin t i x) := by
  unfold openCoin
  exact (Depth.bind' (depth_listing i _ _ _ _) fun _ => (Depth.bind' (depth_fitted _ _ _) fun _ => depth_pure _)).mono (by omega)

theorem depth_summing (n : ℕ) (R : Fold) (x : PartyState G → ℕ → Kp) :
    Depth 1 (foldRound t i n R x) := by
  unfold foldRound
  exact (Depth.bind' (depth_flight _) fun _ => depth_pure _).mono (by omega)

theorem depth_check (P : Plan) (l : List OpenedRelation) (n : ℕ) : Depth 6 (P.check t i l n) := by
  unfold Plan.check
  refine (Depth.bind' (d' := 5) (depth_coin t i _) fun r₀ => ?_).mono (show 1 + 5 ≤ 6 by omega)
  refine (Depth.bind' (d' := 4) (depth_summing t i _ _ _) fun τ₂ => ?_).mono (show 1 + 4 ≤ 5 by omega)
  refine (Depth.bind' (d' := 3) (depth_coin t i _) fun x => ?_).mono (show 1 + 3 ≤ 4 by omega)
  obtain ⟨r₁, _⟩ := x
  refine (Depth.bind' (d' := 2) (depth_summing t i _ _ _) fun τ₄ => ?_).mono (show 1 + 2 ≤ 3 by omega)
  refine (Depth.bind' (d' := 1) (depth_coin t i _) fun y => ?_).mono (show 1 + 1 ≤ 2 by omega)
  obtain ⟨r₂, _⟩ := y
  refine (Depth.bind' (d' := 1) (depth_require _) fun _ => ?_).mono (show 0 + 1 ≤ 1 by omega)
  refine (Depth.bind' (d' := 0) (depth_listing i _ _ _ _) fun l => ?_).mono (show 1 + 0 ≤ 1 by omega)
  refine (Depth.bind' (d' := 0) (depth_fitted _ _ _) fun v => ?_).mono (by omega)
  exact (Depth.bind' (depth_require _) fun _ => (Depth.bind' (depth_fitted _ _ _) fun _ => depth_pure _)).mono (by omega)

theorem depth_shows (P : Plan) {top : Bool → ℕ} {last : β → Prop} : ∀ (F : Program Affine β) (n : Bool → ℕ) (s cl pr : ℕ)
    (seen : List OpenedRelation) (m : ℕ) (x : PartyState G → Message G), F.Within top last n s cl pr → Depth s (P.openings t i F n seen m x) := by
  intro F
  induction F with
  | done b => intro _ _ _ _ _ _ _ _; trivial
  | fail => intro _ _ _ _ _ _ _ _; trivial
  | step c k ih =>
    intro n s cl pr seen m x hW
    obtain ⟨hs, -, -, -, -, -, hk⟩ := hW
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Plan.openings]
    intro r _
    refine ih _ _ s' _ _ _ _ _ (hk _ ?_)
    simp [assign_length]

theorem depth_engine (P : Plan) (hF : P.Fits t) : Depth 28 (P.engine t i) := by
  unfold Plan.engine
  refine (Depth.bind' (d' := 27) (depth_flight _) fun x => ?_).mono (show 1 + 27 ≤ 28 by omega)
  obtain ⟨r, _⟩ := x
  refine (Depth.bind' (d' := 27) (depth_require _) fun _ => ?_).mono (show 0 + 27 ≤ 27 by omega)
  refine (Depth.bind' (d' := 7) (depth_shows t i P _ _ 20 _ _ _ _ _ (hF.within r.sum r)) fun y => ?_).mono
    (show 20 + 7 ≤ 27 by omega)
  obtain ⟨out, seen, n⟩ := y
  refine (Depth.bind' (d' := 1) (depth_check t i P _ _) fun _ => ?_).mono (show 6 + 1 ≤ 7 by omega)
  exact (Depth.bind' (depth_flight _) fun _ => depth_pure _).mono (by omega)

theorem depth_member (P : Plan) (hF : P.Fits t) : Depth 30 (P.party t i) := by
  unfold Plan.party
  refine (Depth.bind' (d' := 29) (depth_flight _) fun _ => ?_).mono (show 1 + 29 ≤ 30 by omega)
  rw [if_neg (not_not.2 hF.plain)]
  refine (Depth.bind' (d' := 28) (depth_flight _) fun _ => ?_).mono (show 1 + 28 ≤ 29 by omega)
  split
  · exact depth_engine t i P hF
  · exact (Depth.bind' (depth_flight _) fun _ => depth_pure _).mono (by omega)
end MoulinHelped.Witness
