import MoulinHelped.Witness.Controls.Show
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation
open Classical Finset Function Shared.Games Moulin.Proof

theorem engineF_true {G : Setup} (P : Plan) (t : Task G) (i : Party G) : engineF true P t i = P.engine t i := rfl

section
variable {G : Setup} {O Q α β : Type} {R : Q → Type}

theorem quiet_bind {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (hp : Quiet p) (hf : ∀ a, Quiet (f a)) :
    Quiet (p >>= f) := by
  induction p with
  | done a => exact hf a
  | fail => exact trivial
  | send m k ih =>
    show Quiet (PartySteps.send m fun r l => (k r l).bind f)
    rw [Quiet] at hp ⊢
    exact ⟨hp.1, fun r l => ih r l (hp.2 r l)⟩
  | ask x k ih =>
    show Quiet (PartySteps.ask x fun y => (k y).bind f)
    rw [Quiet] at hp ⊢
    exact fun y => ih y (hp y)

theorem quiet_pure (a : α) : Quiet (pure a : PartySteps G O Q R α) := trivial
theorem quiet_flight (m : Outgoing G O) (h : ¬ m.step matches .commit) : Quiet (exchange m : PartySteps G O Q R _) := by
  unfold exchange; rw [Quiet]; exact ⟨h, fun _ _ => trivial⟩
theorem quiet_require (p : Prop) : Quiet (require p : PartySteps G O Q R Unit) := by
  unfold require; split_ifs <;> trivial
theorem quiet_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : Quiet (fitted s f l : PartySteps G O Q R _) := by
  unfold fitted; cases fit G.point s f l <;> trivial
end

theorem quiet_shows {G : Setup} {β : Type} (P : Plan) (t : Task G) (i : Party G) (F : Program Affine β) :
    ∀ at' seen n (x : PartyState G → Message G), Quiet (P.openings t i F at' seen n x) := by
  induction F with
  | done b => intros; exact trivial
  | fail => intros; exact trivial
  | step c k ih =>
    intro at' seen n x
    rw [Plan.openings, Quiet]
    exact ⟨by simp, fun r _ => ih _ _ _ _ _⟩

theorem quiet_check {G : Setup} (P : Plan) (t : Task G) (i : Party G) (l : List OpenedRelation) (n : ℕ) : Quiet (P.check t i l n) := by
  unfold Plan.check openCoin foldRound listing
  dsimp only
  repeat' first
    | exact quiet_pure _
    | exact quiet_require _
    | exact quiet_fitted _ _ _
    | (apply quiet_flight; simp)
    | apply quiet_bind
    | intro _

theorem quiet_engine {G : Setup} (P : Plan) (t : Task G) (i : Party G) : Quiet (engineF false P t i) := by
  unfold engineF
  dsimp only
  repeat' first
    | exact quiet_pure _
    | exact quiet_require _
    | exact quiet_check _ _ _ _ _
    | exact quiet_shows _ _ _ _ _ _ _ _
    | (apply quiet_flight; simp)
    | apply quiet_bind
    | intro _

theorem stopped_unlocked {G : Setup} (w : World G) (c : ℕ) (a : PrepRun G) (h : w.runs[c]? = some a) (h1 : a.wait.isSome)
    (h2 : a.transcript.task.attempts ≠ 0) (h3 : a.transcript.past ≠ []) (hl : ¬ a.Locked) : stopped true w c = .disclosed (w.own a).streams a.own.2 := by
  simp only [stopped, h]
  rw [if_pos ⟨h1, h2, h3, fun _ y hy hs => hl ⟨y, List.mem_of_mem_head? hy, hs⟩⟩]

theorem noLock : NoLock :=
  ⟨fun _ P t i => engineF_true P t i, fun _ P t i => quiet_engine P t i,
    fun _ w c a h h1 h2 h3 hl => stopped_unlocked w c a h h1 h2 h3 hl, learns⟩
end MoulinHelped.Ablation
