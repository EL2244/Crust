import MoulinHelped.Witness.Controls.RunFitWalk
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def EntryFlat {G : Setup} (m : Outgoing G (PartyState G)) : Prop := ∀ o i i', (m.body o).entry i = (m.body o).entry i'
def Flat {G : Setup} {β : Type} : PreCommit G β → Prop
  | .done _ => True
  | .fail => True
  | .send m k => EntryFlat m ∧ ∀ r l, Flat (k r l)
  | .ask _ k => ∀ y, Flat (k y)

section
variable {G : Setup} {α β : Type}

theorem flat_bind {p : PreCommit G α} {f : α → PreCommit G β} (hp : Flat p) (hf : ∀ a, Flat (f a)) : Flat (p >>= f) := by
  induction p with
  | done a => exact hf a
  | fail => exact trivial
  | send m k ih =>
    show Flat (PartySteps.send m fun r l => (k r l).bind f)
    rw [Flat] at hp ⊢
    exact ⟨hp.1, fun r l => ih r l (hp.2 r l)⟩
  | ask x k ih => exact x.elim

theorem flat_pure (a : α) : Flat (pure a : PreCommit G α) := trivial
theorem flat_flight (m : Outgoing G (PartyState G)) (h : EntryFlat m) : Flat (exchange m : PreCommit G _) := by
  unfold exchange; rw [Flat]; exact ⟨h, fun _ _ => trivial⟩
theorem flat_require (p : Prop) : Flat (require p : PreCommit G Unit) := by
  unfold require; split_ifs <;> trivial
theorem flat_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : Flat (fitted s f l : PreCommit G _) := by
  unfold fitted; cases fit G.point s f l <;> trivial
end

theorem flat_checkF {G : Setup} (fit : Bool) (P : Plan) (t : Task G) (i : Party G) (l : List OpenedRelation) (n : ℕ) :
    Flat (checkF fit P t i l n) := by
  unfold checkF openCoin foldRound listing
  dsimp only
  repeat' first
    | exact flat_pure _
    | exact flat_require _
    | exact flat_fitted _ _ _
    | (apply flat_flight; intro o i i'; rfl)
    | apply flat_bind
    | intro _
    | (split <;> (try exact flat_pure _))

theorem flat_feed {f : PreCommit G3 (PrepResult G3)} (h : Flat f) (r : Broadcast G3) (l : Party G3 → Vals) : Flat (feed f r l) := by
  cases f with
  | send m k => exact h.2 r l
  | _ => exact h
theorem flat_member (j : Party G3) : Flat (noFit P0 t3 j) := by
  unfold noFit memberC engineC
  dsimp only
  repeat' first
    | exact flat_pure _
    | exact flat_require _
    | exact flat_checkF _ _ _ _ _ _
    | (apply flat_flight; intro o i i'; rfl)
    | exact trivial
    | apply flat_bind
    | intro _
    | split

theorem flat_walk (T : Table G3) : ∀ m j, Flat (walkFlows T m j)
  | 0, j => flat_member j
  | m + 1, j => flat_feed (flat_walk T m j) _ _

theorem entry_flat (T : Table G3) {m : ℕ} {j : Party G3} {s : Outgoing G3 (PartyState G3)} {k}
    (h : walkFlows T m j = .send s k) : EntryFlat s := by
  have hf := flat_walk T m j
  rw [h] at hf
  exact hf.1
end MoulinHelped.Ablation.Game.Fit
