-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.FlowCalm`.
import MoulinHelped.Adaptive.Static.Proof.FlowStBasic
open MoulinMajority MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

inductive PartySteps.Unlocked : PreCommit G α → Prop
  | done a : Unlocked (.done a)
  | fail : Unlocked .fail
  | fly {s k} : s.spread = false → ¬ (s.step matches .commit) → (∀ r l, Unlocked (k r l)) → Unlocked (.send s k)
inductive PartySteps.Locks : PreCommit G α → Prop
  | done a : Locks (.done a)
  | fail : Locks .fail
  | fly {s k} : s.spread = false → (s.step matches .commit → ∀ r l s' k', k r l ≠ .send s' k') → (∀ r l, Locks (k r l)) → Locks (.send s k)
theorem PartySteps.Unlocked.bind {p : PreCommit G α} {f : α → PreCommit G β} (h : p.Unlocked) (hf : ∀ a, (f a).Unlocked) : (p >>= f).Unlocked := by
  induction h with
  | done a => exact hf a
  | fail => exact .fail
  | fly h1 h2 _ ih => exact .fly h1 h2 ih
theorem PartySteps.Unlocked.locks {p : PreCommit G α} {f : α → PreCommit G β} (h : p.Unlocked) (hf : ∀ a, (f a).Locks) : (p >>= f).Locks := by
  induction h with
  | done a => exact hf a
  | fail => exact .fail
  | fly h1 h2 _ ih => exact .fly h1 (fun e => absurd e h2) ih
theorem PartySteps.Locks.after {p : PreCommit G α} (h : p.Locks) (l : List (Got G)) : (p.after l).Locks := by
  induction l generalizing p with
  | nil => rwa [after_nil]
  | cons g l ih =>
    cases h with
    | done a => exact .done a
    | fail => exact .fail
    | fly _ _ h3 => exact ih (h3 _ _)
theorem unlocked_flight {s : Outgoing G (PartyState G)} (h1 : s.spread = false) (h2 : ¬ (s.step matches .commit)) :
    (exchange s : PreCommit G _).Unlocked := .fly h1 h2 fun _ _ => .done _
theorem unlocked_require (p : Prop) : (require p : PreCommit G _).Unlocked := by unfold require; split; exacts [.done _, .fail]
theorem unlocked_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : (fitted s f l : PreCommit G _).Unlocked := by
  unfold fitted; cases fit G.point s f l; exacts [.fail, .done _]
theorem unlocked_listing (i : Party G) (s e : Finset (Party G)) (x : PartyState G → Vals) : (listing i s e x : PreCommit G _).Unlocked :=
  .fly rfl (by simp) fun _ _ => .done _
variable (t : Task G) (P : Plan) (i : Party G)
theorem unlocked_coin (x : PartyState G → Vals) : (openCoin t i x).Unlocked :=
  (unlocked_listing ..).bind fun _ => (unlocked_fitted ..).bind fun _ => .done _
theorem unlocked_shows (p : Program Affine β) : ∀ n seen m x, (P.openings t i p n seen m x).Unlocked := by
  induction p with
  | done b => exact fun _ _ _ _ => .done _
  | fail => exact fun _ _ _ _ => .fail
  | step c k ih => exact fun _ _ _ _ => .fly rfl (by simp) fun _ _ => ih ..
theorem unlocked_check (l : List OpenedRelation) (n : ℕ) : (P.check t i l n).Unlocked :=
  (unlocked_coin ..).bind fun _ => ((unlocked_flight rfl (by simp)).bind fun _ => .done _).bind fun _ => (unlocked_coin ..).bind fun _ =>
    ((unlocked_flight rfl (by simp)).bind fun _ => .done _).bind fun _ => (unlocked_coin ..).bind fun _ => (unlocked_require _).bind fun _ =>
    (unlocked_listing ..).bind fun _ => (unlocked_fitted ..).bind fun _ => (unlocked_require _).bind fun _ => (unlocked_fitted ..).bind fun _ => .done _
theorem Packed.unlocked_shows (r : Broadcast G) (p : Program Affine β) : ∀ n seen u, (openings t i r p n seen u).Unlocked := by
  induction p with
  | done b => exact fun _ _ _ => .fail
  | fail => exact fun _ _ _ => .fail
  | step c k ih =>
    intro n seen u
    unfold openings
    split
    · exact .fly rfl (by simp) fun _ _ => ih ..
    · refine .fly rfl (by simp) fun _ _ => ?_
      dsimp only
      split; exacts [.done _, .fail]
theorem Packed.unlocked_check (l : List SlotRelation) (l' : List OpenedRelation) : (check t i l l').Unlocked :=
  (unlocked_listing ..).bind fun _ => (unlocked_fitted ..).bind fun _ => (unlocked_require _).bind fun _ =>
    ((unlocked_flight rfl (by simp)).bind fun _ => .done _).bind fun _ => (unlocked_coin ..).bind fun _ =>
    ((unlocked_flight rfl (by simp)).bind fun _ => .done _).bind fun _ => (unlocked_coin ..).bind fun _ => (unlocked_require _).bind fun _ =>
    (unlocked_listing ..).bind fun _ => (unlocked_fitted ..).bind fun _ => (unlocked_fitted ..).bind fun _ => unlocked_require _
theorem locks_last {s : Outgoing G (PartyState G)} (h : s.spread = false) {f : Broadcast G × (Party G → Vals) → PreCommit G α}
    (hf : ∀ x, f x = .fail ∨ ∃ a, f x = .done a) : (exchange s >>= f).Locks := by
  refine .fly h (fun _ r l s' k' e => ?_) fun r l => ?_
  · rcases hf (r, l) with e' | ⟨a, e'⟩ <;> cases e'.symm.trans e
  · show (f (r, l)).Locks
    rcases hf (r, l) with e' | ⟨a, e'⟩ <;> rw [e']
    exacts [.fail, .done _]
theorem member_locks : (P.party t i).Locks := by
  refine (unlocked_flight rfl (by simp)).locks fun _ => ?_
  split
  · refine (unlocked_flight rfl (by simp)).locks fun _ => (unlocked_flight rfl (by simp)).locks fun _ => (unlocked_require _).locks fun _ =>
      (Packed.unlocked_shows ..).locks fun _ => (Packed.unlocked_check ..).locks fun _ => locks_last rfl fun _ => ?_
    rw [st_require_bind]
    split; exacts [.inr ⟨_, rfl⟩, .inl rfl]
  · refine (unlocked_flight rfl (by simp)).locks fun _ => ?_
    split
    · exact (unlocked_flight rfl (by simp)).locks fun _ => (unlocked_require _).locks fun _ =>
        (unlocked_shows ..).locks fun _ => (unlocked_check ..).locks fun _ => locks_last rfl fun _ => .inr ⟨_, rfl⟩
    · exact locks_last rfl fun _ => .inr ⟨_, rfl⟩
variable {t P i}
theorem member_flight {γ : List (Got G)} {s k} (h : (P.party t i).after γ = .send s k) :
    s.spread = false ∧ (s.step matches .commit → ∀ r l s' k', k r l ≠ .send s' k') := by
  have := (member_locks t P i).after γ
  rw [h] at this
  cases this with | fly h1 h2 _ => exact ⟨h1, h2⟩
theorem member_short {γ : List (Got G)} (h : γ.length ≤ 2) :
    ∃ s k, (P.party t i).after γ = .send s k ∧ (γ.length ≤ 1 → s.echo = ∅) := by
  match γ, h with
  | [], _ => exact ⟨_, _, rfl, fun _ => rfl⟩
  | [_], _ =>
    simp only [Plan.party, st_flight_bind, PartySteps.st_fly_after_cons, PartySteps.st_after_nil]
    split <;> exact ⟨_, _, rfl, fun _ => rfl⟩
  | [_, _], _ =>
    simp only [Plan.party, st_flight_bind, PartySteps.st_fly_after_cons]
    split
    · exact ⟨_, _, rfl, by simp⟩
    · simp only [PartySteps.st_fly_after_cons, PartySteps.st_after_nil]
      split <;> exact ⟨_, _, rfl, by simp⟩
end MoulinHelped.Adaptive
