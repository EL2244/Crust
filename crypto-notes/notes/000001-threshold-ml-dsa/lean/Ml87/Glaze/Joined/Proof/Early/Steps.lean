import Ml87.Glaze.Joined.Proof.Trials.Steps
import Ml87.Glaze.Joined.Proof.Early.Tools
-- A copy of `Glaze.Joined.Proof.Early.Steps` at the constants of ML-DSA-87.
/-! # The forms of a step -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
variable {Γ : Setting} {τ : Testing} {C : Finset (Party Γ.ρ)} {i : Party Γ.ρ} {flag : Bool} {run : ℕ}

theorem step_pool (s : State₂ Γ) (x : In₂ Γ) {id} (h : x.waits = some id) : step₂ flag i run (.inr x) s = Trials.poolStep i s id x := by
  cases x <;> cases h <;> simp only [step₂, outer, via_via, via_call, via_self, Trials.poolStep]
theorem step_ready (s : State₂ Γ) (id) : step₂ flag i run (.inr (.ready id)) s =
    Trials.poolStep i s id (.ready id) >>= fun r => (fun r => (Said₂.inner r.1, r.2)) <$> inner flag i run (fun _ => true) (.inr (.ready id)) r.2 := by
  simp only [step₂, outer, via_bind, via_map, via_via, via_call, via_self, Trials.poolStep]
theorem step_list (s : State₂ Γ) (id T B) : step₂ flag i run (.inr (.list id T B)) s = if B.blocks = 0 ∨ T.card ≠ B.line.T' ∨ 2 ^ 17 ≤ B.size then pure (.inner .refused, s) else
    (fun r => (if r.1 = .done then .listed ((r.2.2 id).elim 0 (·.own)) else .inner .refused, r.2)) <$> inner flag i run (fun _ => true) (.inr (.join id T B)) s := by
  simp only [step₂, outer, via_ite, via_map, via_call, via_pure]
/-- Each other step is a step over the check. -/
theorem step_inner (s : State₂ Γ) (x) : (∃ y id, x = .inr y ∧ y.waits = some id) ∨ (∃ id, x = .inr (.ready id)) ∨ (∃ id T B, x = .inr (.list id T B)) ∨
    ∃ (marked : _) (y : Command (types Γ) ⊕ In Γ) (f : Said Γ → Option Trial → Said₂ Γ) (id : Sid), (∀ id T B, y ≠ .inr (.join id T B)) ∧ (∀ id, y ≠ .inr (.ready id)) ∧ (∀ a t l u, f a t ≠ .links l u) ∧
      ∀ flag s, step₂ flag i run x s = (fun r => (f r.1 ((r.2.2 id).map (·.trial)), r.2)) <$> inner flag i run marked y s := by
  rcases x with x | x
  · exact .inr (.inr (.inr ⟨fun _ => true, .inl x, fun a _ => .inner a, 0, nofun, nofun, nofun, fun _ _ => by simp only [step₂, outer, via_map, via_call]⟩))
  cases x
  case toss | link | check => exact .inl ⟨_, _, rfl, rfl⟩
  case ready => exact .inr (.inl ⟨_, rfl⟩)
  case list => exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
  case commit id b => exact .inr (.inr (.inr ⟨fun _ => true, .inr (.commit id b), fun a _ => .inner a, 0, nofun, nofun, nofun, fun _ _ => by simp only [step₂, outer, via_map, via_call]⟩))
  case reveal id b e => exact .inr (.inr (.inr ⟨fun _ => true, .inr (.reveal id b e), fun a _ => .inner a, 0, nofun, nofun, nofun, fun _ _ => by simp only [step₂, outer, via_map, via_call]⟩))
  case score id b e => exact .inr (.inr (.inr ⟨fun _ => true, .inr (.score id b e), fun a _ => .inner a, 0, nofun, nofun, nofun, fun _ _ => by simp only [step₂, outer, via_map, via_call]⟩))
  case answer id b ls marked => exact .inr (.inr (.inr ⟨marked, .inr (.answer id b ls), fun a _ => .inner a, 0, nofun, nofun, nofun, fun _ _ => by simp only [step₂, outer, via_map, via_call]⟩))
  case prove id b k sum path seeds os =>
    refine .inr (.inr (.inr ⟨fun _ => true, .inr (.prove id b k sum path seeds os), fun a t => match a with | .proved ℓ => .proved ℓ (t.getD 0) | y => .inner y, id, nofun, nofun,
      fun a _ _ _ => by cases a <;> nofun, fun _ _ => ?_⟩))
    simp only [step₂, outer, via_map, via_call]
    refine congrArg (· <$> _) (funext fun r => ?_)
    cases r.1 <;> cases r.2.2 id <;> rfl

theorem only_members {Q α : Type} {R : Q → Type} {P : Q → Prop} {T : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (h : ∀ l, Only P (f l)) : Only P (forMembers T d f) :=
  only_each fun l => by split; exacts [h l, trivial]

end Glaze.Game.Joined.Delay
