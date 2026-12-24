import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.ReadyAll
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type}

def AllDone (P : β → Prop) (p : PartySteps G O Q R β) : Prop := ∀ γ b, p.after γ = .done b → P b

theorem AllDone.bind {P : β → Prop} (p : PartySteps G O Q R α) {f : α → PartySteps G O Q R β} (hf : ∀ a, AllDone P (f a)) :
    AllDone P (p.bind f) := by
  intro γ b h
  induction γ generalizing p with
  | nil =>
    cases p with
    | done a => exact hf a [] b h
    | fail => simp [PartySteps.bind, PartySteps.after_nil] at h
    | send m k => simp [PartySteps.bind, PartySteps.after_nil] at h
    | ask x k => simp [PartySteps.bind, PartySteps.after_nil] at h
  | cons x γ ih =>
    cases p with
    | done a => exact hf a _ b h
    | fail => simp [PartySteps.bind] at h
    | send m k => exact ih (k x.1 x.2) (by simpa [PartySteps.bind] using h)
    | ask y k => simp [PartySteps.bind] at h

theorem AllDone.pure' {P : β → Prop} {b : β} (h : P b) : AllDone P (pure b : PartySteps G O Q R β) := by
  intro γ b' hb; rw [show (pure b : PartySteps G O Q R β) = .done b from rfl, PartySteps.after_done] at hb; cases hb; exact h
theorem AllDone.fail' {P : β → Prop} : AllDone P (PartySteps.fail : PartySteps G O Q R β) := by
  intro γ b hb; rw [PartySteps.after_fail] at hb; cases hb

theorem AllDone.bind' {P : β → Prop} (p : PreCommit G α) {f : α → PreCommit G β} (hf : ∀ a, AllDone P (f a)) :
    AllDone P (p >>= f) := AllDone.bind p hf

def EngineKept (t : Task G) (κ : PrepResult G) : Prop := ∃ (H : Output → ℕ → Affine) (c : Output → ℕ → Prop) (ix : Output → ℕ → ℕ),
  ∀ i o x k, κ.out i o x k = (t.plan.eval t i o (H x k), if c x k then (t.plan.points t i o true (ix x k)).2 else 0)

theorem engine_done (t : Task G) (j : Party G) (hn : t.receivers = ∅) (hk : t.slots = 0) : AllDone (EngineKept t) (t.plan.party t j) := by
  unfold Plan.party
  refine AllDone.bind' _ fun _ => ?_
  rw [if_neg (not_not.2 hk)]
  refine AllDone.bind' _ fun _ => ?_
  rw [if_pos hn]
  unfold Plan.engine
  refine AllDone.bind' _ fun x => ?_
  obtain ⟨r, _⟩ := x
  refine AllDone.bind' _ fun _ => AllDone.bind' _ fun y => ?_
  obtain ⟨out, seen, n⟩ := y
  refine AllDone.bind' _ fun _ => AllDone.bind' _ fun _ => AllDone.pure' ?_
  let g : ℕ × ℕ := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
  refine ⟨out.shared, fun x k => (match x with
    | .tieMask => t.attempts = 0 ∧ k < 1301 | .nonce τ => (out.revealed τ).isSome ∧ k < 2816 | .macKeys => k < g.2
    | .tagTest => t.attempts = 0 ∧ k < 112 | _ => False),
    fun x k => (match x with
    | .tieMask => k | .nonce τ => 2816 * candidateOf t r τ + k | .macKeys => g.1 + k | .tagTest => 2629 + k | _ => 0),
    fun i o x k => ?_⟩
  cases x <;> simp
  rfl

theorem engine_kept (t : Task G) (j : Party G) (hn : t.receivers = ∅) (γ : List (Got G)) (b : PrepResult G)
    (h : (t.plan.party t j).after γ = .done b) (hk : t.slots = 0 := by first | rfl | assumption) : EngineKept t b :=
  engine_done t j hn hk γ b h
end MoulinHelped.Witness
