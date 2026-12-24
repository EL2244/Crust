import Refine.Gyre.Proof.ShadowCore
import Refine.Gyre.Statement.Coordinator
/-! # The coordinator's stage and the node of the program -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine

def core (c : coordinator.Coordinator) : Core :=
  ⟨c.task, c.shadow, c.live, c.left, c.d, c.first, c.mu, c.challenges, c.psi, c.doubts, c.rho, c.made⟩
variable [gyre.Ext]
def Core.At (k : Core) (p : Node) : coordinator.Stage → Prop
  | .Dealing => k.Dealing p | .Answers => k.Answers p | .Products => k.Products p | .Folding => k.Folding p | .Last => k.Last p
  | .EchoView => k.EchoView p | .Ends => k.Ends p | .Idle => k.Idle p | .EchoUse => k.EchoUse p | .First => k.First p
  | .Second => k.Second p | .Third => k.Third p | .Settle => k.Settle p | .Storing => k.Storing p | .Giving => k.Giving p
  | .Votes | .Seeds | .Over => True
def Prog (c : coordinator.Coordinator) (d : Party.Lead) : Prop := (core c).At (node d) c.stage
/-- The node that a stage awaits answers to. -/
def Shape (x : task.Task) (p : Node) : coordinator.Stage → Prop
  | .Products | .Folding | .Last => p.locked = false ∧ x.kind ≠ .Reshare ∧ ∃ v g, p.plan = .sum v g ∧ v.length = p.sums
  | .EchoView => p.locked = false ∧ ∃ Q, p.plan = .echo Q
  | .Ends => p.locked = false ∧ ∃ v g, p.plan = .show v [] g
  | .Idle => p.locked = true ∧ (p.plan = .stop ∨ ∃ g, p.plan = .ask g)
  | .EchoUse => p.locked = true ∧ ∃ Q, p.plan = .echo Q
  | .First => p.locked = true ∧ p.shown = 1 ∧ ∃ v n g, p.plan = .show v n g
  | .Second => p.locked = true ∧ p.shown = 2 ∧ ∃ v n g, p.plan = .show v n g
  | .Third => p.locked = true ∧ p.shown = 3 ∧ ∃ v n g, p.plan = .show v n g
  | .Settle => p.locked = true ∧ x.kind = .Sign ∧ ∃ v A, p.plan = .tell v A
  | .Giving => p.locked = true ∧ x.kind = .Reshare ∧ ∃ v A, p.plan = .tell v A
  | .Storing => p.locked = true ∧ ∃ rho t s1, p.plan = .store rho t s1
  | .Dealing | .Answers => p.locked = false
  | _ => True
variable {O : Party.Oracles} {k : Core} {p : Node}
theorem Core.Next.kind {K} (h : k.Next p K) : k.task.kind ≠ .Reshare := fun e => by unfold Core.Next at h; rw [e] at h; exact h
/-- A task that signs has a key, and runs one to eight attempts at once. -/
theorem signing {x : task.Task} {y : Party.Task} (ht : TaskIs x y) (hv : y.Valid O) (hk : x.kind = .Sign) :
    1 ≤ x.at_once.val ∧ x.at_once.val ≤ 8 ∧ ∃ s s', x.sharing = some s ∧ y.sharing = some s' ∧ SharingIs s s' := by
  have e : y.kind = .sign := by rw [ht.kind, hk]; rfl
  have h := hv.2.2.2.2.2.2 e
  rw [ht.atOnce] at h
  obtain ⟨s', hs⟩ := Option.isSome_iff_exists.1 (hv.2.2.2.1.2 (by rw [e]; nofun))
  have := ht.sharing
  rw [hs] at this
  generalize x.sharing = o at this
  cases this
  exact ⟨h.2.2.1, h.2.2.2, _, _, rfl, hs, ‹_›⟩
theorem Core.At.shape {st} (h : k.At p st) (ht : TaskIs k.task p.task) (hv : p.task.Valid O) : Shape k.task p st := by
  have inset {γ : Type} {xs : List γ} {R W j} (h : k.InSet p xs R W (j + 1)) (hR : ∀ key a c, R key a c → ∃ n Q, Asked c n Q) :
      ∃ v n g, p.plan = .show v n g := by
    obtain ⟨h1, -, s, -, hs, -⟩ := signing ht hv h.1
    exact h.shows hs h1 (hR _)
  cases st
  case Dealing => exact h.1.1
  case Answers => exact h.elim (·.2.1.1) (·.1.1)
  case Products => exact ⟨h.1.1, h.2.2.1, h.2.2.2.1⟩
  case Folding =>
    obtain ⟨h1, h2, h3, K, h4, h5⟩ := h
    obtain ⟨v, f, e, hv, -⟩ := h5.more h2
    exact ⟨h1.1, h4.kind, v, _, e, hv.trans h3.symm⟩
  case Last =>
    obtain ⟨h1, h3, K, h4, h5⟩ := h
    obtain ⟨v, f, e, hv, -⟩ := h5.last
    exact ⟨h1.1, h4.kind, v, _, e, hv.trans h3.symm⟩
  case EchoView => exact ⟨h.1.1, h.2.elim (fun ⟨_, _, e⟩ => ⟨_, e⟩) fun ⟨_, _, _, e, _⟩ => ⟨_, e⟩⟩
  case Ends => obtain ⟨h1, K, -, u, g, e, -⟩ := h; exact ⟨h1.1, u, g, e⟩
  case Idle =>
    refine ⟨h.1, ?_⟩
    by_cases e : k.rest = []
    · exact .inl (e ▸ h.2.2.2).nil
    · exact .inr ((h.2.2.2.ask e).imp fun _ h => h.1)
  case EchoUse =>
    obtain ⟨h1, -, -, h⟩ := h
    refine ⟨h1, ?_⟩
    split at h
    exacts [let ⟨_, _, _, _, _, e, _⟩ := h; ⟨_, e⟩, let ⟨_, _, e⟩ := h; ⟨_, e⟩, let ⟨_, e⟩ := h; ⟨_, e⟩]
  case First =>
    refine ⟨h.1, h.2.1, h.2.2.elim (fun ⟨_, _, m, e⟩ => let ⟨v, g, e', _⟩ := key_first m; ⟨v, _, g, e.trans e'⟩) fun h => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, (suite k.task.form).joint = j + 1 := by cases k.task.form; exacts [⟨1, rfl⟩, ⟨2, rfl⟩]
    exact inset (hj ▸ h) fun _ _ _ h => ⟨_, _, h⟩
  case Second =>
    refine ⟨h.1, h.2.1, h.2.2.elim (fun ⟨_, _, v, g, _, e, _⟩ => ⟨v, _, g, e⟩) fun h => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, (suite k.task.form).joint - 1 = j + 1 := by cases k.task.form; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    exact inset (hj ▸ h.2) fun _ _ _ h => ⟨_, _, h⟩
  case Third => exact ⟨h.1, h.2.1, inset h.2.2.2.2.2 fun _ _ _ h => ⟨_, _, h.2.2⟩⟩
  case Settle => obtain ⟨h1, h2, -, v, A, _, e, -⟩ := h; exact ⟨h1, h2, v, A, e⟩
  case Storing => obtain ⟨h1, -, a, b, c, e, -⟩ := h; exact ⟨h1, a, b, c, e⟩
  case Giving => obtain ⟨h1, h2, v, e⟩ := h; exact ⟨h1, h2, v, _, e⟩
  all_goals trivial
end Refine.Gyre
