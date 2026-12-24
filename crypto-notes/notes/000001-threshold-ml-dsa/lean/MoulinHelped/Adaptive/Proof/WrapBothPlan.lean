import MoulinHelped.Adaptive.Proof.SaneDefs
import MoulinHelped.Adaptive.Proof.HeldBase
/-! # The game with falls and the static game have one value on events at the parties outside C

The adversary A has any output. For a set C there is one static adversary B. It gives none if it gives up, and otherwise the output of A
with the parties of all runs after the commit point, which translate the numbers of runs. Payoffs read the state after the commit point. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β : Type} (g : Oracles)

/-- The number of run c among the runs of parties outside C, where L lists the parties of all runs. -/
def handle (C : Finset (Party G)) (L : List (Party G)) (c : ℕ) : ℕ := (L.take c).countP (· ∉ C)
/-- The state s' of the static game holds what the parties outside C hold in s. -/
structure Mirror (C : Finset (Party G)) (s s' : State G) : Prop where
  runs : s'.runs = s.runs.filter (·.party ∉ C)
  tags : s'.tags = s.tags.filter (·.1 ∉ C)
  stored : s'.stored = s.stored.filter (·.1 ∉ C)
  marks : s'.fast.marks = s.fast.marks.filter (·.1.1 ∉ C)
  waits : ∀ c a, s.runs[c]? = some a → a.party ∉ C → s'.fast.waits.lookup (handle C (s.runs.map (·.party)) c) = s.fast.waits.lookup c
  sessions : s'.sessions ⊆ s.sessions
/-- The value of the game with falls where no flag is set, the parties of C have fallen, and the caps hold. -/
def fallsOn (C : Finset (Party G)) (pay : α → State G → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) : ℝ≥0∞ :=
  Hop.val (flagged (realHost g)) (fun o z => if z.2 = false ∧ z.1.1.fallen = C ∧ z.1.1.Capped then pay o z.1.1.s else 0) A ((.init, ()), false)
/-- The payoff of the static game, which is 0 on a loss and where the static adversary gives up. -/
def heldOf [Bad] (pay : β → State G → ℝ≥0∞) : Pay (heldOn G g (fun _ => drawWideMask) State.padded) (Option β) :=
  fun o h => if h.lost then 0 else o.elim 0 (pay · h.s)
def WrapsBoth : Prop := ∀ (G : Setup) (α : Type) g (C : Finset (Party G)) (A : Prog (Act G) Act.Reply α), G.Fit → G.Bears C → letI := Bad.of C
  ∃ B : Prog (Move G) Move.Reply (Option (α × List (Party G))),
    ∀ (pay : α → State G → ℝ≥0∞) (pay' : α × List (Party G) → State G → ℝ≥0∞),
      ((∀ o (z : Stand G) s', z.Sane → z.fallen = C → Mirror C z.s s' → pay o z.s ≤ pay' (o, z.s.runs.map (·.party)) s') →
        fallsOn g C pay A ≤ worth Task.plan (heldMode g 0) (heldOf g pay') B Held.init) ∧
      ((∀ o (z : Stand G) s', z.Sane → z.fallen = C → Mirror C z.s s' → pay' (o, z.s.runs.map (·.party)) s' ≤ pay o z.s) →
        worth Task.plan (heldMode g 0) (heldOf g pay') B Held.init ≤ fallsOn g C pay A)

theorem filter_place {α : Type} (p : α → Bool) : ∀ (l : List α) (n : ℕ), (∀ y ∈ l[n]?, p y = true) → (l.filter p)[(l.take n).countP p]? = l[n]?
  | [], n, _ => by simp
  | a :: l, 0, e => by simp [e a rfl]
  | a :: l, n + 1, e => by
    have := filter_place p l n e
    by_cases ha : p a = true <;> simp [ha, this]
/-- A run of a party outside C stands at its handle. -/
theorem Mirror.get {C : Finset (Party G)} {s s' : State G} {c : ℕ} {a : OnlineRun G} (h : Mirror C s s') (hc : s.runs[c]? = some a) (ha : a.party ∉ C) :
    s'.runs[handle C (s.runs.map (·.party)) c]? = some a := by
  rw [h.runs, handle, ← List.map_take, List.countP_map, ← hc]
  exact filter_place _ _ _ fun y hy => by
    obtain rfl : y = a := Option.some.inj (hy.symm.trans hc)
    exact decide_eq_true ha
/-- Shares disagree in the static state if and only if they do so outside C. -/
theorem Mirror.torn [Bad] {C : Finset (Party G)} {s s' : State G} (h : Mirror C s s') : s'.Torn ↔ (s.outside C).Torn := by
  simp only [State.SplitShares, State.Anchored, State.SharesAgree, h.runs, h.stored, State.outside]
theorem Mirror.guessed [Bad] {C : Finset (Party G)} {s s' : State G} (h : Mirror C s s') : s'.Guessed ↔ (s.outside C).Guessed :=
  State.guessed_runs h.runs h.stored
theorem heldOf_ok [Bad] {pay : β → State G → ℝ≥0∞} (most : ∀ o s, pay o s ≤ 1) : (heldOn G g _ _).Ok (heldOf g pay) := by
  have h := heldPay_ok (G := G) g (fun _ => drawWideMask) State.padded
  refine ⟨fun o s => ?_, ⟨h.lost.1, fun o s hs => if_pos hs, h.lost.2.2⟩, h.kin⟩
  unfold heldOf
  split_ifs
  · exact zero_le_one
  · rcases o with _ | o
    exacts [zero_le_one, most o _]
end MoulinHelped.Adaptive
