import ExactSeeds.Robust.Proof.Join.CountsPays
import ExactSeeds.Robust.Proof.TopCallsFront
/-! # The calls of the order of acts of runs, where only a reply with a list pays for a test -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Counting
open Classical Finset Function Common Engine
open SlotBatch.Joined.Proof.Spent
open RobustTools (Committing)
open Robust.Proof (Priced chaining price front_price)

section Tally
variable {H : Type} [Fintype H] {S : Committing H} {a t : ℕ}
/-- A call on a commitment costs `a`, and a call on a root costs `t`. -/
def tallyCost (a t : ℕ) : S.Hash → ℕ | .commit .. => a | .root .. => t
omit [Fintype H] in
theorem spent_leaves (κ : S.Key) (E) (l : List H) : (Committing.leaves κ E l).Spent (tallyCost a t) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    exact bind (a := a) (call' le_rfl) (fun _ => last ih fun _ => trivial) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem spent_test (s : S.State) (κ strict j E) : (s.test κ strict j E).Spent (tallyCost a t) (Fintype.card H * a + t) := by
  unfold Committing.State.test
  split
  · split
    · refine ite (map (bind (b := t) (spent_leaves ..) (fun _ => last (call' le_rfl) fun _ => trivial) ?_)) trivial
      rw [length_toList]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_univ _)) _
    · trivial
  · trivial
end Tally

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool}
  {up : (y : Q₀) → Prog Q R (R₀ y)} {table : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out}
  {pk : Online.Key} {side : G.Side ρ Q R τ} {b p : ℕ}
/-- The marked calls of an ask on runs: `b` for a step, and `p` more for a list. -/
def askPrice (b p : ℕ) : G.Ask ρ → ℕ
  | .start .. | .audit .. => b
  | .reply _ _ _ _ _ list => (if list = none then 0 else p) + b
  | _ => 0
/-- The ask is on items, runs or audits. -/
def OnRuns : G.Ask ρ → Prop | .account .. | .answer .. => False | _ => True
theorem calls_runs (hu : ∀ y, (up y).Calls o 0) (ho : ∀ z, (table z).Calls o 1) (hb : ∀ z, chaining z → (table z).Calls o b)
    (hh : ∀ x, (hash x).Calls o 0) (hs : Priced o 0 p 0 side) (x : G.Ask ρ) (hx : OnRuns x) (s : G.Mem ρ × τ) :
    (front up table hash pk side (.inr x) s).Calls o (askPrice b p x) := by
  have all := front_price (up := up) (pk := pk) (k := fun z => if chaining z then b else 1) (b := b) (d := max b 1) hu
    (fun z => by split; exacts [hb z ‹_›, ho z]) (fun z e => (if_pos e).le) (fun z _ => by split <;> simp) hh hs (.inr x) s
  cases x
  case account => exact hx.elim
  case answer => exact hx.elim
  case reply i au n e root list =>
    have takes' (m i n u e root x) := hs.takes (pk := pk) (fun _ _ _ => hb _ rfl) hh m i n u e root x
    obtain ⟨m, s⟩ := s
    unfold front; dsimp only
    split
    · refine .ite (Prog.Calls.bind ?_ fun _ => .ite ((hs.closes ..).mono (Nat.zero_le _)) (.ite trivial (takes' ..)))
        ((takes' ..).mono (Nat.le_add_left _ _))
      cases list
      exacts [trivial, hs.passes ..]
    · trivial
  all_goals exact all
end ExactSeeds.Robust.Join.Proof.Counting
