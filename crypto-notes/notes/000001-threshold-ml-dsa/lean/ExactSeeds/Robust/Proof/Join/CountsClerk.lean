import ExactSeeds.Robust.Proof.Join.Plan
import ExactSeeds.Robust.Proof.Join.CountsThrough
/-! # The counts of the reduction -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup Counting
open SlotBatch.Joined.Proof.Spent

namespace Counting
variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {W : World} {pk : Online.Key}
  {o : (W.Q ⊕ G.Hash) ⊕ G.Ask (rule J h) → Bool} {b a t n : ℕ} {u : (J pk.1.2).Calls → ℕ} {α : Type} {B : (J pk.1.2).Caller α}
/-- A mark that leaves offers out. -/
theorem through_free (U : Allows o 0 b a t u) (hB : B.Spent u n) : (through J h W pk B).Calls o n :=
  calls (map (Pays.run (I := fun _ _ => True) (m := 0) (fun x w m _ => pays_clerk U (I := fun _ _ => True)
    (fun w x m _ => .spend_map (b := 0) (free_simulate (cheap_back U w) x _) fun _ => ⟨trivial, fun _ => trivial⟩) pk x w m trivial)
    hB trivial).spent)
/-- A mark on offers. -/
theorem through_offers (U : Allows o 1 b a t u) (hB : B.Spent u n) : (through J h W pk B).Calls o n :=
  calls (map (Pays.run (I := fun w : Clerk J h pk.1.2 => Room w.inner.sim.1.runs) (m := 0)
    (pays_clerk U (I := fun w => Room w.sim.1.runs) (fun w x m r =>
      ((pays_simulate (cheap_back U w) x _ r).more (by omega)).map fun _ _ e => e) pk)
    hB ⟨∅, le_rfl, fun _ _ _ e => by cases e⟩).spent)
end Counting

theorem counted : Counted := by
  intro W Γ G J h pk α B n K
  refine ⟨through_free (b := 1) (a := 0) (t := 0) ?_ (add (.of_calls K.chains) (.of_calls K.steps)),
    through_free (b := 0) (a := 1) (t := 0) ?_ (add (.of_calls K.leaves) (scale Γ.N (.of_calls K.lists))),
    through_free (b := 0) (a := 0) (t := 1) ?_ (add (.of_calls K.tops) (.of_calls K.lists)),
    through_free (b := 0) (a := 0) (t := 0) ?_ (.of_calls K.apart), through_free (b := 0) (a := 0) (t := 0) ?_ (.of_calls K.steps),
    through_offers (b := 0) (a := 0) (t := 0) ?_ (mono (add (.of_calls K.hashes) (scale 16 (add (add (add (.of_calls K.starts)
      (.of_calls K.batchLists)) (.of_calls K.rounds)) (.of_calls K.readies)))) (Nat.add_le_add_right (Nat.le_add_right ..) _)),
    through_free (b := 0) (a := 0) (t := 0) ?_ (.of_calls K.roots), through_free (b := 0) (a := 0) (t := 0) ?_ (.of_calls K.lists),
    through_free (b := 0) (a := 0) (t := 0) ?_ (free B), through_free (b := 0) (a := 0) (t := 0) ?_ (free B)⟩
  all_goals
    constructor
    case reply => rintro i au n e (_ | _) (_ | _) <;> simp
    case chain => intro z e; cases z <;> first | cases e; done | simp
    case tally => intro z; cases z <;> simp [tallyCost]
    case own =>
      intro z
      cases z
      case tally z => cases z <;> simp
      all_goals simp
    case hash => rintro (z | z) <;> simp [batchCost]
    all_goals simp
end ExactSeeds.Robust.Join.Proof
