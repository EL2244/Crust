import ExactSeeds.Robust.Proof.BoxDefs
import ExactSeeds.Robust.Proof.FrontsCalls
/-! The counts of acts on tallies. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Box
open Classical Finset Function Common Engine Setup
open RobustTools (Committing)

/-- The mark `o` on acts of tallies, read on all calls. -/
def onActs (X : Setup) (o : X.Act → Bool) : X.Split → Bool
  | .inl (.inr y) => o y
  | _ => false
/-- A mark on acts of tallies is counted by a mark on asks that covers the cost of each ask. -/
theorem served_of (X : Setup) (μ : X.G.Streams) {α : Type} (B : X.Caller α) {o : X.Act → Bool} {p : X.In → Bool} {n : ℕ} (a b c : ℕ)
    (h : B.Calls p n) (e : ∀ y, cost (fun z => (o (.hash z)).toNat) a b c y ≤ (p y).toNat)
    (commit : ∀ g j f d, (o (.commit g j f d)).toNat ≤ a) (root : ∀ g j r, (o (.root g j r)).toNat ≤ b)
    (list : ∀ g j E, (o (.list g j E)).toNat ≤ c) : (X.served μ B).Calls (onActs X o) n := by
  refine .map (((h.serve (k := 1) fun y s => ?_) _).mono (by omega))
  have act (y) : (X.act y).Calls (onActs X o) (o y).toNat := Prog.Calls.call (R := Split.Ans X) (.inl (.inr y))
  have rest (z) (hz : ∀ t, z ≠ .tally t) : (X.splitCall z).Calls (onActs X o) 0 := by
    cases z
    case tally t => exact (hz t rfl).elim
    all_goals exact Prog.Calls.call_zero (R := Split.Ans X) rfl _
  refine (calls_front (k := fun z => (o (.hash z)).toNat) (a := a) (b := b) (c := c) (side := X.split μ)
    (hash := fun y => pure (X.H y)) (·.elim) rest (fun z => act _) (fun _ => trivial) (fun _ _ => .map (.map (quiet_memory ..)))
    (fun _ _ _ _ _ => .map ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ _ => .map (.map ((act _).mono (commit ..))))
    (fun _ _ _ _ => .map (.map ((act _).mono (root ..)))) (fun _ _ _ _ => .map (.map ((act _).mono (list ..))))
    (fun _ _ _ _ _ => .map (.map (quiet_talk _ (fun _ _ _ => rest _ fun _ e => by cases e) (fun _ => .sample _ _) _ _ _)))
    (fun _ _ _ _ _ => .map fun _ => trivial) y s).mono ?_
  simpa using e y
/-- The program with the parties behind it keeps to the counts of tallies. -/
theorem served_calls (X : Setup) (E : Rho → Mat) (μ : X.G.Streams) {α : Type} (B : X.G.Caller X.ρ (.plain X.H E) α) (n : Counts)
    (hn : n.Bound B) :
    (X.served μ B).Calls (onActs X fun | .hash (.commit ..) => true | _ => false) n.leaves ∧
    (X.served μ B).Calls (onActs X fun | .hash (.root ..) => true | _ => false) n.tops ∧
    (X.served μ B).Calls (onActs X fun | .commit .. => true | _ => false) n.steps ∧
    (X.served μ B).Calls (onActs X fun | .root .. => true | _ => false) n.roots ∧
    (X.served μ B).Calls (onActs X fun | .list .. => true | _ => false) n.lists := by
  refine ⟨served_of X μ B 0 0 0 hn.leaves ?_ ?_ ?_ ?_, served_of X μ B 0 0 0 hn.tops ?_ ?_ ?_ ?_, served_of X μ B 1 0 0 hn.steps ?_ ?_ ?_ ?_,
    served_of X μ B 0 1 0 hn.roots ?_ ?_ ?_ ?_, served_of X μ B 0 0 1 hn.lists ?_ ?_ ?_ ?_⟩ <;> try (intros; exact le_rfl)
  all_goals
    rintro ((y | z) | y)
    · exact y.elim
    · cases z
      case tally t => cases t <;> exact le_rfl
      all_goals exact le_rfl
    · cases y
      case reply root list => cases root <;> cases list <;> simp [cost]
      all_goals exact le_rfl
end ExactSeeds.Robust.Proof.Box
