import Gyre.Adaptive.Witness.Runs
/-! # The claims on the reduction's system are not empty -/
noncomputable section
namespace Gyre.Adaptive.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial

/-- Witness. At 17 of 25 both circuits have a node that shows or tells after its dealings, as two clauses of `Linear` ask. -/
theorem opens (H : Bytes → Out) (E : Rho → Mat) :
    (∃ (sid : Sid big), ∃ D h V, (skeleton gyre H E sid (.dealt D h :: V)).1.front.1 ∈ ({3, 4} : Set ℕ)) ∧
    ∃ (sid : Sid bigB), ∃ D h V, (skeleton Gyre.Band.Engine.band H E sid (.dealt D h :: V)).1.front.1 ∈ ({3, 4} : Set ℕ) := by
  constructor
  · obtain ⟨ω, s, name, M, V, r, s1, o₁, o₂, P, σ, hr, -, -, -, hs⟩ := Gyre.Engine.Witness.released H E roomy []
    obtain ⟨x, -, -, a, -⟩ := ((reaches _ _ gyreGood H E ω roomy.ok).2 s hr).said _ _ _ (hs 0 (by simp)).2
    obtain ⟨D, h, W, e⟩ := ne_nil_of_kind (Γ := gyre) (H := H) (E := E) (fun b => by rw [b] at a; simp at a)
    exact ⟨_, D, h, W, e ▸ a⟩
  · obtain ⟨ω, s, name, M, V, r, o₁, o₂, o₃, P, σ, hr, -, -, -, -, -, -, hs⟩ := Gyre.Band.Engine.Witness.signs H E roomyB (0, 0, 0) []
    obtain ⟨x, -, -, a, -⟩ := ((reaches _ _ Gyre.Band.Engine.good H E ω roomyB.room.ok).2 s hr).said _ _ _ (hs 0 (by simp)).2
    obtain ⟨D, h, W, e⟩ := ne_nil_of_kind (Γ := Gyre.Band.Engine.band) (H := H) (E := E) (fun b => by rw [b] at a; simp at a)
    exact ⟨_, D, h, W, e ▸ a⟩
/-- A circuit that reads a held value. -/
def peek : Suite := ⟨1, 1, 1, fun _ => Unit, fun _ => [],
  fun _ τ => if τ 0 = 0 then .ret none else .ask ⟨[], []⟩ fun _ => .ret none, fun _ _ _ _ _ _ => .ret none⟩
/-- Control: `OnShares` fails for it. -/
theorem peek_fails : ¬ OnShares peek := fun h => by
  have a := congrArg (·.1.front.1) (h ⟨1, 1, 0, 0, 0, ∅, fun _ _ => 0⟩ (fun _ _ => 0) 0 2945 0 (fun _ => X)
    (.sign ⟨fun _ => none, [], 0, 0⟩ 0 1) [] 0)
  simp [program, programIn, peek, Gyre.Engine.sign, Plan.run, together, List.range_succ, bySums, Gyre.Engine.check, Plan.front, readAt] at a
abbrev one : Setup := ⟨1, 1, 1, 0, 0, ∅, fun _ _ => 0⟩
/-- The only party falls, and states shares under a header that no process made. -/
def liar : Adversary one := .ask (.fall 0) fun _ => .ask (.say 0 (.keygen, fun _ => some 0) (.shares [.dealt univ fun _ => none] []))
  fun _ => .ret (⟨fun _ => none, [], 0, 0⟩, [], ⟨[], 0, fun _ => true⟩)
/-- Control: `Apart` fails if it also counts the statements of fallen parties. -/
theorem liar_fails (Γ H E Q R g N rho t) (attempt : _ → Prog Q R _) :
    ¬ (play Γ H E (planted Γ H E g N rho t attempt) (mend Γ H E g rho t) ([], 0) liar |> Leaves fun (_, (s, _), _) =>
      ∀ i sid V v, (i, sid, .shares V v) ∈ s.said → Joined s sid V) := fun h => by
  have a := h 0
  simp only [liar, Prog.serve, answer, notMem_empty, not_false_eq_true, card_empty, Nat.lt_one_iff, and_self, if_true] at a
  simp only [pure, Prog.bind, mem_insert_self, Option.isSome_some, and_self, if_true] at a
  obtain ⟨y, hy, -⟩ := a _ _ _ _ (List.mem_cons_self ..) _ _ _ rfl 0 (mem_univ _) rfl
  cases hy
end Gyre.Adaptive.Witness
