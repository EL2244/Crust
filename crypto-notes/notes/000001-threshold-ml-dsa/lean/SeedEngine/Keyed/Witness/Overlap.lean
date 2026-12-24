import SeedEngine.Witness.ProgramFewRings
import SeedEngine.Keyed.Statement.Worlds

/-! # Programs that give one position of a stream to unlike places -/
noncomputable section
namespace SeedEngine.Keyed.Witness.Overlap
open Common Finset Function Classical Setting SeedEngine.Witness SeedEngine.Witness.Late

/-- Each program relabels the values of each use in a way of its own. -/
def relabel (G : Setting) (σ : G.Program → (u : G.Use) → Use.Ans G u ≃ Use.Ans G u) : G.Keying where
  Key := Fin (2 ^ 256)
  Raw := Use.Ans G
  read P u := σ P u
  Other := Unit
  Out _ := Bool

theorem relabel_reads (G : Setting) (X : G.Profile) (σ) : (relabel G σ).Reads X 0 1 :=
  ⟨le_rfl, fun x y _ u => (statDist_eq_zero.2 (unif_map_equiv (σ y.prog u))).le, .inl rfl⟩

variable (Z : SeedEngine.Witness.Sizes)

/-- Swaps the pads of the input and of the kept place, which hold residues. -/
def swapPads : (G Z).Msg ≃ (G Z).Msg :=
  Function.Involutive.toPerm (fun m x => match x with
    | .prog .input => (m (.prog .gate) : ZMod SeedEngine.q)
    | .prog .gate => (m (.prog .input) : ZMod SeedEngine.q)
    | x => m x) (fun m => funext fun x => by
      cases x with
      | prog p => cases p <;> rfl
      | _ => rfl)

/-- Programs that fold read the pad of the kept place at the position that the others give to the input, which takes no pad. -/
def ways (P : (G Z).Program) : (u : (G Z).Use) → Use.Ans (G Z) u ≃ Use.Ans (G Z) u
  | .pad .. => if P.blocks (.odd ()) = [] then .refl _ else swapPads Z
  | _ => .refl _

/-- **Layouts may differ.** Two programs that meet all rules give one position to unlike places, of which only one takes a pad. The premise
on reading holds, and the programs do not read alike. -/
theorem overlap : (G Z).Ok ∧ (∃ M, (X Z).Ok M) ∧ (relabel (G Z) (ways Z)).Reads (X Z) 0 1 ∧
    (∀ r g a (m : (G Z).Msg), (relabel (G Z) (ways Z)).read (prog Z true false) (.pad r g a) m (.prog .gate) =
      (relabel (G Z) (ways Z)).read (prog Z false false) (.pad r g a) m (.prog .input)) ∧
    ¬ ∃ P, (relabel (G Z) (ways Z)).Alike (X Z) P := by
  have a : ¬ (prog Z true false).blocks (.odd ()) = [] := by
    change ¬ List.replicate 6 8 = []
    simp
  have b : (prog Z false false).blocks (.odd ()) = [] := rfl
  refine ⟨(late_ok Z).1, (late_ok Z).2, relabel_reads _ _ _, fun r g x m => ?_, fun ⟨P, h⟩ => ?_⟩
  · simp only [relabel, ways, if_neg a, if_pos b]
    rfl
  · have e := (h (0, true, false) _ rfl).trans (h (0, false, false) _ rfl).symm
    have e' := congrFun (congrFun (congrFun e (.pad 0 0 s(0, 0))) (fun x => match x with
      | .prog .input => (1 : ZMod SeedEngine.q) | _ => 0)) (.prog .gate)
    simp only [relabel, ways, if_neg a, if_pos b] at e'
    exact absurd (show (1 : ZMod SeedEngine.q) = 0 from e') one_ne_zero

end SeedEngine.Keyed.Witness.Overlap
