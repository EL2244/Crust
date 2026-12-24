import Aggregate.Readers.Main
/-! The types and budgets over which the quantum claims range have members. -/
noncomputable section
namespace Aggregate.Quantum.Tables.Witness
open Classical Common _root_.Quantum Form

/-- The hash has finitely many inputs, and its values form a group. -/
def Typed {Stmt : Type} (S : ProofSystem Stmt) : Prop := Nonempty (Fintype S.In) ∧ Nonempty (AddCommGroup S.Out)
/-- The built proof systems are so. For each form, layout and submission, and a check with at most `c` calls, the reader that hands in
this submission keeps a budget. -/
def Members : Prop := ((∀ F, Typed (Outer.system F)) ∧ (∀ F, Typed (RingForm.Outer.system F)) ∧ (∀ M len, Typed (More.system M len)) ∧
    (∀ F J, Typed (Tree.system F J)) ∧ (∀ F, Typed ((High.engine F).system F)) ∧ Typed Flat.system ∧ Typed Flat.digestSystem ∧
    Typed Flat3.system ∧ Typed Half.system ∧ ∀ (E : Type) [Field E] [Algebra Iop.Fields.K E] [Fintype E] (c : Registered.Coins E)
      [Fact (c.hw ≤ 8)], Typed (Registered.system c)) ∧
  ∀ (Γ Place) [Fintype Place] (D : DigestScheme Place) (F : Form Γ D) (Y : Layout F) [Fintype F.proof.In] [LinearOrder F.proof.In]
    [Inhabited F.proof.Out] [AddCommGroup F.proof.Out] U c (y : F.Sub × F.proof.Pf),
    (∀ x π, (F.proof.verify x π).Calls (fun _ => true) c) →
    Reader.Meets (⟨fun _ => 1, fun _ => .ret y⟩ : Reader U Y Unit 0) ⟨0, 0, 0, 0, 0, 0, (Y.names y.1).length, c⟩

theorem members : Members := by
  have a : Nonempty (Fintype (Option (Fin 8 → Iop.Word) × Iop.Compile.Cell Reader.Srt)) := ⟨inferInstance⟩
  have b : Nonempty (Fintype (Option (Fin 8 → Iop.Word) × Iop.Compile.Cell Flat3.Srt)) := ⟨inferInstance⟩
  have a' : Nonempty (Fintype (Option (Fin 8 → Iop.Word) × Iop.Compile.Cell (Outer.Named Reader.Srt (Fin 8 → Iop.Word)))) := ⟨inferInstance⟩
  have b' : Nonempty (Fintype (Option (Fin 8 → Iop.Word) × Iop.Compile.Cell (Outer.Named Flat3.Srt (Fin 8 → Iop.Word)))) := ⟨inferInstance⟩
  have g (n : ℕ) : Nonempty (AddCommGroup (Fin n → Iop.Word)) := ⟨inferInstance⟩
  refine ⟨⟨fun _ => ⟨a, g _⟩, fun _ => ⟨a, g _⟩, fun _ _ => ⟨a, g _⟩, fun _ _ => ⟨a, g _⟩, fun _ => ⟨b, g _⟩, ⟨a', g _⟩, ⟨a', g _⟩,
    ⟨b', g _⟩, ⟨b', g _⟩, fun E _ _ _ c _ => ⟨(⟨inferInstance⟩ : Nonempty (Fintype (Registered.In c))), g _⟩⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨by simp [mass], h, fun _ => ⟨trivial, trivial, le_rfl⟩⟩⟩
end Aggregate.Quantum.Tables.Witness
