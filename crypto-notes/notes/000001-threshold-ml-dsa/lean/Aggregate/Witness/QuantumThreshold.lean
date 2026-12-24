import Aggregate.Witness.QuantumTables
/-! A control for the threshold reading for readers: its premises can be met. -/
noncomputable section
namespace Aggregate.Silent.Readers.Witness
open Classical Common Common.Threshold _root_.Quantum Aggregate.Quantum Aggregate.Quantum.Tables Tables.Witness
variable (X : Fips204.Xof) (b : Fips204.Bound) (addr : Bytes → Bool) (rel : Aggregate.Shown → Unit → Prop) (encode whole)
  (y : Forgery (types (form X b addr rel) 1 Unit))

/-- One layer reads an entry, one queries the hash, one move asks for a corruption, and the mover ends with `y`. -/
def mover : Mover 1 (layout X b addr rel) Unit 1 (fun _ => none) encode whole := ⟨Pi.single ((fun _ => true), (fun _ => 0), ()) 1, fun _ =>
  .layer Finset.univ (fun _ => .ask (.inl (.inr (.inl true))) fun x =>
    .ret (if Digest.matrixOf x = none then 0 else 1 : ZMod 2))
    (.layer Finset.univ query (.ask (.inl (.inl (.corrupt 0))) fun _ => .ret y))⟩
/-- Static and adaptive corruption do not read the salt, and the mover keeps a budget. -/
def Met : Prop := (∀ f, Blind (Model.static (S := Game 1 (layout X b addr rel) (fun _ => none) encode whole) f) ∧
    Blind (Model.adaptive (S := Game 1 (layout X b addr rel) (fun _ => none) encode whole) f)) ∧
  (mover X b addr rel encode whole y).Meets ⟨1, 1, 0, 1, 1, 0, y.sig.1.1.length + 1, 0⟩

theorem met : Met X b addr rel encode whole y := by
  refine ⟨fun _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩, ?_, fun _ _ => trivial,
    fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨?_, ⟨le_rfl, fun _ => trivial⟩, fun _ => ?_⟩⟩
  · have one {S : Regs} {i : DecidableEq S.Basis} (z : S.Basis) : mass (@Pi.single _ (fun _ => ℂ) _ i z 1) = 1 := by
      rw [mass, Finset.sum_eq_single z (fun y _ hy => by simp [hy]) (by simp)]
      simp
    exact one _
  · refine (if_neg fun h => ?_).mpr ⟨fun _ => ⟨⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, le_rfl, le_rfl,
      (if_pos rfl).mpr ⟨le_rfl, le_rfl, le_rfl, fun _ => trivial⟩⟩
    have := congrFun h true
    cases this
  · exact (congrArg (· + 1) ((List.length_map _).trans (List.length_map _))).le
end Aggregate.Silent.Readers.Witness
