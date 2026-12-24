import TCB.Means
/-! # External functions can answer two equal calls differently -/
namespace PQ
open NistP.Edge

/-- No arguments, and any value as the result. -/
def loose : Meaning where
  sig := { a64 := false, params := [], status := true }
  pre _ := True
  post _ _ := True

/-- Returns the parity of the number of earlier calls, which it counts in block 0. -/
def counting : Outside := fun _ _ m =>
  some (.int ((m[0]?.map (·.past)).getD 0 % 2), m.modify 0 fun b => if b.writable then { b with past := b.past + 1 } else b)

theorem counting_obeys (f) : Obeys counting f loose := fun m args _ ⟨ins, fl⟩ _ => by
  have two : ∀ n, n % 2 = 0 ∨ n % 2 = 1 := fun n => by omega
  have out : ∀ n < 2, ∃ o : Bytes, (encode 8 (.int n)).getD [] = cells o := fun n _ =>
    ⟨(List.range 8).map fun i => (UInt8.ofNat (n >>> (8 * i))).toBitVec, by simp [encode, cells]⟩
  obtain ⟨o, ho⟩ := out ((m[0]?.map (·.past)).getD 0 % 2) (by omega)
  refine ⟨ins, [o], _, _, fl, rfl, trivial, by simp [Sig.outCells, loose, ho], ⟨_, by omega, rfl⟩, by simp, fun b => ?_, fun b k => .inl ?_⟩
  · simp only [form, Array.getElem?_modify]
    split
    · cases m[b]? with
      | none => rfl
      | some x => cases e : x.writable <;> simp [e]
    · rfl
  · simp only [Mem.cell, Array.getElem?_modify]
    split
    · cases m[b]? with
      | none => rfl
      | some x => cases e : x.writable <;> simp [e]
    · rfl

theorem twice : ∃ X, Obeys X "f" loose ∧ ∃ m v m' v' m'', X "f" [] m = some (v, m') ∧ X "f" [] m' = some (v', m'') ∧ v ≠ v' :=
  ⟨counting, counting_obeys _, #[⟨#[], true, 1, none, 0⟩], _, _, _, _, rfl, rfl, by decide⟩

end PQ
