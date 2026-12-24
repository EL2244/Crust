import Small.LiftRun
import OnBinary.Ends
import OnBinary.Binaries
import OnProgram.Entry
import Sponge.SignerPlace
/-! The binaries carry out the program on the processor model. -/
namespace MlDsa.Processor
open Lang Small.Bridge

/-- The small machine for each processor, its view of the model, the image, and the operation at each byte. -/
def smallTarget : Bool → Small.Target | false => Small.X64.target | true => Small.A64.target
def smallView : Bool → View | false => Small.X64.full | true => Small.A64.view
def binImage (i : Bool) : Image := (signer (fun _ : Unit => PCode.verify) i).I
def binOps (i : Bool) : Nat → Option Small.Mop := Lift.op (smallTarget i) (binImage i).bytes.toArray
/-- The leakage of the machine from the leakage of the program. -/
noncomputable def binShows {ε : Type} (code : ε → Proc) (i : Bool) : ε → Place → Tr := Lift.shows (smallView i) (binOps i) (Small.binShows code i)
/-- From the function and the addresses and lengths of a call: the leakage of the compiled sponge. -/
def binHashes (i : Bool) : Dom → List Nat → List (List Nat) := Lift.hashes (smallView i) (binOps i) (binImage i).hooks (Small.binHashes i)
end MlDsa.Processor

namespace MlDsa.OnBinary
open Lang Processor Small.Bridge
/-- What the code of the hash functions shows over a permutation. -/
def binSponge (i : Bool) : Dom → List Nat → List (List Nat) := Lift.hashes (smallView i) (binOps i) (binImage i).hooks (Small.binSponge i)
/-- What the code of Keccak-f shows. -/
def binKeccak (i : Bool) : List Nat → List (List Nat) := Lift.permutes (smallView i) (binOps i) (place i) (Small.binKeccak i)
variable {ε : Type} {code : ε → Proc}
theorem fitted : ∀ i, Lift.Fine (smallTarget i) (smallView i) (signer code i)
  | false => ⟨.inl ⟨rfl, rfl⟩, rfl, (by decide +kernel : 2 ≤ BinX64.stack),
      (by decide +kernel : ∀ h ∈ BinX64.hooks.map (·.2), h.2.2 < 30 ∧ Lift.hook (BinX64.hooks.map (·.2)) h.2.1 (2 * h.2.2 + 7) = h.1)⟩
  | true => ⟨.inr ⟨rfl, rfl⟩, rfl, (by decide +kernel : 2 ≤ BinA64.stack),
      (by decide +kernel : ∀ h ∈ BinA64.hooks.map (·.2), h.2.2 < 30 ∧ Lift.hook (BinA64.hooks.map (·.2)) h.2.1 (2 * h.2.2 + 7) = h.1)⟩
theorem small (i : Bool) : Small.signer code i = Lift.binary (smallTarget i) (signer code i) := by cases i <;> rfl
theorem image (i : Bool) : binImage i = (signer code i).I := by cases i <;> rfl
theorem entry_lt (i : Bool) (e : ε) : ((signer code i).entry e).1 < 2 ^ 33 := by
  have k : ∀ l : List (String × Nat × Nat), (∀ x ∈ l, x.2.1 < 2 ^ 33) → ∀ a, ((l.lookup a).getD (0, 0)).1 < 2 ^ 33 := fun l h a => by
    cases z : l.lookup a with
    | none => decide
    | some x => obtain ⟨_, _, m, -⟩ := List.lookup_eq_some_iff.1 z; exact h (a, x) (by simp [m])
  cases i
  · exact k BinX64.entries (by decide +kernel) _
  · exact k BinA64.entries (by decide +kernel) _
variable (he : ∀ e, code e ∈ OnProgram.entries) (i : Bool)
include he
theorem implements : Ends.Implements (signer code i) code (binShows code i) := by
  rw [binShows, binOps, image (code := code)]; exact Lift.implements (fitted i) (small i ▸ (Small.bin_ends he i).1)
theorem real : Ends.Real (signer code i) code (binHashes i) := by
  rw [binHashes, binOps, image (code := code)]; exact Lift.real (fitted i) (small i ▸ (Small.bin_ends he i).1) (small i ▸ (Small.bin_ends he i).2.1)
theorem wipes : Ends.Wipes (signer code i) code := Lift.wipes (fitted i) (small i ▸ (Small.bin_ends he i).2.2.1)
theorem shell : ∃ H : Shell ε, H.Ok (signer code i) code :=
  Lift.shell (fitted (code := code) i).pair (fitted i).target (entry_lt i) (small i ▸ (Small.bin_ends he i).2.2.2.2.2)
theorem sponged_of : Ends.Sponged (place i) (signer code i) code (binSponge i) := by
  rw [binSponge, binOps, image (code := code)]
  exact Lift.sponged (fitted i) (small i ▸ (Small.bin_ends he i).1) (small i ▸ (Small.bin_ends he i).2.2.2.1)
theorem permutes_of : Ends.Permutes (place i) (signer code i) code (binKeccak i) := by
  have h := Small.bin_ends he i
  rw [binKeccak, binOps, image (code := code)]
  exact Lift.permuted (fitted i) (small i ▸ h.1) (small i ▸ h.2.2.2.1) (small i ▸ h.2.2.1) (small i ▸ h.2.2.2.2.1)
end MlDsa.OnBinary
