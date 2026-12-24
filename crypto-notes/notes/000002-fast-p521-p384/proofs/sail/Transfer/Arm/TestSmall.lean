import Transfer.Arm.Signed
import Transfer.ArmPlan
/-! # What the words of machine_aarch64.S may need -/
noncomputable section
namespace SailArm.Code.Small
open Isa Isa.Core Isa.Link Compose Compose.Arm NistP.Small.A64

/-! ## Statements (trusted) -/

/-- What the core has in the mode m: DIT and SB as the mode says, SVE2 for its fields -/
def features (sve : Bool) (m : Nat) : List Need := (if m.testBit 3 then [.dit] else []) ++ (if m.testBit 4 then [.sb] else []) ++ if sve then [.sve2] else []

/-! ## Proofs -/

def allowed (x : Instr) : List Need := (if offered 16 x then [] else [.dit]) ++ (if offered 8 x then [] else [.sb]) ++ if NistP.Small.A64.plain x then [] else [.sve2]
def test : Test := planned plan allowed
theorem fixed_apart : apart plan machine = true := by decide +kernel
theorem allowed_in (a : offered m x = true) (b : sve = true ∨ NistP.Small.A64.plain x = true) : ∀ f ∈ allowed x, f ∈ features sve m := by
  simp only [allowed, List.forall_mem_append]
  simp only [offered, Bool.and_eq_true, Bool.or_eq_true] at a
  simp only [features, offered, List.mem_append, show Nat.testBit 16 3 = false from rfl, show Nat.testBit 16 4 = true from rfl, show Nat.testBit 8 3 = true from rfl, show Nat.testBit 8 4 = false from rfl]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> split <;> simp_all <;> grind

end SailArm.Code.Small
