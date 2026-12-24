import Gyre.Prf.Records.Statement.Code
import Gyre.Prf.Words.Proof.Code
import Gyre.Prf.Words.Proof.Read
/-! # The written code is free of prefixes, and the values read are close to uniform -/
noncomputable section
namespace Gyre.Prf.Records
open Common Classical Quantum Gyre.Records Gyre.Records.Typed.Lifted
open Gyre.Engine (Setup)
open Gyre.Keyed (Key Digest Long)
open Gyre.Prf.Words
variable {p : Setup} {π : Primitives}

section
variable [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK] [Parts π.kem.EK] [Parts π.kem.CT] [Parts π.sig.PK]
omit [Writes π.kem.EK] [Writes π.sig.PK] [Parts π.kem.EK] [Parts π.sig.PK] in
instance : Parts (Typed.Parcel π) := through (fun w => (w.ct, w.c, w.kappa, w.item)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
instance : Parts Typed.Job := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance : Parts (Typed.Node p π) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance : Parts (Typed.In p π) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
instance : Parts (Records.Late.In (kinds p π)) := ⟨fun a b _ _ h => by cases a <;> cases b <;>
    first | rfl | exact absurd (List.cons.inj h).1 (by decide) | (cases same (List.cons.inj h).2; rfl)⟩
end
theorem finite_typed (x : Typed.In p π) : Finite x.Out := by cases x <;> infer_instance
theorem finite_wide (z : Both p π ⊕ Column p) : Finite (Wide.Out z) := by
  rcases z with ((x | x | a) | x) | c
  exacts [finite_typed x, finite_typed x, inferInstanceAs (Finite (_ → Key)), by cases x <;> infer_instance, inferInstanceAs (Finite Long)]
theorem close_typed : ∀ x : Typed.In p π, Close x.law (Records.typed x)
  | .mask .. | .half .. | .tagKey .. | .tag .. => close_key | .kappa .. | .hash _ | .nonce .. => close_digest
  | .stream .. | .pad .. | .give .. => close_column | .coin _ => close_challenge
theorem close_late : ∀ x : Records.Late.In (kinds p π), Close x.law (Records.late x)
  | .hash _ | .kappa .. => close_digest | .challenge _ => close_challenge | .stream .. => close_column | .pad .. => close_element
theorem close_keys {n : ℕ} (h : n ≤ 2 ^ 25) : Close (unif (Fin n → Key)) fun w i => key w i := by
  have := Words.spread _ (place (M := 2 ^ 25) (fun i : Fin n => i.val) Fin.val_injective fun i => by omega) le_rfl near_bits
  rw [add_zero, one_pow, sub_self] at this
  exact any this Words.zero_le
end Gyre.Prf.Records
