import Moulin.Proof.Majority.Grant.UpperBase
import MoulinUnaided.Whole.Digest.Layer
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical
open _root_.Common (ofCoins Two)
open _root_.Common (Nothing)
open Moulin.Proof.Taken
variable {G : Setup} {It Pad Share Long P σ₀ Q O E α κ : Type} {R : Q → Type}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

variable (st : Party G → Moulin.Engine.Task G → List E) (nt : ℕ → Party G → It → List E)
def Deed.notes : Deed G It O → List E | .start j t => st j t | .net r j x => nt r j x | _ => []
def Turn.notes : Turn G It O → List E | .start j t _ => st j t | .net r j x => nt r j x | _ => []
variable {st nt} {B : Stack G It Pad Share Long σ₀ R}
theorem deed_notes {A nb v off} {b : Book G It} {y d} (e : b.deed A B nb v off y = some d) : d.notes st nt = y.notes st nt := by
  cases y <;> simp only [Book.deed, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at e
  all_goals obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := e; rfl
structure Stack.Faithful (B : Stack G It Pad Share Long σ₀ R) (st : Party G → Moulin.Engine.Task G → List E) (nt : ℕ → Party G → It → List E)
    (note : Q → List E) : Prop where
  free : ∀ q, B.free q → note q = []
  look : Grant.Coins (note · = []) B.look
  act : ∀ d, Grant.Coins (fun q => ∀ e ∈ note q, e ∈ d.notes st nt) (B.act d)
def Call.notes (st : Party G → Moulin.Engine.Task G → List E) (nt : ℕ → Party G → It → List E) : Call B → List E | .pass y .. => y.notes st nt | _ => []

end MoulinUnaided.Whole.DigestLayer
