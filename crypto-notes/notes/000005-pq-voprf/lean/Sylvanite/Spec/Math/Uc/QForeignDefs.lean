import Sylvanite.Spec.Math.Uc.QConjDefs
import Sylvanite.Spec.Math.Quantum.Phys
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
/-!
The foreign hop. The oracle has three parts: `K` binds references to keys, `T` holds the last
hashes, `Z` is the rest. In world 1 an output is read from `T` under the key of a loaded public
key. In world 2 it is read at its name, and queries to `T` are renamed under extracted keys.
-/
open ENNReal Filter
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {K T Z : Type}

abbrev Q3 (K T Z : Type) := K ⊕ (T ⊕ Z)
abbrev R3 (RK : K → Type) (A : Type) (RZ : Z → Type) : Q3 K T Z → Type :=
  SumR RK (SumR (fun _ => A) RZ)

/-- The protocol's side of the hop. -/
structure Foreign (RK : K → Type) (T : Type) (RZ : Z → Type) (N Ref Key Ld CK : Type) where
  col : T → Ref
  colN : N → Ref
  /-- Validation. It also returns the extractor for this key, a function of the view. -/
  load : Ld → Comp (K ⊕ Z) (SumR RK RZ) (Option (CK × (Part RK → Option Key)))
  ref : CK → Ref
  keyOf : CK → Key
  /-- The name of an input under a key, the input of a name, and the key that a view names. -/
  name : Key → T → Comp Z RZ (Option N)
  point : Key → N → Comp Z RZ (Option T)
  find : Part RK → Ref → Comp Z RZ (Option Key)

namespace Foreign
variable {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK : Type}
/-! ### World 2: its oracle, the calls its transformer answers, and the transformer -/

/-- Calls that the transformer of world 2 answers: pinning honest references, and loading. -/
inductive FQ (Ref Ld : Type)
  | pin (l : List Ref)
  | load (l : Ld)
abbrev FR (CK : Type) : FQ Ref Ld → Type
  | .pin _ => Unit
  | .load _ => Option CK

variable {M : Reg (Q3 K T Z)}
variable [DecidableEq Ref]

variable [DecidableEq K] [DecidableEq T] [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)]
  [∀ c, Nonempty (RK c)] [Fintype A] [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)]

instance (q : Q3 K T Z) : Fintype (R3 RK A RZ q) := by rcases q with q | q | q <;> infer_instance
instance (q : Q3 K T Z) : Nonempty (R3 RK A RZ q) := by rcases q with q | q | q <;> infer_instance

/-- The oracle of world 2. -/
abbrev Q2 (T N Z : Type) := (T ⊕ N) ⊕ Z
abbrev R2 (A : Type) (RZ : Z → Type) : Q2 T N Z → Type := SumR (fun _ => A) RZ
instance (q : Q2 T N Z) : Fintype (R2 A RZ q) := by rcases q with q | q <;> infer_instance
instance (q : Q2 T N Z) : Nonempty (R2 A RZ q) := by rcases q with q | q <;> infer_instance

variable (A M) in
/-- A physical transformer, with the keys that it has fixed. -/
structure Renamer extends Phys (R3 RK A RZ) (R2 A RZ : Q2 T N Z → Type) M (Q3 K T Z ⊕ FQ Ref Ld)
    (SumR (R3 RK A RZ) (FR CK)) (Q2 T N Z) (R2 A RZ) where
  key : σ → Ref → Option Key

variable [Fintype T]
section
instance (y : T ⊕ Z) : Fintype (SumR (fun _ => A) RZ y) := by cases y <;> infer_instance
instance (y : T ⊕ Z) : Nonempty (SumR (fun _ => A) RZ y) := by cases y <;> infer_instance

end

end Foreign
end Sylvanite.Quantum
