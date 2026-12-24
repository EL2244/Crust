import Sylvanite.Spec.Math.Uc.QFInst
import Sylvanite.Spec.Math.Uc.QFTrans
import Sylvanite.Spec.Lemmas.Math.Quantum.Online
/-!
Helpers for the laws of the instance: the inputs `dom` that the coherent programs read, and the `picks` of least
strings.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.QF
open Function
open Quantum Nizk Suite Privacy
open Sylvanite.Comp hiding pure

variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type}

/-! ### The inputs that the coherent programs read -/

instance : Finite (Pk C) := Finite.of_injective (fun pk => (pk.seed, pk.mat.B, pk.mat.U, pk.mat.V))
  (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)

variable (C c k QR) in
def site : (Digest × C.hashes.Tag) ⊕ (Digest × C.hashes.Tag × C.hashes.Input) ⊕ Pk C ⊕
    (Digest × Digest) ⊕ Digest → Z C c k QR
  | .inl a => .inl (.inl (.ht a.1 a.2))
  | .inr (.inl a) => .inl (.inl (.h1 a.1 a.2.1 a.2.2))
  | .inr (.inr (.inl pk)) => .inl (.inr (.inl (.inl (.init pk))))
  | .inr (.inr (.inr (.inl a))) => .inl (.inr (.inl (.inl (.root a.1 a.2))))
  | .inr (.inr (.inr (.inr h))) => .inl (.inr (.inl (.inr (.chal 0 h))))

variable (C c k QR) in
noncomputable def dom : Finset (Z C c k QR) := (Set.finite_range (site C c k QR)).toFinset

/-! ### Choosing the least string -/

open Classical in
/-- An element of least rank. -/
noncomputable def least {α : Type} (f : α → ℕ) : Pick α where
  pick s := if h : s.Nonempty then some (argminOn f s h) else none
  mem s x h := by split_ifs at h with e; cases h; exact argminOn_mem ..
  some s x h := by simp [show s.Nonempty from ⟨x, h⟩]

/-- The string of a typed query, as a number. -/
noncomputable def rank (β : Bridge Bytes Block (C.seeding (Nz C c k)).Q (C.seeding (Nz C c k)).R)
    (q : (C.seeding (Nz C c k)).Q) : ℕ :=
  Nat.ofDigits 256 ((β.enc ⟨q, Classical.arbitrary _⟩).map BitVec.toNat ++ [1])

/-- Among preimages, the one whose hashed string is least. -/
noncomputable def picks (β : Bridge Bytes Block (C.seeding (Nz C c k)).Q (C.seeding (Nz C c k)).R) :
    Picks C c k where
  pair := least fun d => rank β (.inr (.kid0 d.1 d.2))
  pk := least fun pk => rank β (.inr (.kid1 pk))
  proof := least fun π => rank β (.inr (.kid2 π))
  leaf := least fun v => rank β (.inl (.inr (.inr (.inl (.leaf 0 v)))))

end Sylvanite.Final.Uc.QF
