import Sylvanite.Spec.Lemmas.Math.Uc.QFLeftDefs
import Sylvanite.Proof.Math.Quantum.Alg
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Quantum.Online
/-! Games over two oracles that measure the view of the left one, and virtual links on the right. -/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {K Y : Type} {R : K → Type} {R₂ : Y → Type}

abbrev LQ (R : K → Type) (R₂ : Y → Type) (M : Reg (K ⊕ Y)) (β : Type) :=
  ((Op (SumR R R₂) M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y
abbrev LR {M : Reg (K ⊕ Y)} {β : Type} : LQ R R₂ M β → Type :=
  SumR (SumR (SumR OpR APR) fun _ => β) R₂
abbrev LG (R : K → Type) (R₂ : Y → Type) (M : Reg (K ⊕ Y)) (β : Type) := Comp (LQ R R₂ M β) LR

variable {M : Reg (K ⊕ Y)} {α β : Type}

def askL (x : LQ R R₂ M β) : LG R R₂ M β (LR x) := ask (Q := LQ R R₂ M β) (R := LR) x
def askX {Q : Type} {R : Q → Type} {M : Reg Q} (x : CX R M β) : GameX R M β (CR x) :=
  ask (Q := CX R M β) (R := CR) x

/-- The right oracle is the function `H`. -/
def fixL (H : ∀ y, R₂ y) : ∀ x : LQ R R₂ M β, GameX R M.left β (LR x)
  | .inl (.inl (.inl (.act I))) => askX (.inl (.inl (.act (M := M.left) I)))
  | .inl (.inl (.inl (.query q))) => askX (.inl (.inl (.query (q.left H))))
  | .inl (.inl (.inr x)) => askX (.inl (.inr x))
  | .inl (.inr e) => askX (.inr e)
  | .inr y => pure (H y)

/-- The left part of a view. -/
def Part.left (p : Part (SumR R R₂)) : Part R := fun k => p (.inl k)

/-- Both oracles are one. -/
def flatL : ∀ x : LQ R R₂ M β, GameX (SumR R R₂) M β (LR x)
  | .inl (.inl (.inl o)) => askX (.inl (.inl o))
  | .inl (.inl (.inr (.ask q))) => askX (R := SumR R R₂) (.inl (.inr (.ask (Sum.inl q))))
  | .inl (.inl (.inr (.prog q r))) => askX (R := SumR R R₂) (.inl (.inr (.prog (Sum.inl q) r)))
  | .inl (.inr e) => askX (.inr fun p => e p.left)
  | .inr y => askX (R := SumR R R₂) (.inl (.inr (.ask (Sum.inr y))))

variable [DecidableEq K] [DecidableEq Y] [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)]
  [∀ y, Fintype (R₂ y)] [∀ y, Nonempty (R₂ y)]

noncomputable def valAt (c : LG R R₂ M β α) (g : α → ℝ≥0∞) (H : ∀ y, R₂ y) : ℝ≥0∞ :=
  wp ((c.subst (fixL H)).sim coX []) (out fun o => g o.1) (start R M.left)

noncomputable def valFlat (c : LG R R₂ M β α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  wp ((c.subst flatL).sim coX []) (out fun o => g o.1) (start (SumR R R₂) M)

/-! ### Links -/

/-- An input `y` with `needs y = some c` is keyed by a hidden second output of `c`; the inputs in
`fixed` are answered by a given function. -/
structure Links (Y : Type) where
  needs : Y → Option Y
  top : ∀ y c, needs y = some c → needs c = none
  fixed : Y → Bool
  free : ∀ y c, needs y = some c → fixed y = false ∧ fixed c = false

abbrev VY (Y Lk : Type) := Y × Option Lk
abbrev VR (R₂ : Y → Type) (Lk : Type) : VY Y Lk → Type := fun y => R₂ y.1 × Lk

namespace Links
variable (V : Links Y) {Lk : Type}

/-- The function that the linked oracle `H` shows. -/
def shown (η : ∀ y, R₂ y) (H : ∀ y, VR R₂ Lk y) (y : Y) : R₂ y :=
  if V.fixed y then η y else (H (y, (V.needs y).map fun c => (H (c, none)).2)).1

def link (η : ∀ y, R₂ y) (y : Y) : Comp (VY Y Lk) (VR R₂ Lk) (R₂ y) :=
  if V.fixed y then pure (η y) else
  match V.needs y with
  | none => Prod.fst <$> ask (R := VR R₂ Lk) (y, none)
  | some c => ask (R := VR R₂ Lk) (c, none) >>= fun o => Prod.fst <$> ask (R := VR R₂ Lk) (y, some o.2)

variable (R R₂ Lk) in
/-- The games on the linked oracle: each query becomes three. -/
structure Virt [Fintype Lk] [DecidableEq Lk] [Nonempty Lk] (M : Reg (K ⊕ Y)) where
  reg : Reg (K ⊕ VY Y Lk)
  act : (I : Instr M.W) → {J : Instr reg.W // J.n = I.n}
  steps : (∀ y, R₂ y) → Query (SumR R R₂) M → Fin 3 → Query (SumR R (VR R₂ Lk)) reg

variable {V} [Fintype Lk] [DecidableEq Lk] [Nonempty Lk]

def Virt.call (V : Links Y) (U : Virt R R₂ Lk M) (η : ∀ y, R₂ y) :
    ∀ x : LQ R R₂ M β, LG R (VR R₂ Lk) U.reg β (LR x)
  | .inl (.inl (.inl (.act I))) => Fin.cast (U.act I).2 <$> askL (.inl (.inl (.inl (.act (U.act I).1))))
  | .inl (.inl (.inl (.query q))) => do
    askL (.inl (.inl (.inl (.query (U.steps η q 0)))))
    askL (.inl (.inl (.inl (.query (U.steps η q 1)))))
    askL (.inl (.inl (.inl (.query (U.steps η q 2)))))
  | .inl (.inl (.inr x)) => askL (.inl (.inl (.inr x)))
  | .inl (.inr e) => askL (.inl (.inr e))
  | .inr y => (V.link η y).subst fun y => askL (.inr y)

/-- The linked games have the values of the given ones. -/
def Virt.Faithful (V : Links Y) (U : Virt R R₂ Lk M) : Prop :=
  ∀ (α β : Type) (c : LG R R₂ M β α) (g : α → ℝ≥0∞), (∀ a, g a ≤ 1) →
    Mean (fun η => valFlat (c.subst (U.call V η)) g) (valFlat c g)

end Links
end Sylvanite.Quantum
