import Sylvanite.Spec.Math.Quantum.PrfExp
import Sylvanite.Proof.Math.Quantum.PrfVal
/-!
Win conditions and evaluation of the two search experiments that bound the step from R1' to R2: `Win1`, `Win2`, the
calls `eK` on `H`, the symbols `g` and the compressed check hash, and the success probability `winAt`.
-/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type}

variable {M : Reg (Q S QR)} {α : Type} (K : Keys S u)

variable (Z : Outs S u) (η : Eta S u)

variable [DecidableEq QR]

variable (G : Syms S u) (i : Fin u)

def Win1 (g : S.SymQ → S.P.F) (x : Option (WX S u RR M)) (w : M.W) : Prop :=
  ∃ p, x.bind (·.point K w) = some p ∧ Hit K η i g p.1 p.2

/-- The call hides a pending session of key `i` whose true chunks are in `l`. -/
def Win2 (g : S.SymQ → S.P.F) (x : Option (WX S u RR M)) (l : Chunks S) : Prop :=
  ∃ s y, x = some (.srv (.hide s y)) ∧ y.i = i ∧ s.Pending y ∧ trueChunks g y ∈ l

variable [∀ q, Nonempty (RR q)]

/-- The calls on the function `H`, the symbols `g` and the compressed check hash. -/
noncomputable def eK (H : ∀ q, R S RR q) (g : S.SymQ → S.P.F) : ∀ x : EQ K RR M,
    Log (HC S u) (RC S u) → KProg (Bas (RC S u) (reg K M).left) (ER K x × Log (HC S u) (RC S u))
  | .inl (.inl (.inl (.act I))), L => co (.inl (.act (M := (reg K M).left) I)) L
  | .inl (.inl (.inl (.query q))), L => co (.inl (.query (q.left H))) L
  | .inl (.inl (.inr x)), L => co (M := (reg K M).left) (.inr x) L
  | .inl (.inr f), L => coX (M := (reg K M).left) (.inr f) L
  | .inr (.inl q), L => pure (H q, L)
  | .inr (.inr q), L => pure (g q, L)

/-- The success probability on `H` and `g`. -/
noncomputable def EProg.winAt (c : EProg K RR M Bool) (H : ∀ q, R S RR q) (g : S.SymQ → S.P.F) :
    ℝ≥0∞ :=
  wp (c.sim (eK K H g) []) (Quantum.out fun o => if o.1 then 1 else 0) (start (RC S u) (reg K M).left)

end Sylvanite.Suite.QPrf
