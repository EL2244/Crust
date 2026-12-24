import Sylvanite.Spec.Math.Quantum.PrfDefs
import Sylvanite.Spec.Final.QuantumSim
/-!
Gates for playing R2 and R4 (PrfDefs.lean) as one game: permutations of a query on the adversary's register and an
ancilla that holds the tag hash, with the input hash at the keys' ids read as the oracle and all other hashes the fixed
function `H`. Also the points of inputs, and the programmed check hashes and veiled values.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} {M : Reg Q}

open Classical in
/-- The permutation `q.σ H` on the basis states that read an input in `p`, the identity elsewhere. -/
noncomputable def Query.onPart (q : Query R M) (p : Option Q → Prop) (H : ∀ c, R c) : Equiv.Perm M.W where
  toFun w := if p (q.at' w) then q.σ H w else w
  invFun w := if p (q.at' w) then (q.σ H).symm w else w
  left_inv w := by by_cases h : p (q.at' w) <;> simp [h, q.keeps]
  right_inv w := by
    have : q.at' ((q.σ H).symm w) = q.at' w := by rw [← q.keeps H, Equiv.apply_symm_apply]
    by_cases h : p (q.at' w) <;> simp [h, this]

/-- The register with an ancilla that starts in `a₀`. -/
@[reducible] noncomputable def Reg.anc {Q' : Type} (M : Reg Q) {A : Type} [Fintype A] [DecidableEq A]
    (a₀ : A)
    (D : Finset Q') : Reg Q' where
  W := M.W × A
  D := D
  init := ⟨fun w => if w.2 = a₀ then M.init.1 w.1 else 0, by
    simp [Fintype.sum_prod_type, apply_ite, M.init.2]⟩

end Sylvanite.Quantum

namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u)

abbrev R1 (S : Suite) (u : ℕ) : Tri S u → Type := fun _ => S.H.R1

/-- The input, under one of the keys, of a call of H1 (no symbol) or H2. -/
def Keys.tri : Q S QR → Option (Tri S u × Option S.P.F)
  | .inl (.h1 kid t x) => (K.idx kid).map fun i => ((i, t, x), none)
  | .inl (.h2 kid t x v) => (K.idx kid).map fun i => ((i, t, x), some v)
  | _ => none

def Keys.htIn (g : Grp S u) : Q S QR := .inl (.ht (K.kid g.1) g.2)

/-- `H` with `η` as the input hash of the keys. -/
def Keys.join (η : Tri S u → S.H.R1) (H : ∀ q, R S RR q) : ∀ q, R S RR q
  | .inl (.h1 kid t x) => (K.idx kid).elim (H (.inl (.h1 kid t x))) fun i => η (i, t, x)
  | q => H q

/-- `H` with `z` at the inputs of H2 where it is defined. -/
def Keys.over (z : Tri S u → S.P.F → Option S.H.Out) (H : ∀ q, R S RR q) : ∀ q, R S RR q
  | .inl (.h2 kid t x v) => ((K.idx kid).bind fun i => z (i, t, x) v).getD (H (.inl (.h2 kid t x v)))
  | q => H q

noncomputable instance : DecidableEq S.H.RT := Classical.decEq _

noncomputable abbrev rt₀ (S : Suite) : S.H.RT := Classical.arbitrary _

variable (u) in
noncomputable abbrev reg1 (M : Reg (Q S QR)) : Reg (Tri S u) := M.anc (rt₀ S) Finset.univ

variable {M : Reg (Q S QR)}

def Unc (cor : List (Fin u)) (c : Option (Q S QR)) : Prop :=
  ∃ p v, c.bind K.tri = some (p, some v) ∧ p.1 ∉ cor

/-- The input of a corrupt key with the right symbol, given the tag hash `a`. -/
def GateHit (cor : List (Fin u)) (η : Tri S u → S.H.R1) (a : S.H.RT) (c : Option (Q S QR)) : Prop :=
  ∃ p v, c.bind K.tri = some (p, some v) ∧ p.1 ∈ cor ∧ Correct G p.1 a (η p) v

/-- Exchanges the start value of the ancilla with the tag hash that the basis state needs. -/
noncomputable def load (q : Query (R S RR) M) (H : ∀ q, R S RR q) : Equiv.Perm (M.W × S.H.RT) :=
  Equiv.prodCongrRight fun w => Equiv.swap (rt₀ S)
    (((q.at' w).bind K.tri).elim (rt₀ S) fun p => H (K.htIn (p.1.1, p.1.2.1)))

/-- A permutation of the adversary's register for each value of the ancilla. -/
noncomputable def perA {W A : Type} (f : A → Equiv.Perm W) : Equiv.Perm (W × A) := Equiv.prodCongrLeft f

/-- The hits, answered from the outputs `z`. -/
noncomputable def σHit (q : Query (R S RR) M) (cor : List (Fin u)) (z : Tri S u → Option S.H.Out)
    (H₀ : ∀ q, R S RR q) (η : Tri S u → S.H.R1) : Equiv.Perm (M.W × S.H.RT) :=
  perA fun a => q.onPart (GateHit K G cor η a) (K.over (fun p _ => z p) H₀)

/-- All that is neither a hit nor an input of H2 under a key that is not corrupt. -/
noncomputable def σRest (q : Query (R S RR) M) (cor : List (Fin u)) (H : ∀ q, R S RR q)
    (η : Tri S u → S.H.R1) : Equiv.Perm (M.W × S.H.RT) :=
  perA fun a => q.onPart (fun c => ¬ GateHit K G cor η a c ∧ ¬ Unc K cor c) (K.join η H)

open Classical in
/-- The output shown at input `p` and symbol `v` when `b` gives the points. -/
noncomputable def gated (s : St S u) (z : Tri S u → Option S.H.Out) (b : Tri S u → Option S.P.F)
    (p : Tri S u) (v : S.P.F) : Option S.H.Out :=
  if ∃ a, b p = some a ∧ a ≠ 0 ∧ v ≠ 0 ∧ s.rev.lookup ((p.1, p.2.1), a) = some v then z p else none

noncomputable def σGate (q : Query (R S RR) M) (s : St S u) (z : Tri S u → Option S.H.Out)
    (H : ∀ q, R S RR q) (b : Tri S u → Option S.P.F) : Equiv.Perm (M.W × S.H.RT) :=
  perA fun _ => q.onPart (Unc K s.cor) (K.over (gated s z b) H)

/-- A family of permutations that reads one value at the input of the basis state. -/
structure Reads {A : Type} (q : Query (R S RR) M) (σ : (Tri S u → A) → Equiv.Perm (M.W × S.H.RT)) :
    Prop where
  reads : ∀ η η' w, (∀ p, ((q.at' w.1).bind K.tri).map (·.1) = some p → η p = η' p) → σ η w = σ η' w
  keeps : ∀ η w, q.at' (σ η w).1 = q.at' w.1

noncomputable def Reads.query {A : Type} {q : Query (R S RR) M}
    {σ : (Tri S u → A) → Equiv.Perm (M.W × S.H.RT)} (h : Reads K q σ) :
    Query (fun _ : Tri S u => A) (reg1 u M) where
  at' w := ((q.at' w.1).bind K.tri).map (·.1)
  σ := σ
  dom _ _ _ := Finset.mem_univ _
  reads := h.reads
  keeps η w := by rw [h.keeps]

variable (S u) in
/-- Groups and points of inputs; `pick` chooses among the preimages of a point. -/
def points (pick : Set (Tri S u) → Option (Tri S u)) (h₁ : ∀ s c, pick s = some c → c ∈ s)
    (h₂ : ∀ s : Set (Tri S u), s.Finite → pick s = none → s = ∅) :
    Points (R1 S u) (Grp S u) S.P.F := ⟨fun p => (p.1, p.2.1), fun _ => S.H.toX, pick, h₁, h₂⟩

/-- The programmed check hashes, and the veiled values. -/
abbrev Side (S : Suite) (u : ℕ) (RR : QR → Type) := Log (Q S QR) (R S RR) × List (Sess S u × S.H.Dig)

variable [DecidableEq QR]
/-- Moves a veiled value to the table. -/
noncomputable def Side.unveil (T : Side S u RR) (x : Sess S u) (c : Fin S.P.nGrp → S.P.F) :
    Side S u RR :=
  match T.2.lookup x with
  | some d => (⟨hcIn K x c, d⟩ :: T.1, T.2.filter (·.1 ≠ x))
  | none => T

end Sylvanite.Suite.QPrf
