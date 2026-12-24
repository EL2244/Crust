import Sylvanite.Spec.Math.Quantum.VeilDefs
import Sylvanite.Spec.Math.Quantum.OpenDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
import Sylvanite.Spec.Reductions
/-!
The proof of pseudorandomness in the QROM fixes several keys and an adversary that hands over its witnesses, and passes
through four games.
- R1: the real servers (PrfReal.lean).
- R1': H2 gives independent outputs wherever its symbol is `Correct`.
- R2: it does so only where the symbol is `Shown`, and the check hash of a `Pending` session is a fresh value that is
  programmed once the session is no longer pending.
- R4: the simulator `sim4` (PrfSimDefs.lean), which finds inputs in a compressed oracle and takes the outputs from the
  random function.

This file has the server of R1' and R2 (its queries, its state and its calls to its world), `Pending`, `Correct` and
`Shown`.
-/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable (S : Suite) (u : ℕ) {QR : Type} (RR : QR → Type)

abbrev Q (QR : Type) := S.HQ ⊕ QR
abbrev R : Q S QR → Type := SumR S.HR RR
instance [∀ q, Fintype (RR q)] (q : Q S QR) : Fintype (R S RR q) := by cases q <;> infer_instance
instance [∀ q, Nonempty (RR q)] (q : Q S QR) : Nonempty (R S RR q) := by cases q <;> infer_instance

/-- The public side of the keys. -/
structure Keys where
  kid : Fin u → S.H.Kid
  full : Fin u → S.P.FullKey

inductive PQ
  | eval (i : Fin u) (tag : S.H.Tag) (ct : S.P.Ct) (w : S.P.ClWit)
  | value (i : Fin u) (tag : S.H.Tag) (x : S.H.Input)
  | corrupt (i : Fin u)

abbrev PR : PQ S u → Type
  | .eval .. => Option S.Response
  | .value .. => Option S.H.Out
  | .corrupt _ => Unit

abbrev Adv (M : Reg (Q S QR)) := Prog (R S RR) M (Q S QR ⊕ PQ S u) (SumR (R S RR) (PR S u))

abbrev Grp := Fin u × S.H.Tag
abbrev Tri := Fin u × S.H.Tag × S.H.Input
/-- The symbols of each key, and the outputs. -/
abbrev Syms := Fin u → S.SymQ → S.P.F
abbrev Outs := Tri S u → S.H.Out

/-- An answered request. -/
structure Sess where
  i : Fin u
  tag : S.H.Tag
  ct : S.P.Ct
  h : Fin S.P.e → S.P.F
  (μ γ : S.P.Slot → S.P.F)
  y : Fin S.P.nMain → S.P.F

noncomputable instance : DecidableEq (Sess S u) := Classical.decEq _

structure St where
  cor : List (Fin u) := []
  /-- Revealed points with their symbols. -/
  rev : List ((Grp S u × S.P.F) × S.P.F) := []
  seen : List ((Grp S u × S.P.Ct) × S.Response) := []
  /-- Sessions whose check input is pending. -/
  hid : List (Sess S u) := []

/-- What the server asks of its world. Two calls carry its state, for the proofs. -/
inductive IQ
  | ht (g : Grp S u)
  | sym (i : Fin u) (q : S.SymQ)
  | reveal (g : Grp S u) (a : S.P.F)
  | out (p : Tri S u)
  | hc (st : St S u) (s : Sess S u) (c : Fin S.P.nGrp → S.P.F)
  | hide (st : St S u) (s : Sess S u)
  | unveil (s : Sess S u) (c : Fin S.P.nGrp → S.P.F)

abbrev IR : IQ S u → Type
  | .ht _ => S.H.RT
  | .sym .. => S.P.F
  | .reveal .. => Unit
  | .out _ => S.H.Out
  | .hc .. => S.H.Dig
  | .hide .. => S.H.Dig
  | .unveil .. => Unit

abbrev IM := Comp (IQ S u) (IR S u)

variable {S u}
def call (q : IQ S u) : IM S u (IR S u q) := ask (Q := IQ S u) (R := IR S u) q

/-- `χ(μ k_h + γ)` from the symbol function `g` of the tag. -/
def symOf (g : S.P.F → S.P.F) (μ γ : S.P.F) : S.P.F :=
  if μ = 0 then S.P.chi γ else S.P.chi μ * g (γ / μ)

noncomputable def symM (i : Fin u) (h : Fin S.P.e → S.P.F) (μ γ : S.P.F) : IM S u S.P.F :=
  if μ = 0 then pure (S.P.chi γ) else (S.P.chi μ * ·) <$> call (.sym i (h, γ / μ))

/-- The symbol of check slot `j`, if the revealed points give it. -/
noncomputable def St.known (s : St S u) (x : Sess S u) (j : Fin S.P.nChk) : Option S.P.F :=
  let μ := x.μ (S.P.chk j); let γ := x.γ (S.P.chk j)
  if μ = 0 then some (S.P.chi γ) else (s.rev.lookup ((x.i, x.tag), γ / μ)).map (S.P.chi μ * ·)

open Classical in
/-- The key is not corrupt, and some chunk has an unknown symbol and no symbol known to be zero. -/
def St.Pending (s : St S u) (x : Sess S u) : Prop :=
  x.i ∉ s.cor ∧ ∃ j : Fin S.P.nChk, s.known x j = none ∧
    ∀ j' : Fin S.P.nChk, j'.val / S.P.f = j.val / S.P.f → s.known x j' ≠ some 0

/-- The chunks of a session that is not pending. -/
noncomputable def chunks (s : St S u) (x : Sess S u) : IM S u (Fin S.P.nGrp → S.P.F) :=
  if x.i ∈ s.cor then S.P.fold <$> forFin fun j => symM x.i x.h (x.μ (S.P.chk j)) (x.γ (S.P.chk j))
  else pure (S.P.fold fun j => (s.known x j).getD 0)

open Classical in
/-- Unveils the sessions that are no longer pending. -/
noncomputable def settle (s : St S u) : IM S u (St S u) := do
  (s.hid.filter fun x => ¬ s.Pending x).forM fun x => do call (.unveil x (← chunks s x))
  pure { s with hid := s.hid.filter fun x => s.Pending x }

/-- Records the points of the listed main slots with `μ ≠ 0` and their symbols. It calls `reveal` for them unless the key
is corrupt. -/
noncomputable def reveals (g : Grp S u) (h : Fin S.P.e → S.P.F) (μ γ : S.P.Slot → S.P.F) :
    List (Fin S.P.nMain) → St S u → IM S u (St S u)
  | [], s => pure s
  | j :: js, s => if μ (S.P.main j) = 0 then reveals g h μ γ js s else do
    let a := γ (S.P.main j) / μ (S.P.main j)
    let v ← call (.sym g.1 (h, a))
    if g.1 ∉ s.cor then call (.reveal g a)
    reveals g h μ γ js { s with rev := ((g, a), v) :: s.rev }

open Classical in
noncomputable def server (K : Keys S u) : ∀ q : PQ S u, St S u → IM S u (PR S u q × St S u)
  | .eval i t ct w, s => do
    let some h := S.H.toH (← call (.ht (i, t))) | pure (none, s)
    if ¬ w.Short (K.full i) h ct then pure (none, s) else
    match s.seen.lookup ((i, t), ct) with
    | some r => pure (some r, s)
    | none => do
      let μ := w.mu; let γ := w.gamma (K.full i) ct
      let s ← reveals (i, t) h μ γ (List.finRange _) s
      let y := fun j => symOf (fun a => (s.rev.lookup ((i, t), a)).getD 0) (μ (S.P.main j))
        (γ (S.P.main j))
      let s ← settle s
      let x : Sess S u := ⟨i, t, ct, h, μ, γ, y⟩
      let (hc, s) ← if S.P.nChk = 0 then pure (none, s) else
        if s.Pending x then (fun d => (some d, { s with hid := x :: s.hid })) <$> call (.hide s x)
        else do (fun d => (some d, s)) <$> call (.hc s x (← chunks s x))
      pure (some ⟨y, hc⟩, { s with seen := (((i, t), ct), ⟨y, hc⟩) :: s.seen })
  | .value i t x, s => do
    let some _ := S.H.toH (← call (.ht (i, t))) | pure (none, s)
    (fun o => (some o, s)) <$> call (.out (i, t, x))
  | .corrupt i, s => ((), ·) <$> settle { s with cor := i :: s.cor }

variable (K : Keys S u) (G : Syms S u)
/-- The first key with this id. -/
def Keys.idx (kid : S.H.Kid) : Option (Fin u) := (List.finRange u).find? (K.kid · = kid)

def hcIn (x : Sess S u) (c : Fin S.P.nGrp → S.P.F) : Q S QR := .inl (.hc (K.kid x.i) x.tag x.ct x.y c)

/-- `v` is the symbol that direct evaluation hashes, given the raw tag and input hashes. -/
def Correct (i : Fin u) (rt : S.H.RT) (r : S.H.R1) (v : S.P.F) : Prop :=
  S.H.toX r ≠ 0 ∧ v ≠ 0 ∧ ∃ h, S.H.toH rt = some h ∧ v = G i (h, S.H.toX r)

/-- The same in R2, where only revealed points count until the key is corrupt. -/
def Shown (s : St S u) (g : Grp S u) (rt : S.H.RT) (r : S.H.R1) (v : S.P.F) : Prop :=
  if g.1 ∈ s.cor then Correct G g.1 rt r v
  else S.H.toX r ≠ 0 ∧ v ≠ 0 ∧ s.rev.lookup (g, S.H.toX r) = some v

end Sylvanite.Suite.QPrf
