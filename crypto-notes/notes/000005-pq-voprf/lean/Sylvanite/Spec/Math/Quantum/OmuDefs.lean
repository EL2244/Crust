import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
import Sylvanite.Spec.Lemmas.Math.Oracle.SplitMore
import Sylvanite.Spec.Math.Protocol.Omu.Queries
/-! Quantum forgers against the typed protocol, and what the unforgeability proof asks of the two
proof systems. -/
open ENNReal
namespace Sylvanite
open Quantum Matrix Params
open Sylvanite.Comp hiding pure
open Privacy (piPMF)

namespace ProofSys
variable {St Ctx Wit : Type}

variable (P : ProofSys St Ctx Wit)

section
variable {Q₂ : Type} (R₂ : Q₂ → Type) (Y : Type) (RY : Y → Type)

/-- Calls of a program that has proofs verified: both oracles, the verifier, and others. -/
abbrev VQ (Q₂ Y : Type) := (P.Q ⊕ Q₂) ⊕ ((St × P.Proof) ⊕ Y)
/-- Their answers when the verifier answers in `β`. -/
abbrev VR (β : Type) : P.VQ Q₂ Y → Type := SumR (SumR P.R R₂) (SumR (fun _ => β) RY)

variable {R₂ Y RY}

variable (R₂ Y RY) in
/-- The shape of an online extractor: it answers the proof system's oracle and the verifier in a
larger register, and `ok` tells whether its run counts. The shape bounds no running time. -/
structure QExt where
  reg : Reg (P.Q ⊕ Q₂) → Reg Q₂
  τ : Type
  init : τ
  ok : τ → Bool
  step : (St → Ctx) → ∀ {M : Reg (P.Q ⊕ Q₂)} (x : Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y), τ →
    Prog R₂ (reg M) (Q₂ ⊕ Y) (SumR R₂ RY) (SumR OpR (P.VR R₂ Y RY (Option Wit)) x × τ)

variable {P} [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

instance (q : P.Q ⊕ Q₂) : Nonempty (SumR P.R R₂ q) := by cases q <;> infer_instance

end
end ProofSys

namespace Suite
variable (S : Suite)

/-- A quantum forger with register `M`. -/
abbrev QOmuAdv (M : Reg S.Q) := PubKey S.H → S.pk.Proof → Prog S.R M S.OQ S.OR S.Forgery

/-- Hash calls and symbol calls. -/
abbrev HS := S.Q ⊕ S.SymQ
abbrev HSR : S.HS → Type := SumR S.R fun _ => S.P.F
abbrev SymM := Comp S.HS S.HSR

/-- A quantum experiment that follows KeyGen and uses the key only through its symbols. -/
abbrev After (M : Reg S.Q) := S.Pub → Prog S.R M S.HS S.HSR Bool

/-- Calls of a forger that hands over its witnesses. -/
inductive WitQ
  | eval (tag : S.H.Tag) (ct : S.P.Ct) (w : S.P.ClWit)
  | check (tag : S.H.Tag) (input : S.H.Input) (out : S.H.Out)

abbrev WitR : S.WitQ → Type
  | .eval .. => Option S.Response
  | .check .. => Bool

/-- Such a forger; `none` is giving up. -/
abbrev WAdv (M : Reg S.Q) := S.Pub → Prog S.R M (S.Q ⊕ S.WitQ) (SumR S.R S.WitR) (Option S.Forgery)

/-- Counters, and the `(μ, γ)` of each ciphertext seen. -/
structure WState where
  cnt : S.H.Tag → ℕ
  seen : S.H.Tag → S.P.Ct → Option ((S.P.Slot → S.P.F) × (S.P.Slot → S.P.F))

variable {S} {M : Reg S.Q}

def askO (q : S.Q) : Comp S.OQ S.OR (S.R q) := ask (Q := S.OQ) (R := S.OR) (.hash q)

noncomputable def QOmuAdv.den (A : S.QOmuAdv M) : S.OmuAdv := fun pk π => Quantum.den askO (A pk π)

/-- The experiment on the tables `L`, as a program with symbol calls only. -/
noncomputable def After.sym (B : S.After M) (k : S.Pub) (L : S.Logs) : S.Sym Bool :=
  Prod.fst <$> (den (fun q => ask (Q := S.HS) (R := S.HSR) (.inl q)) (B k)).sim (keepR S.rom) L

/-- Is `out` the output for `input`? -/
noncomputable def checkMS (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input) (out : S.H.Out) :
    S.SymM Bool := do
  let some h := S.H.toH (← liftL (hash (.ht kid tag))) | pure false
  let x := S.H.toX (← liftL (hash (.h1 kid tag input)))
  let F ← liftR (ask (h, x) : S.Sym S.P.F)
  if x = 0 ∨ F = 0 then pure false else
  (fun o => decide (o = out)) <$> liftL (hash (.h2 kid tag input F))

open Classical in
/-- The server without the secret key: it answers from the forger's witnesses and the symbols of the key. -/
noncomputable def witServer (k : S.Pub) : ∀ q : S.Q ⊕ S.WitQ, S.WState →
    S.SymM (SumR S.R S.WitR q × S.WState)
  | .inl q, s => (·, s) <$> liftL (ask q : S.M _)
  | .inr (.eval tag ct w), s => do
    let some h := S.H.toH (← liftL (hash (.ht k.kid tag))) | pure (none, s)
    if ¬ w.Short k.full h ct then pure (none, s) else
    let μγ := (s.seen tag ct).getD (w.mu, w.gamma k.full ct)
    let c ← liftR (forFin fun j => S.symbol h (μγ.1 j) (μγ.2 j))
    let r ← liftL (S.respondSym k.kid tag ct c)
    pure (some r, ⟨Function.update s.cnt tag (s.cnt tag + 1),
      fun t c => if t = tag ∧ c = ct then some μγ else s.seen t c⟩)
  | .inr (.check tag input out), s => (·, s) <$> checkMS k.kid tag input out

/-- A classical program inside a quantum program. -/
def inProg {Q Y α : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} (c : Comp Y RY α) :
    Prog R M Y RY α := liftR c

/-- A classical challenger inside a quantum program. Operations on the register pass through. -/
def under {Q Y Y' σ : Type} {R : Q → Type} {RY : Y → Type} {RY' : Y' → Type} {M : Reg Q}
    (k : ∀ y, σ → Comp Y' RY' (RY y × σ)) :
    ∀ x : Op R M ⊕ Y, σ → Prog R M Y' RY' (SumR OpR RY x × σ)
  | .inl o, s => (·, s) <$> ask (Q := Op R M ⊕ Y') (R := SumR OpR RY') (.inl o)
  | .inr y, s => inProg (k y s)

open Classical in
/-- The one-more game against that server. -/
noncomputable def WAdv.play (A : S.WAdv M) : S.After M := fun k => do
  let (fg, s) ← (A k).sim (under (witServer k)) ⟨fun _ => 0, fun _ _ => none⟩
  let some fg := fg | pure false
  if S.OneMore s.cnt fg then inProg (allC (fg.2.map fun io => checkMS k.kid fg.1 io.1 io.2))
  else pure false

end Suite
end Sylvanite
