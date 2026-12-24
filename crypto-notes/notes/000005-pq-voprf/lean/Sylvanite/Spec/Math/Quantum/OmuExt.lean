import Sylvanite.Spec.Math.Quantum.OmuDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.LocalInst
/-! A forger becomes a forger that hands over its witnesses. -/
open ENNReal
namespace Sylvanite.Suite
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {M : Reg S.Q}

/-- The client proof's oracle on the left, all others on the right. -/
def toV : S.Q → S.cl.Q ⊕ S.Q
  | .inr (.inl q) => .inl q
  | q => .inr q

abbrev RV (S : Suite) : S.cl.Q ⊕ S.Q → Type := SumR S.cl.R S.R

def pull (H : ∀ q, S.RV q) : ∀ q, S.R q
  | .inl q => H (.inr (.inl q))
  | .inr (.inl q) => H (.inl q)
  | .inr (.inr q) => H (.inr (.inr (.inr q)))

def askV : ∀ q : S.Q, Comp (S.cl.Q ⊕ S.Q) S.RV (S.R q)
  | .inl q => ask (R := S.RV) (.inr (.inl q))
  | .inr (.inl q) => ask (R := S.RV) (.inl q)
  | .inr (.inr q) => ask (R := S.RV) (.inr (.inr (.inr q)))

noncomputable def regV (M : Reg S.Q) : Reg (S.cl.Q ⊕ S.Q) where
  W := M.W
  D := M.D.image toV
  init := M.init

noncomputable def queryV (q : Query S.R M) : Query S.RV (regV M) where
  at' w := (q.at' w).map toV
  σ H := q.σ (pull H)
  dom w x h := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Finset.mem_image_of_mem _ (q.dom w y hy)
  reads H H' w h := q.reads _ _ w fun x hx => by
    have := h (toV x) (by rw [hx]; rfl)
    rcases x with x | x | x <;> exact this
  keeps H w := congrArg (Option.map toV) (q.keeps _ w)

variable (S) in
abbrev VerQ := S.cl.VQ S.Q S.WitQ
variable (S) in
abbrev VerR (β : Type) : S.VerQ → Type := S.cl.VR S.R S.WitQ S.WitR β
abbrev VProg (M : Reg S.Q) (β : Type) := Prog S.RV (regV M) S.VerQ (S.VerR β)

def callW {β} (q : S.WitQ) : Comp S.VerQ (S.VerR β) (S.WitR q) := ask (R := S.VerR β) (.inr (.inr q))
def callVer {β} (st : ClSt S.H) (π : S.cl.Proof) : Comp S.VerQ (S.VerR β) β :=
  ask (R := S.VerR β) (.inr (.inl (st, π)))

/-- The forger's classical calls. It has its proofs verified, reads a witness from the answer by
`acc`, and counts the answered requests. -/
noncomputable def transC {β} (acc : β → Option S.P.ClWit) (kid : S.H.Kid) :
    ∀ q : S.OQ, (S.H.Tag → ℕ) → Comp S.VerQ (S.VerR β) (S.OR q × (S.H.Tag → ℕ))
  | .hash q, n => (·, n) <$> liftL (askV q)
  | .eval tag req, n => do
    let some h := S.H.toH (← liftL (askV (.inl (.ht kid tag)))) | pure (none, n)
    let some w := acc (← callVer ⟨kid, tag, h, req.ct⟩ req.π) | pure (none, n)
    let r ← callW (.eval tag req.ct w)
    pure (r, if r.isSome then Function.update n tag (n tag + 1) else n)
  | .check tag input out, n => (·, n) <$> callW (.check tag input out)

noncomputable def trans {β} (acc : β → Option S.P.ClWit) (kid : S.H.Kid) :
    ∀ x : Op S.R M ⊕ S.OQ, (S.H.Tag → ℕ) → VProg M β (SumR OpR S.OR x × (S.H.Tag → ℕ))
  | .inl (.act I), n => (·, n) <$>
      ask (Q := Op S.RV (regV M) ⊕ S.VerQ) (R := SumR OpR (S.VerR β)) (.inl (.act I))
  | .inl (.query q), n => (·, n) <$>
      ask (Q := Op S.RV (regV M) ⊕ S.VerQ) (R := SumR OpR (S.VerR β)) (.inl (.query (queryV q)))
  | .inr q, n => liftR (transC acc kid q n)

abbrev QExtractor (S : Suite) := S.cl.QExt S.R S.WitQ S.WitR

/-- The forger run inside the extractor. It gives up if extraction has failed. -/
noncomputable def QOmuAdv.extract (A : S.QOmuAdv M) (X : S.QExtractor) : S.WAdv (X.reg (regV M)) :=
  fun k => (fun o => if X.ok o.2 then some o.1.1 else none) <$>
    ((A k.pk k.π).sim (trans id k.kid) fun _ => 0).sim (X.step fun _ => k.full) X.init

end Sylvanite.Suite
