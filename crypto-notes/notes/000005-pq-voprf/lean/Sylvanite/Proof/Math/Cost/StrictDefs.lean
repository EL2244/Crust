import Sylvanite.Proof.Math.Cost.Goals
/-! The forger that asks for an evaluation only if it has itself made the verifier's calls. -/
open ENNReal
namespace Sylvanite.Cost
open Suite
variable {S : Suite} (X : S.OwnExt)

/-- `Λ` holds the kept entries of `L`, the oldest in the same order. -/
structure Kept (Λ L : S.cl.L) : Prop where
  get : ∀ q, Λ.get q = if X.keep q then L.get q else none
  first : ∀ {β : Type} (f : (Σ q, S.cl.R q) → Option β), (∀ e, (f e).isSome → X.keep e.1 = true) →
    Λ.reverse.findSome? f = L.reverse.findSome? f

def wKeep (q : S.cl.Q) : ℕ := if X.keep q then 1 else 0

/-- The verifier in two stages: `pre` asks no kept query, and `walk` opens the commitment. -/
structure Staged (ext : S.Ext) (c₀ : ℕ) (ε : ℕ → ℝ≥0∞) where
  M : Type
  pre : ClSt S.H → S.cl.Proof → Comp S.cl.Q S.cl.R M
  walk : ClSt S.H → S.cl.Proof → M → Comp S.cl.Q S.cl.R Bool
  mono : Monotone ε
  det : ∀ st π, (pre st π).Det
  cost : ∀ st π, (pre st π).QBound c₀
  free : ∀ st π, (pre st π).Cost (wKeep X) 0
  cached : ∀ (L : S.cl.L) st K π m, L.evalLog (pre st π) = some m →
    L.evalLog (walk st π m) = some true → ∃ b, L.evalLog (S.cl.verify st K π) = some b
  ext_eq : ∀ Λ L st K π, Kept X Λ L → L.evalLog (S.cl.verify st K π) = some true →
    L.evalLog (X.run Λ st K π) = some (ext L st K π)
  miss : ∀ Λ L st K π m, Kept X Λ L → L.evalLog (pre st π) = some m →
    Λ.evalLog (walk st π m) ≠ some true →
    Pr ((S.cl.verify st K π).run S.cl.ro L) (·.1 = true) ≤ ε Λ.length

variable {X} {ext : S.Ext} {c₀ : ℕ} {ε : ℕ → ℝ≥0∞} (V : Staged X ext c₀ ε)

/-- Has the forger made the calls that open this request? -/
noncomputable def Staged.opened (kid : S.H.Kid) (Λ : S.cl.L) (tag : S.H.Tag) (req : S.Request) :
    S.M Bool := do
  let some h := S.H.toH (← hash (.ht kid tag)) | pure false
  let m ← liftCl (V.pre ⟨kid, tag, h, req.ct⟩ req.π)
  pure (decide (Λ.evalLog (V.walk ⟨kid, tag, h, req.ct⟩ req.π m) = some true))

def askO (q : S.OQ) : Comp S.OQ S.OR (S.OR q) := Comp.ask q

noncomputable def Staged.filter (kid : S.H.Kid) :
    ∀ q : S.OQ, S.cl.L → Comp S.OQ S.OR (S.OR q × S.cl.L)
  | .hash q, Λ => (fun r => (r, X.note q r ++ Λ)) <$> askO (.hash q)
  | .eval tag req, Λ => do
    if ← (V.opened kid Λ tag req).subst fun q => askO (.hash q) then (·, Λ) <$> askO (.eval tag req)
    else pure (none, Λ)
  | .check tag x o, Λ => (·, Λ) <$> askO (.check tag x o)

noncomputable def Staged.star (A : S.OmuAdv) : S.OmuAdv := fun pk π => do
  let kid : S.H.Kid ← askO (.hash (.inl (.kid pk π)))
  Prod.fst <$> (A pk π).sim (V.filter kid) []

end Sylvanite.Cost
