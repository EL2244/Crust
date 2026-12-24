import Faest.Spec.SUF
import Faest.Proof.EufAux
/-! Definitions shared by the SUF proofs. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- The input of `H₂³` in `verify`, without the checks. -/
def z3Of (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : Prog C.O Bits := do
  let mu ← C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)
  let iv ← C.hash .H4 (C.zH4 σ.ivpre mu) 128
  let δ : C.Chal := σ.ch3.setWidth _
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ σ.coms σ.nodes.toList σ.c σ.cmult
  let ch1 ← C.hash .H21 (C.z1 mu rc.com σ.c σ.cmult σ.ivpre) _
  let ch2 ← C.hash .H22 (C.z2 ch1 σ.ut (C.dTilde ch1 rc (C.delta δ) σ.ut) σ.d) _
  pure (C.z3 ch2 (C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) σ.a :: σ.a.toList) σ.ctr)

/-- Two distinct points with tag `t` whose answers agree on `n` bits. -/
def CollT (t : Tag) (n : Nat) (c : Cache C.P.M) : Prop :=
  ∃ e ∈ c, ∃ e' ∈ c, e.1.tag = t ∧ e'.1.tag = t ∧ e.1 ≠ e'.1 ∧ e.2.setWidth n = e'.2.setWidth n

def ColS (c : Cache C.P.M) : Prop :=
  C.CollT .H20 (2 * C.P.lam) c ∨ C.CollT .H1 (2 * C.P.lam) c ∨
    C.CollT .H21 (8 * C.P.lam + 64) c ∨ C.CollT .H22 (3 * C.P.lam + 64) c

abbrev SufOut := (Bits × Signature C.P × Bool) × St C × C.Mu × BitVec 128 × List (List (C.Key × C.Com))

/-- The output of `sprAdv`. -/
def sprOut (r : C.SufOut) : SprCall C × (Nat × Nat) × C.Key :=
  let σ := r.1.2.1
  let mu := r.2.2.1
  let iv := r.2.2.2.1
  let δ : C.Chal := σ.ch3.setWidth _
  let forged := C.openedKeys iv δ σ.nodes.toList
  let hits := r.2.1.recs.findSome? fun r => r.sig.bind fun σ' =>
    if r.mu = mu ∧ { σ' with nodes := σ.nodes } = σ then
      let nodes := σ'.nodes.toList.take (C.revealed δ).length
      let keys := C.openedKeys iv δ nodes
      (C.tweaked.find? fun n => C.secondPreimage iv δ keys n (forged.getD n.1 0)).map fun n =>
        ((⟨mu, δ, σ.ivpre, nodes⟩ : SprCall C), n, forged.getD n.1 0)
    else none
  hits.getD (⟨mu, δ, 0, []⟩, (0, 0), 0)

/-- The A4 game is won, as a property of the cache before the final `H₄` call. -/
def SprWin (calls : List (SprCall C)) (c : Cache C.P.M) (o : SprCall C × (Nat × Nat) × C.Key) : Prop :=
  ∃ iv, evalIn c (C.hash .H4 (C.zH4 o.1.ivpre o.1.mu) 128) = some iv ∧ o.1 ∈ calls ∧
    o.2.1 ∈ C.tweaked ∧ C.secondPreimage iv o.1.δ (C.openedKeys iv o.1.δ o.1.nodes) o.2.1 o.2.2 = true

end Ctx
end Faest
