import Gyre.Unfiltered.StrongStatement
import Gyre.Unfiltered.Witness.PlayBase
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongWitness
open Classical Gyre.Unfiltered.Witness

def strongWith (𝒜 : Attacker)
    (last : Mat → (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St × List Forgery → Coin.P Bool) : Coin.P Bool := do
  let A ← Coin.unif Mat; gameListing 𝒜 A (fun s1 t s r mu => pure (finish A t s1 r mu, s)) false (last A)

def copier (m : Bytes) (edit : Forgery → Forgery) : Attacker := fun rho A t _ => do
  steps 9
  let d : List Fq ← Coin.call (Call.step 0)
  steps 6
  let e : List Fq ← Coin.call (Call.message 0 m)
  let psi : List Fq ← Coin.call (Call.step 0)
  let _ ← Coin.call (Call.step 0)
  let lam : List Fq ← Coin.call (Call.step 0)
  let tr : Out ← Coin.call (Call.hash (pkEncode rho t))
  let mu := take 64 (← Coin.call (Call.hash (take 64 tr ++ m)))
  let w1 : Vec 6 (ZMod 16) := fun k => ((e.getD (k / 5) 0).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (d.getD k 0).val
  let o : Out ← Coin.call (Call.hash (mu ++ w1Encode w1))
  let o' : Out ← Coin.call (Call.hash (take 48 o))
  pure (if lam = [] then large else
    edit (signature (fun x => if x.length = 48 then o' else o) A t (d.getD · 0) m mu e psi lam))
def CopyLoses : Prop := ∀ m, Meets (copier m id) 4 1 ∧ Coin.Pr (strong (copier m id)) = 0 ∧
  0 < Coin.Pr (strongWith (copier m id) fun A rho t f s => verify s.1.hash rho A t f)

def otherHints (f : Forgery) : Forgery := { f with h := fun k => !f.h k }
def ChangeCanWin : Prop := ∀ m, Meets (copier m otherHints) 4 1 ∧ Coin.Pr (real (copier m otherHints)) = 0 ∧
  0 < Coin.Pr (strong (copier m otherHints)) ∧
  0 < Coin.Pr (strongWith (copier m otherHints) fun A rho t f s => do
    pure ((← winsStrongly A rho t f s) && decide (f.msg ∈ s.1.msgs ∧ ∃ g ∈ s.2, g.msg = f.msg)))

end Gyre.Unfiltered.StrongWitness
