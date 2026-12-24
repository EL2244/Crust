import Common.Laws
import Moulin.Proof.Majority.Game
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
variable {G : Setup} {F : Face G}

def Table.refit (T : Table G) (j : Party G) (π : Party G → Option (Arc × Arc)) : Table G := fun a b =>
  if a = j then (π b).elim (T a b) (·.1) else if b = j then (π a).elim (T a b) (·.2) else T a b
variable (ρ : Rules G)
def World.redeal (w : World G) (c : ℕ) (π : Party G → Option (Arc × Arc)) : Seen G × World G :=
  (w.runs[c]?.bind fun a => a.dg.rid.bind fun R => a.log.head?.map fun y =>
    let w' : World G := { w with tables := w.tables.map fun e => if e.1 = R then (R, e.2.refit a.seat π) else e }
    let s := sight ρ a.dg.t a.seat y.1 (w'.own ρ a)
    (some s, { w' with runs := w.runs.set c { a with log := (y.1, s) :: a.log.tail } })).getD (none, w)
def World.Fresh (w : World G) (a : Run G) (i : Party G) : Prop :=
  a.seat ∈ a.dg.t.old ∧ i ∈ (a.dg.t.old \ G.C).erase a.seat ∧ (w.mate a.dg i).isNone
def paired (late : Bool) : (x : Move F) → World G → Mid F (x.Reply × World G)
  | .reply c r p, w => do
    let y ← answer ρ (real ρ) (.reply c r p) w
    let some a := y.2.runs[c]? | pure y
    if late ∧ y.1.isSome ∧ a.dg.past.length = 1 then
      (fun T : Table G => y.2.redeal ρ c fun i => if y.2.Fresh a i then some (T a.seat i, T i a.seat) else none) <$> Common.Coin.unif _
    else pure y
  | x, w => answer ρ (real ρ) x w
end Moulin.Engine.Maj
