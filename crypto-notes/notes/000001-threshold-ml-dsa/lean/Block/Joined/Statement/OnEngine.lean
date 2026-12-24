import Block.Joined.Layout.Outputs
import Block.Engine.Statement.Network
import MoulinUnaided.Layout.Join
/-! # The block gives on the engine what it gives on the black box

For a well-formed account of a block on a sound placing, some script passes the tests of the black box under the public signs that
the account lists, and its new draw has the distribution of the functionality's draw modulo `P`, on the parties' shares and on the
true values. The claim does not name the script. It is no reduction. The proof of `Gives` in `Outputs`, which names the shares, uses a
stronger form of this claim and a form of `BlockGives` on the true values. -/
noncomputable section
namespace Block.Joined.Join
open Classical MoulinBlock.Engine
open MoulinUnaided.Box (pick value)
open MoulinUnaided.Join (eng)
open Block.Joined.Layout (Placing opened unlisted blockFrom signsOf)
variable {G : MoulinUnaided.Box.Setup} (a : Account (eng G)) (u : Secrets) (out : Results)

/-- The values modulo `P` that are drawn again: the random cells and the coefficients of `i₀`. -/
abbrev ModP := (Spot → Fp) × (Fin 127 → Place → Fp)
/-- The secrets `u` with these values put in. -/
def put (u : Secrets) (ω : ModP) : Secrets := (ω.1, ω.2, u.2.2)
/-- The functionality's new draw modulo `P`. -/
def again : PMF Secrets := (pick (fun ω => a.Agrees u (put u ω)) (u.1, u.2.1)).map (put u)
/-- Party `j`'s block, from the opened values and its shares at the final check. -/
def blockOf (e : Outputs (eng G)) (j : MoulinUnaided.Box.Party G) : Box.Block Fp := blockFrom (opened e.told) (unlisted (e.shares j))
/-- The block of the true values on the secrets `u`. -/
def trueOf : Box.Block Fp := blockFrom (opened out.told) (unlisted (out.held.map fun f => f.on (a.L.exact u.1) + f.2))
/-- **The block on the engine.** The account is well formed, on the layout of a block, and the secrets `u` fit what it shows. -/
def BlockOnEngine : Prop := ∀ (G : MoulinUnaided.Box.Setup) (P : Placing) r (a : Account (eng G)) u out, P.Ok .block →
  a.L = P.layout .block r none → a.t.to = none → a.Ok out → a.Agrees u u → let c := Box.block r (signsOf a.signs); let S := a.t.old
  Layout.coinOf out.told = signsOf a.signs ∧ ∃ (x : Box.Long G) (o : _), x.out c = some o ∧ x.True S c ∧
    (x.again S a.h c o).map (fun o' => (fun j => o'.map (MoulinUnaided.Box.share S j), o'.map (value S))) =
      (again a u).map fun u' => (blockOf (a.entry u' out), trueOf a u' out)
end Block.Joined.Join
