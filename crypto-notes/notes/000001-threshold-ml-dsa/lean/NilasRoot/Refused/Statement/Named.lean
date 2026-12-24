import NilasRoot.Refused.Statement.Born
import NilasRoot.Statement.MoulinMajority
import MoulinUnaided.Refused.Statement
import MoulinMajority.Threshold.Refused.Statement
import Gyre.Engine.Refused.Statement
/-! # Both forms of Moulin and Gyre's engine as roots whose key counts from its birth

The joins of `NilasRoot.Statement.Families` and `NilasRoot.Statement.MoulinMajority` on `Root.born`. Each ends at the chance that
the root's folder `Refused` bounds, with the limits that are stated there and at the first joins. Under unaided Moulin the ideal
resource refuses sessions on committees with `T` corrupt parties, a test that no real party can make, and under majority Moulin the committees are a fixed list of fit
ones. Both stand for a duty of the deployment, since holders who do move the key to an unfit committee hand it over. Gyre's engine has
one committee and no resharing. -/
noncomputable section
namespace NilasRoot.Refused
open Classical Finset Function Common Common.Threshold

/-- The four models bear fewer than `T` corrupt parties in each committee, so `Lost` applies to the first joins. -/
def Exposed : Prop := (∀ E (F : Graupel.Primitives E) T N c B, (Graupel.model F T N).tolerates c B → #B < c.T) ∧
  (∀ Q c B, (MoulinUnaided.model Q).tolerates c B → #B < c.T) ∧
  (∀ G c B, (MoulinMajority.Threshold.model G).tolerates c B → #B < c.T) ∧
  ∀ p E c B, (Gyre.Engine.Scheme.model p E).tolerates c B → #B < c.T
def UnderMoulinUnaided : Prop := ∀ Q C B,
  (Root.born moulinHash (MoulinUnaided.model Q) C id 4).forge B ≤ MoulinUnaided.Refused.forgery Q C (inScheme B)
abbrev majorityRoot (G : MoulinMajority.Setup) (level : Fin 5) :=
  Root.born majorityHash (MoulinMajority.Threshold.model G) G.corrupt id level
def UnderMoulinMajority : Prop := ∀ G level B,
  (majorityRoot G level).forge B ≤ MoulinMajority.Threshold.Refused.forgery G level (inScheme B)
/-- `NilasRoot.MoulinMajorityBound`, with the same premises and terms. -/
def MoulinMajorityBound : Prop := ∀ (G : MoulinMajority.Setup) level (M n : ℕ) B, G.Ok → MoulinMajority.Clean.Sizes G (5 * (M + 2)) → n ≤ 2 ^ 258 →
  (∀ i, Within false Sum.isLeft (B i) n ∧ Within false (!·.isLeft) (B i) M) →
  (majorityRoot G level).forge B ≤
    MoulinMajority.loss G (fun κ => World.rom.nma65 true (MoulinMajority.forger G κ ((MoulinMajority.Threshold.toGame G).run (inScheme B))) +
      MoulinMajority.fixedPoint n (5 * (M + 2))) + MoulinMajority.collision n (5 * (M + 2))
open Gyre.Engine.Scheme in
/-- With at most `f` corrupt parties, as Gyre's bounds ask, the root's term is at most the chance that
`Gyre.Engine.Scheme.Refused.AtRandomHash` bounds. -/
def UnderGyre : Prop := ∀ p E B, #p.C ≤ p.f → (Root.born (gyreHash p) (model p E) p.C id 2).forge B ≤
  (model p E).adv (.random (Oracle.law p)) p.C ((model p E).unapproved 2).voided (inScheme B)
/-- The counts of the roots' calls are those of the first joins. -/
def Works : Prop :=
  (∀ E (F : Graupel.Primitives E) T N C, (Root.born graupelHash (Graupel.model F T N) C id 4).toChallenger.Works true Sum.isLeft 1792) ∧
  (∀ Q C own, (Root.born moulinHash (MoulinUnaided.model Q) C id 4).toChallenger.Works true (own || ·.isLeft) 39) ∧
  (∀ G level own, (majorityRoot G level).toChallenger.Works true (own || ·.isLeft) 1024) ∧
  ∀ p E, (Root.born (gyreHash p) (Gyre.Engine.Scheme.model p E) p.C id 2).toChallenger.Works true Sum.isLeft
    (8 * Gyre.Engine.Scheme.most p)
end NilasRoot.Refused
