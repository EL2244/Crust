import Moulin.Statement.Size
import Moulin.Statement.Pick
import Moulin.Statement.Convert
import Moulin.Model.Reduction
/-! # One circuit under two sets of names

`Moulin/Statement` defines the circuit for the rejection theorem, the verdict and the ideal signer of unaided Moulin. `Moulin/Model`
defines it again for the games of majority and helped Moulin, and the ties compare the code with these definitions. The claim below
says that the two sets define the same functions and numbers, at both sizes. -/
noncomputable section
namespace Moulin.OneCircuit
open Common

/-- The parameter set of the model that stands for a size. -/
def row : Size → Proof.Row | .small => Proof.Class.c32.row | .large => Proof.Class.c128.row
structure Claim : Prop where
  key : Stock.key = Proof.keyLaw
  keyTest : ∀ k s, KeyTest s ↔ Proof.Passes (row k) s
  bits : ∀ k s, testBits s = Proof.bits (row k) s
  opened : maskedImage = Proof.opened ∧ Kept = Proof.Lives ∧ reduceQ = Proof.reduced
  conversion : LateSeed.rho = Proof.rhoOf ∧ weigh = Proof.weigh ∧ wideWidth = Proof.sW
  nonce : ∀ (β : Block) j, β.nonce j = Proof.slice (Proof.Block.nonce β) j
  noise : Coin.E = Proof.Coin.gn
  dither : ∀ k : Size, k.dither = Proof.dither (row k)
  lift : ∀ (k : Size) (x : Vec 5 Fp × Vec 6 Fp) (d : Pair), (liftVec k.lift₁ x.1 d.1, liftVec k.lift₂ x.2 d.2) =
    (modq (d + Proof.residue (row k) x d).1, modq (d + Proof.residue (row k) x d).2)
  digits : rounded = Proof.digits
  filter : Filter = Proof.Filter
  pick : ∀ (Q : Type) (R : Q → Type) (h : Bytes → Prog Q R Out) k A mu w, pick h A mu w =
    Option.map (fun p => ⟨p.k, p.ct, p.c⟩) <$> Proof.pickOffset (row k) h A mu w
  form : ∀ (k : Size) c x s, linearForm c (cross k.row x s) (gram k.row s) = Proof.logRatio (row k) x s c
  accepts : ∀ k : Size, Accepts k.row = Proof.Accepts (row k)
  chance : ∀ k : Size, publicChance k.row = Proof.Chain.rate (row k)
end Moulin.OneCircuit
