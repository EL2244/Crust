import Sylvanite.Spec.Code.Pw.Play
import Sylvanite.Spec.Lemmas.Code.Pw.Strings
import Sylvanite.Spec.Code.Pw.Api
/-! Code games on the translated API of the core, with a uniformly random hash function. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Code

/-- Code for each hash function, a suite of the core that refines `S`, Argon2id as any function with short outputs, and the shapes of keys. -/
structure Setting where
  hs : ∀ O, Hashing O
  id : U8
  twice : Bool
  S : Scheme Bytes H ℕ
  refines : ∀ O h, @ApiRefines O h id S
  brief : ∀ O, Brief S O
  seed : S.seed = bytes num(digestBytes)
  hard : Stretch → Bytes → Bytes → Bytes
  short : ∀ k s y, (hard k s y).length < 2 ^ 20
  shape : Bytes → Option host.Shape
  resp : ∀ k, ∀ x ∈ shape k, x.response.val < 2 ^ 20

namespace Setting
variable (X : Setting) (O : Bytes → Block)

noncomputable abbrev code := (@apiCalls O (X.hs O) X.id X.twice).scheme X.S
noncomputable abbrev coins := coinsOf (@apiCalls O (X.hs O) X.id X.twice) X.S X.seed O
/-- The host: the API on a tape, hashing with `O`. -/
noncomputable abbrev host := (X.coins O).host X.hard X.shape
abbrev shapes (k : Bytes) : Option Shape := (X.shape k).map shapeV

variable {M : Model Bytes H} (N : M.Slices)

/-- The code game `cg O`, which hashes with `O`, never crashes and ends as `g` does under `O` against the adversary
`f O A`; so on average over `O` it ends as `g` does in the model `M`. -/
def Alike {G α RG} (cg : (Bytes → Block) → CodeGame (Bytes × List (Option Bool)) G RG α) (g : Game G RG α)
    (f : (Bytes → Block) → ∀ {M : Model Bytes H}, Adv M (Option Bool) G RG α → Adv M (Option Bool) G RG α) : Prop :=
  ∀ A : Adv M (Option Bool) G RG α,
    (∀ O b, mean (R := H) (fun O => (cg O).play (M := N.slice O) A (some b)) =
      g.play (X.S.mapLeak noAttempt) X.hard (f O A) b) ∧
    ∀ O, (cg O).play (M := N.slice O) A =
      (g.play (M := N.slice O) (X.S.mapLeak noAttempt) X.hard (f O (M := N.slice O) A)).map some

/-- **The code's game is the specification's**, against the adversary whose oversized calls are refused. -/
def Same {G α RG} (cg : (Bytes → Block) → CodeGame (Bytes × List (Option Bool)) G RG α) (g : Game G RG α) : Prop :=
  X.Alike N cg g fun O => (cg O).clip

end Setting

open Classical in
/-- The library's code at SHAKE256, and the oracle elsewhere. -/
noncomputable def shipped (O : Bytes → Block) : Hashing O :=
  if h : O = Hash.shakeBlock then h ▸ Hashing.shake else .oracle O
end Sylvanite.Impl.Pw
