import Refine.MoulinSealed.Statement.Party
/-! # The labels of suite.rs keep the layer's inputs apart from those under its other labels -/
noncomputable section
namespace Refine.MoulinSealed
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Aeneas Aeneas.Std moulin_majority
variable {G : Setup} (R : Reading G)

/-- The labels at which the points of the layer are read. -/
def layerLabels : List (Str × String) :=
  [(suite.SEALED_DRAW, "sealed draw"), (suite.SEALED_NONCE, "sealed nonce"), (suite.SEALED_SECRET, "sealed secret"), (suite.SEALED_SEED, "sealed seed"),
   (suite.VIEW_TAG, "view tag"), (suite.FAILED_TAG, "failed tag"), (suite.TAG_HASH, "sealed tag hash"), (suite.VIEW_STREAM, "view stream"),
   (suite.FAILED_STREAM, "failed stream"), (suite.PRIVATE, "private"), (suite.VIEW, "view")]
/-- The other labels of suite.rs. -/
def otherLabels : List (Str × String) :=
  [(suite.SOURCE, "source"), (suite.DRAW, "draw"), (suite.COMMITTEE, "cohort"), (suite.RECORD, "record"),
   (suite.TASK, "task"), (suite.SESSION, "rid"), (suite.SIGN, "sign"), (suite.KEY_HASH, "key"),
   (suite.IMAGE, "image"), (suite.PAIR, "pair"), (suite.SESSION_KEY, "run"), (suite.MESSAGE, "message"),
   (suite.ECHO, "echo"), (suite.PAD, "pad"), (suite.SEED, "seed"),
   (suite.POINT, "point"), (suite.DEAL, "deal"), (suite.OPEN_PAD, "show pad"), (suite.ROUND_PAD, "round pad"),
   (suite.FIELD_PAD, "field pad"), (suite.DITHER, "dither"), (suite.AUDIT, "audit"), (suite.TIE, "tie"),
   (suite.SEALED_COINS, "sealed coins")]

structure LabelsClaim : Prop where
  /-- Each label of the code has the bytes of its name in the model. -/
  spelled : ∀ x ∈ layerLabels ++ otherLabels, moulin_core.hash.labelled x.1 = label x.2
  /-- No two labels have the same bytes. -/
  distinct : ((layerLabels ++ otherLabels).map fun x => label x.2).Nodup
  /-- A small point of the layer reads no input under one of the other labels. -/
  others : ∀ x f, Small R x → R.listed.length ≤ 256 → R.input x = some f → ∀ w ∈ otherLabels, (∀ k y, f ≠ .prf k (label w.2) y) ∧ (∀ y, f ≠ .g (label w.2) y) ∧
    ∀ parts : List Bytes, (∀ p ∈ parts, p.length < 2 ^ 60) → f ≠ .hash (encode (label w.2 :: parts))
  /-- The hash over a list differs from the hash with no list, which online phases and unsealed sessions take under the same label. -/
  twoParts : ∀ x (v c : Bytes), Small R x → R.listed.length ≤ 256 → v.length < 2 ^ 60 → c.length < 2 ^ 60 →
    R.input x ≠ some (.hash (encode [label "view", v, c]))
end Refine.MoulinSealed
