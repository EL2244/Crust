import Rime.Mldsa87.Proof.Commitments.RowSpec
import Rime.Mldsa87.Proof.Figures.Spec
import Rime.Mldsa87.Proof.ToolProductSpec
import Rime.Proof.Tools.BoxSpec
open Rime.Lemmas.OneRound
namespace Rime.Mldsa87
structure Given : Prop where
  (tools : Tools) (kit : Kit.All) (products : Kit.Products) (fig : Constants.Claims) (rare : Lat.Rare) (fresh : Lat.Fresh)
  (stack : Lat.Stacks) (coins : Lat.Coins) (named : Lat.Named) (joins : Lat.Joins) (facts : Tok.Facts)
  (share : Tok.Share) (token : Tok.Token)
end Rime.Mldsa87
