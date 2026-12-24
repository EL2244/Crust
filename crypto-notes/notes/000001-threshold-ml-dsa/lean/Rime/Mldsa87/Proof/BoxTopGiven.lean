import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.Commitments.RowTop
import Rime.Mldsa87.Proof.Figures.Top
import Rime.Mldsa87.Proof.Lemmas.Coins
import Rime.Mldsa87.Proof.Lemmas.Fresh
import Rime.Mldsa87.Proof.Lemmas.Join
import Rime.Mldsa87.Proof.ToolProduct
import Rime.Mldsa87.Proof.ToolTop
open Rime.Lemmas.OneRound
namespace Rime.Mldsa87
theorem given : Given := ⟨tools, Kit.all, Kit.products, Constants.claims, Lat.rare, Lat.fresh, Lat.stacked, Lat.coins,
  Lat.named, Lat.joins, Tok.facts, Tok.share, Tok.token⟩
end Rime.Mldsa87
