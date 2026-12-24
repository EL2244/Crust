import Rime.Mldsa87.Proof.Commitments.Chain
import Rime.Mldsa87.Proof.Commitments.RowD
import Rime.Mldsa87.Proof.Commitments.Try
import Rime.Mldsa87.Proof.Lemmas.Chal
import Rime.Mldsa87.Proof.Lemmas.Cols
import Rime.Mldsa87.Proof.Lemmas.NwTop
import Rime.Mldsa87.Proof.Lemmas.Rare
import Rime.Mldsa87.Proof.Lemmas.Top
namespace Rime.Lemmas.OneRound.Tok
theorem facts : Facts := facts_of Lat.challenges Lat.narrows Lat.rare
theorem token : Token := token_of jo Lat.columns Lat.challenges Lat.narrows Lat.rare
theorem servedText : ServedText := servedText_of Lat.served
theorem servedRow : ServedRow := servedRow_of servedText
end Rime.Lemmas.OneRound.Tok
