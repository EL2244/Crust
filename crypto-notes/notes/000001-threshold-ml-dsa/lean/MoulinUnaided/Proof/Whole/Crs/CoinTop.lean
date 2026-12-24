import MoulinUnaided.Proof.Whole.Crs.CoinBox
import MoulinUnaided.Proof.Whole.Crs.CoinDeferTop
import MoulinUnaided.Proof.Whole.Crs.CoinJoin
import MoulinUnaided.Proof.Whole.Crs.CoinLoose
import MoulinUnaided.Proof.Whole.Crs.CoinNameTop
import MoulinUnaided.Proof.Whole.Crs.CoinPlain
namespace MoulinUnaided.Whole.CrsLayer
theorem lands : Lands := Land.lands_of Land.names Land.loosens Land.defers Land.boxes Land.plain_eq
end MoulinUnaided.Whole.CrsLayer
