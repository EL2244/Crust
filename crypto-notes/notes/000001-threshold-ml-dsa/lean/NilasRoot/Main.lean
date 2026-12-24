import NilasRoot.Proof.Nilas
import NilasRoot.Proof.Flurry
import NilasRoot.Proof.Families
import NilasRoot.Proof.Rime
import NilasRoot.Proof.MoulinMajority
import NilasRoot.Proof.X509
import NilasRoot.Proof.RimeWorks
import NilasRoot.Proof.MoulinMajorityWorks
import NilasRoot.Proof.Bounds
import NilasRoot.Proof.Thresholds
import NilasRoot.Proof.Units
/-! # The theorems on short-lived keys under a root key -/
namespace NilasRoot.Main
theorem composes : Composes := NilasRoot.composes
theorem learns : Learns := NilasRoot.learns
theorem counts : Counts := NilasRoot.counts
theorem passes : Passes := NilasRoot.passes
theorem reductions : Reductions := NilasRoot.reductions
theorem lifts : Lifts := NilasRoot.lifts
theorem thresholdRoot : ThresholdRoot := NilasRoot.thresholdRoot
theorem thresholdGains : ThresholdGains := NilasRoot.thresholdGains
theorem singleRoot : SingleRoot := NilasRoot.singleRoot
theorem plainFormat : PlainFormat := NilasRoot.plainFormat
theorem nilasLeaf : NilasLeaf := NilasRoot.nilasLeaf_holds
theorem underRoot : UnderRoot := NilasRoot.underRoot
theorem splits : Splits := NilasRoot.splits
theorem inScheme : InScheme := NilasRoot.inScheme_holds
theorem underStock : UnderStock := NilasRoot.underStock
theorem underGraupel : UnderGraupel := NilasRoot.underGraupel
theorem underMoulinUnaided : UnderMoulinUnaided := NilasRoot.underMoulinUnaided
theorem underMoulinMajority : UnderMoulinMajority := NilasRoot.underMoulinMajority
theorem underGyre : UnderGyre := NilasRoot.underGyre
theorem gyreWorks : GyreWorks := NilasRoot.gyreWorks
theorem underRime : UnderRime := NilasRoot.underRime
theorem graupelWorks : GraupelWorks := NilasRoot.graupelWorks
theorem moulinUnaidedWorks : MoulinUnaidedWorks := NilasRoot.moulinUnaidedWorks
theorem moulinMajorityWorks : MoulinMajorityWorks := NilasRoot.moulinMajorityWorks
theorem moulinMajorityBound : MoulinMajorityBound := NilasRoot.moulinMajorityBound
theorem rimeWorks : RimeWorks := NilasRoot.rimeWorks
theorem allCalls : AllCalls := NilasRoot.allCalls
theorem stockBound : StockBound := NilasRoot.stockBound_holds
theorem nilasBound : NilasBound := NilasRoot.nilasBound
theorem quantumSum : QuantumSum := NilasRoot.quantumSum
theorem rowsMeet : RowsMeet := NilasRoot.rowsMeet
theorem mixedUnderRoot : MixedUnderRoot := NilasRoot.mixedUnderRoot
theorem atRows : AtRows := NilasRoot.atRows
theorem x509Reads : X509.Reads := X509.reads
theorem x509UnderRoot : X509.UnderRoot := X509.underRoot
theorem x509Beside : X509.Beside := X509.besides
theorem flurryUnderRoot : FlurryLeaf.UnderRoot := FlurryLeaf.underRoot
theorem flurryLeaf : FlurryLeaf.LeafWins := FlurryLeaf.leafWins
theorem flurryJoin : FlurryLeaf.JoinFits := FlurryLeaf.joinFits
theorem flurryAdds : FlurryLeaf.Adds := FlurryLeaf.adds
theorem flurryCounted : FlurryLeaf.Counted := FlurryLeaf.counted
end NilasRoot.Main
