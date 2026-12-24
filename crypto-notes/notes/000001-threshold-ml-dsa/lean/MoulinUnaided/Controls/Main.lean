import MoulinUnaided.Proof.Controls.Often
import MoulinUnaided.Proof.Controls.Forced
/-! # The witnesses and controls for unaided Moulin, over the ideal board and on real messages -/
namespace MoulinUnaided.Controls

theorem resharing_stores : Reshares := reshares
theorem relay_delivers : Delivers := delivers
theorem rejects_means : Meaning := meaning
theorem cover_needed : CoverNeeded := coverNeeded
theorem load_check_needed : LoadCheckNeeded := loadCheckNeeded
theorem not_rare : Often := often
theorem wire_resharing_stores : Wire.Reshares := Wire.reshares
theorem wire_relay_delivers : Wire.Delivers := Wire.delivers
theorem relay_forced : Forced := forced
theorem wire_relay_forced : Wire.Forced := Wire.forced

end MoulinUnaided.Controls
