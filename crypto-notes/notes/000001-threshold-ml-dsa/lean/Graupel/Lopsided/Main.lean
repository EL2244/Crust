import Graupel.Lopsided.Proof.Witness

namespace Graupel.Lopsided

theorem rejection : AbstractClaim := abstractClaim
theorem full_count : FullCount := fullCount
theorem fit : FitClaim := ⟨meets, joined, rates, forgetsCentre⟩
theorem controls : Controls := ⟨shiftOccurs, shiftIsRead⟩

end Graupel.Lopsided
