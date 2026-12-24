import MoulinMajority.Sealed.Identify.Witness.SeatRun
import MoulinMajority.Sealed.Identify.Witness.SeatFalse
/-! # The witnesses for true values of a batch and for misses -/
namespace MoulinMajority.Sealed.Identify.Witness
theorem seated_run_signs : Seats := seats'
theorem seated_run_misses : Misses := misses'
theorem shape_can_fail : Unshaped := unshaped
theorem product_can_fail : FalseProduct := falseProduct
theorem rounding_can_fail : FalseRounding := falseRounding
end MoulinMajority.Sealed.Identify.Witness
