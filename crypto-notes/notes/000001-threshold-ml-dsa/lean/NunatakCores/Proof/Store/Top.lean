import NunatakCores.Proof.Store.Apart
import NunatakCores.Proof.Store.Link
import NunatakCores.Proof.Store.Flat
/-! # The two steps that draw items late -/
namespace NunatakCores
theorem stepRedraw (h : Rounding) : StepRedraw := Store.stepRedraw_of (Store.link h)
theorem stepBlind (h : Rounding) : StepBlind := Store.stepBlind_of (Store.link h) Store.flat Store.apart
end NunatakCores
