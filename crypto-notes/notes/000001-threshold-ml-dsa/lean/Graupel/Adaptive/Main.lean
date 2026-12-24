import Graupel.Adaptive.Proof.Draws
import Graupel.Adaptive.Proof.Shift
import Graupel.Adaptive.Proof.Gate
import Graupel.Adaptive.Proof.Blind
import Graupel.Adaptive.Proof.Shares
import Graupel.Adaptive.Proof.CentreFeeds
namespace Graupel.Adaptive

theorem draws : Draws := draws_holds
theorem shift : Shift := shift_holds
theorem blind : Blind := blind_holds
theorem gate_shut : Gate := gate_holds
theorem gate_many : GateMany := gateMany_holds
theorem box_draws : BoxDraws := boxDraws_holds
theorem box_shift : BoxShift := boxShift_holds
theorem box_hidden : BoxHidden := boxHidden_holds
theorem box_ratio : BoxRatio := boxRatio_holds
theorem box_blind : BoxBlind := boxBlind_holds
theorem lock_smooth : LockSmooth := lockSmooth_holds
theorem whole : Whole := whole_holds
theorem sampled : Sampled := sampled_holds
theorem unshared : Unshared := unshared_holds
theorem centre_hides : Centre.Hides := Centre.counted
theorem centre_hides_quantum : Centre.HidesQuantum := Centre.quantum
theorem centre_hides_within : Centre.HidesWithin := Centre.bound
theorem centre_forwards : Centre.Forwards := Centre.host
theorem centre_cost : Centre.Cost := Centre.cost
theorem centre_feeds : Centre.Feeds := Centre.feeds
theorem centre_masks : Centre.Masks := Centre.masks

end Graupel.Adaptive
