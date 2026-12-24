import PackedResponses.Statement
import PackedResponses.Proof.Joined
import PackedResponses.Proof.Grid
import PackedResponses.Proof.Lists
import PackedResponses.Proof.Listings
/-! # Packed responses, grids and second listings: the theorems -/
namespace PackedResponses

theorem packs : Packs := Proof.packs
theorem moduli : Moduli := Proof.moduli
theorem classLemma : ClassLemma := Proof.classLemma
theorem draws : Draws := Proof.draws
theorem decodes : Decodes := Proof.decodes
theorem simulated : Simulated := Proof.simulated
theorem locks : Locks := Proof.locks
theorem joined : Joined := Proof.joined_claim
theorem grid : Grid := Proof.grid
theorem gridFits : GridFits := Proof.gridFits
theorem gridFigures : GridFigures := Proof.gridFigures
theorem figures : Figures := Proof.figures
theorem coinOpens : Coin := Proof.coin_claim
theorem marks : Marks := Proof.marks
theorem freshShift : FreshShift := Proof.freshShift
theorem stakes : Stakes := Proof.stakes
theorem coinsAhead : Coins := Proof.coins_claim
theorem lateTrial : LateTrial := Proof.lateTrial
theorem beyondCap : BeyondCap := Proof.beyondCap

end PackedResponses
