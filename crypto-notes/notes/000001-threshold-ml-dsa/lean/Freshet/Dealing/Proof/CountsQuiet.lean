import Freshet.Dealing.Statement.Reduction
import Freshet.Dealing.Proof.CountsAct
/-! # The steps of the first layer that make no counted move

The counts mark calls of `H`, calls of `G`, votes and the moves `entry` (`loud`). The draws of the first layer, its own table,
and the other moves of the dealing that it passes on (keys, tables of nonces and known parts) count nothing. This module
shows it for every step that holds no marked move. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function Count

variable {G : Setting} {α : Type}

/-- The move that gives a party its table of a key. -/
def isEntry : VMove G → Bool | .entry .. => true | _ => false
/-- The moves of the views game that a count marks: calls of `H` and `G`, votes and entries. -/
def loud (m : VMove G) : Bool := m.isH || m.isG || m.isVote || isEntry m

/-! ## Leaves -/
theorem liftV_le {o : VMove G → Bool} (m : VMove G) : Moves o (liftV m) (o m).toNat := Moves.call m
theorem liftV_deal (m : VMove G) (h : loud m = false) : Moves loud (liftV m) 0 := (liftV_le m).mono (by simp [h])
theorem getL_q : Moves loud (getL : SM G (LState G)) 0 := Moves.map (Moves.get _)
theorem modifyL_q (f : LState G → LState G) : Moves loud (modifyL f) 0 := Moves.modify ..
theorem draw_q (p : PMF α) : Moves loud (draw p : SM G α) 0 := Moves.sample ..
theorem ownRead_q (z : Point G) : Moves loud (ownRead z) 0 := Moves.fn fun sm => by
  simp only [ownRead]; split
  · exact Prog.Calls.pure _ _
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
theorem ownWrite_q (z : Point G) (v : z.Ans) : Moves loud (ownWrite z v) 0 := modifyL_q _
theorem hidV_q (i : HidIdx G) : Moves loud (hidV i) 0 := draw_q _
/-- A call of an oracle that the reduction keeps for itself. -/
theorem ask_q (z : Point G) (h : z.passed = false) : Moves loud (ask z) 0 := by
  cases z <;> simp [Point.passed] at h <;> first
    | exact ownRead_q _
    | exact Moves.bind0 getL_q fun _ => Moves.pure ..

/-! ## Dealing -/
theorem syncV_q (κ : Fin G.U) : Moves loud (syncV κ) 0 := modifyL_q _
theorem ensureRowsV_q (κ : Fin G.U) (i : Party G) : Moves loud (ensureRowsV κ i) 0 := by
  unfold ensureRowsV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | exact liftV_deal _ rfl
    | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem ensureAllRowsV_q (κ : Fin G.U) : Moves loud (ensureAllRowsV κ) 0 := by
  unfold ensureAllRowsV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | with_reducible exact ensureRowsV_q ..
    | exact liftV_deal _ rfl | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem ensureLotV_q (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) : Moves loud (ensureLotV κ A i a) 0 := by
  unfold ensureLotV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | exact liftV_deal _ rfl
    | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem ensureMasterV_q (κ : Fin G.U) (A : Mat) (i : Party G) : Moves loud (ensureMasterV κ A i) 0 := by
  unfold ensureMasterV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | with_reducible exact ensureLotV_q ..
    | exact liftV_deal _ rfl | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem drawHoldingV_q : Moves loud (drawHoldingV : SM G (Holding G)) 0 := by
  unfold drawHoldingV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | exact liftV_deal _ rfl
    | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem drawSentV_q (κ : Fin G.U) (l : Party G) : Moves loud (drawSentV κ l) 0 := by
  unfold drawSentV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | with_reducible exact drawHoldingV_q
    | exact liftV_deal _ rfl | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem showSpareV_q (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G)
    (acc : Party G → Lot G → Option (Pair × Op × Op)) : Moves loud (showSpareV κ a i b acc) 0 := by
  unfold showSpareV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | with_reducible exact ensureLotV_q ..
    | exact liftV_deal _ rfl | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only

/-! ## Keys and nonces -/
theorem markTarget_q (κ : Fin G.U) (e : Party G × Lot G) : Moves loud (markTarget κ e) 0 := by
  unfold markTarget
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | exact liftV_deal _ rfl
    | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem ensurePlacesV_q (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    Moves loud (ensurePlacesV κ a π w) 0 := by
  unfold ensurePlacesV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | with_reducible exact ensureLotV_q ..
    | exact liftV_deal _ rfl | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem keyOne_q (a : Rho × Mat) (κ : Fin G.U) (π : Plan G) (k : Fin G.K) : Moves loud (keyOne a κ π k) 0 := by
  unfold keyOne
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | with_reducible exact markTarget_q ..
    | with_reducible exact ensurePlacesV_q .. | exact liftV_deal _ rfl | exact ask_q _ rfl
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM | with_reducible apply Moves.ite
    | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem ensureKeyed_q (a : Rho × Mat) (κ : Fin G.U) : Moves loud (ensureKeyed a κ) 0 := by
  unfold ensureKeyed
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | with_reducible exact keyOne_q ..
    | exact liftV_deal _ rfl | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem nonceOne_q (κ : Fin G.U) (π : Plan G) (v : Fin G.V) (x : Pad G.b × (G.C → Share G)) :
    Moves loud (nonceOne κ π v x) 0 := by
  unfold nonceOne
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | with_reducible exact markTarget_q ..
    | exact liftV_deal _ rfl | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem nonceKey_q (κ : Fin G.U) (π : Plan G) (k : Fin G.K) : Moves loud (nonceKey κ π k) 0 := by
  unfold nonceKey
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | exact nonceOne_q ..
    | exact liftV_deal _ rfl | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem ensureTabled_q (a : Rho × Mat) (κ : Fin G.U) : Moves loud (ensureTabled a κ) 0 := by
  unfold ensureTabled
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | with_reducible exact ensureKeyed_q ..
    | with_reducible exact nonceKey_q .. | with_reducible exact ensurePlacesV_q .. | exact liftV_deal _ rfl
    | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only

/-! ## Locks -/
theorem ensureDealtV_q (κ : Fin G.U) (v : Fin G.V) : Moves loud (ensureDealtV κ v) 0 := by
  unfold ensureDealtV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | exact liftV_deal _ rfl
    | exact ask_q _ rfl | with_reducible apply Moves.bind0 | with_reducible apply Moves.map
    | with_reducible apply Moves.forM | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM
    | with_reducible apply Moves.ite | with_reducible apply Moves.dite | intro _ | split | dsimp only
theorem ensureSessionV_q (κ : Fin G.U) : Moves loud (ensureSessionV κ) 0 := by
  unfold ensureSessionV
  repeat' first
    | with_reducible exact Moves.pure .. | with_reducible exact Moves.get _ | with_reducible exact Moves.set ..
    | with_reducible exact Moves.modify .. | with_reducible exact Moves.sample .. | with_reducible exact getL_q
    | with_reducible exact modifyL_q _ | with_reducible exact draw_q _ | with_reducible exact ownRead_q _
    | with_reducible exact ownWrite_q .. | with_reducible exact hidV_q _ | with_reducible exact ensureAllRowsV_q _
    | with_reducible exact ensureDealtV_q .. | exact liftV_deal _ rfl | exact ask_q _ rfl
    | with_reducible apply Moves.bind0 | with_reducible apply Moves.map | with_reducible apply Moves.forM
    | with_reducible apply Moves.foldlM | with_reducible apply Moves.mapM | with_reducible apply Moves.ite
    | with_reducible apply Moves.dite | intro _ | split | dsimp only
end Freshet.Dealing
