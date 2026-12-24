import Refine.MoulinBlock.Proof.Joint
/-! # The joined game on the code can be played and won -/
noncomputable section
namespace Refine.MoulinBlock.Joint
open Aeneas Aeneas.Std Common Common.Threshold _root_.Moulin moulin_mpc Classical Refine.Feed
open Refine.MoulinUnaided.Wire (calls coinOf encode le)
open _root_.Block.Joined

/-- G reads the number of the stream from the end of its input. -/
@[reducible] def signing (y : _root_.MoulinBlock.Engine.Signs) : moulin_unaided.Ext :=
  { MoulinUnaided.Witness.base with g := fun _ x i => y (.ofNat 18 ((x.reverse.getD 5 0).val - 64)) (.ofNat _ i) }
theorem gives (t y) : signsIn (@calls (signing y)) t = y := by
  funext a j
  have e : (encode [t.sid, le 2 t.number, t.total, le 2 (64 + a), le 2 0]).reverse.getD 5 0 = .ofNat 256 (64 + a) := by
    have tail : ∀ a : Fin 18, (encode [le 2 (64 + a), le 2 0]).reverse = [0, 0, 16, 1, 0, .ofNat 256 (64 + a), 16, 1] := by
      decide +kernel
    rw [show encode [t.sid, le 2 t.number, t.total, le 2 (64 + a), le 2 0] =
      encode [t.sid, le 2 t.number, t.total] ++ encode [le 2 (64 + a), le 2 0] by simp [encode], List.reverse_append, tail]
    rfl
  show y (.ofNat 18 (((encode [t.sid, le 2 t.number, t.total, le 2 (64 + a), le 2 0]).reverse.getD 5 0).val - 64)) (.ofNat _ j) = _
  rw [e]
  congr 1
  · exact Fin.ext (by have := a.isLt; simp; omega)
  · exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
theorem delivered_back {τ O RO} {S : Scheme τ O RO} {c : Feed.Code S} {M : Model S} {Rel} {g g'} (e : Linked (c := c) Rel g g') (x) :
    M.delivered x g = (modelWith c M).delivered x g' := by
  obtain ⟨p, r⟩ := x
  have notes : (backLog g'.log).notes = g'.log.notes := by
    funext i n; simp only [Log.notes, backLog, List.flatMap_map]; congr 1; funext x; cases x <;> rfl
  have clean : (backLog g'.log).Clean = g'.log.Clean := by funext x; simp only [Log.Clean, party_back, corrupt_back]
  have serves : (backLog g'.log).Serves r = g'.log.Serves r := by
    funext x; simp only [Log.Serves, Log.Holds, started_back, noted_back, party_back, approved_back, echoed_back]; rfl
  have ready : (backLog g'.log).Ready true r = g'.log.Ready true r := by unfold Log.Ready; rw [clean, serves]
  have fits : M.Fitting (backLog g'.log) = (modelWith c M).Fitting g'.log := by funext x; unfold Model.Fitting; rw [clean]; rfl
  have live : M.Live (backLog g'.log) true p r = (modelWith c M).Live g'.log true p r := by
    simp only [Model.Live, corrupt_back, started_back, ready, fits, protects_back, line_back]
  have signed : (backLog g'.log).signed p r = g'.log.signed p r := by
    simp only [Log.signed, notes]; congr 2
  simp only [Model.delivered, e.log, live, signed]
theorem playable : Playable := by
  let z : ring.residues.Residues := Classical.choice inferInstance
  refine ⟨⟨signing, ⟨default, default, default⟩, ⟨.new _, z, z, z, z, z, .new _⟩, gives _⟩, fun wide g σ T msg ok => ⟨?_, ?_⟩⟩
  · rw [chance_eq σ T _ ok (funext (layout_eq wide σ T _ _ _)) (win := Path.built)]
    · obtain ⟨_ | _⟩ := g
      exacts [Path.delivers.1 msg, Path.delivers.2 msg]
    · intro x w w' e
      have st : w.state = fun i => (w'.state i).1 := funext fun i => (e.state i).1.symm
      have on (p y) : Block.Witness.NotedOn (backLog w'.log) p y ↔ Block.Witness.NotedOn w'.log p y :=
        forall₄_congr fun y o l _ => imp_congr_left (mem_back w'.log (.step p.i p.run y o l))
      rw [Path.built, delivered_back e, model_with]
      simp only [e.log, st, e.shared, Block.Witness.Built, on, corrupt_back]
  · rw [sameGame wide σ T _ _ _ _ _ _ ok]; exact Path.forges msg
end Refine.MoulinBlock.Joint
