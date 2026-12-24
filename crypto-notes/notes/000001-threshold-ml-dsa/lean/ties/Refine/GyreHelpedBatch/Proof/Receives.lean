import Refine.GyreHelpedBatch.Proof.KeygenHand
import GyreHelped.Engine.Proof.Deal.Masks
/-! # The holders' shares in setting B -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

theorem receives' : Receives := by
  intro O c valid W st
  have hv := valid.1
  choose! Q hQ using Deal.holderShares c.M c.N c.T c.handed (fun a => Deal.maskSeeds c.N c.T a) st W hv.1 hv.2.2
    fun a => Deal.card_within hv.2.1
  refine ⟨Q, fun v h => ⟨(hQ v h).1, (hQ v h).2.1⟩, ?_⟩
  intro me mem task keys own seed w y i x z h
  have e : read (Party.Handed.bytes (i := i)) x.bytes = some x :=
    read_enc fun x' e => (handed_inj (w := w) x x' (rest := []) (by rw [e, List.append_nil])).1
  unfold Party.receive at h
  rw [e] at h
  dsimp only at h
  split_ifs at h with c1 c2
  cases h
  refine ⟨⟨rfl, rfl, rfl, c2⟩, fun g v hv => ?_⟩
  rw [← (hQ v hv).2.2 i]
  dsimp only [Deal.holderShare]
  refine sum_congr rfl fun a _ => ?_
  obtain ⟨g1, g2, g3⟩ := g a
  rw [g2, g3, List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]
  simp only [Deal.maskTaken, show Party.stream O w y a w.me = st a i from g1]
  rfl
end Refine.GyreHelpedBatch
