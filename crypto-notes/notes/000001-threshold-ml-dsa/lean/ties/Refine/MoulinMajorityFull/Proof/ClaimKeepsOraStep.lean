import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraFn
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

abbrev fnProg (k : Kit G) (last : LayerOutput G β → State G → X Bool) (f : Fun) (w : GameState G) (sfl : (safeFed k).σ)
    (rg : (kemGame k).σ) :=
  ((callFun f).via (fun y => right (V₀ := (wire k (LayerOutput G β)).V) (vcFn last w y))).via
    (innerKept (V₀ := (above k last).V) ((safeFed k).comp (kemGame k)) (sfFn k sfl rg))
theorem besideOn_fn (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (f : Fun) (s : St G) (d : Hosts G) (ws : Wires G) (w : GameState G)
    (sfl : (safeFed k).σ) (rg : (kemGame k).σ) :
    (besideOn k (relayPlain k N fin) out last).host (.fn f) (s, d, (ws, (), w), (sfl, rg)) =
      (fun r => (r, s, d, (ws, (), w), (sfl, rg))) <$> right (right (fnProg k last f w sfl rg)) := by
  have e1 := comp_host_fwd (relayPlain k N fin).layer ((approvalLayer k out).comp (onBytesFed k last)) (.fn f) (Sum.inr (ByteMove.fn f))
    id s (d, (ws, (), w), (sfl, rg)) (relay_fn k N fin f s)
  have e2 := comp_host_fwd (approvalLayer k out) (onBytesFed k last) (.inr (.fn f)) (ByteMove.fn f) id d ((ws, (), w), (sfl, rg))
    (gate_fn k out f d)
  refine e1.trans ?_
  rw [e2, onBytesFed_fn]
  erw [right_map]
  erw [right_map]
  erw [right_map]
  erw [Law.map_eq, Law.map_eq, Law.map_eq]
  erw [Law.bind_assoc, Law.bind_assoc]
  rfl
theorem besideProg_fn_raw (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (f : Fun) (u : Fin 3 → Sixty)
    (t : (beside k (relayPlain k N fin) out last).σ) :
    (besideProg k (relayPlain k N fin) out last).step (.fn f) u t = (fun v => (v, t)) <$>
      (raise (right (right (fnProg k last f t.2.2.1.2.2 (t.2.2.2.1, List.ofFn u) t.2.2.2.2)))).via
        (toPoint k (relayPlain k N fin) out last) := by
  obtain ⟨s, d, ⟨ws, ⟨⟩, w⟩, sf, rg⟩ := t
  show (fun r => (r.1, feedOut k _ out last r.2)) <$> (raise ((besideOn k (relayPlain k N fin) out last).host (.fn f)
    (s, d, (ws, (), w), (sf, List.ofFn u), rg))).via (toPoint k _ out last) = _
  erw [besideOn_fn k N fin out last f s d ws w (sf, List.ofFn u) rg]
  erw [raise, via_map, via_map]
  erw [Law.map_eq, Law.map_eq, Law.map_eq, Law.bind_assoc]
  rfl
end Refine.MoulinMajorityFull
