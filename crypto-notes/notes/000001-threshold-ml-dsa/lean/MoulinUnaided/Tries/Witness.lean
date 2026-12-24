import MoulinUnaided.Tries.Statement
import MoulinUnaided.Refused.Keyed.Witness
/-! # One try can be played, and the cap counts the tries that are handed over -/
noncomputable section
namespace MoulinUnaided.Active.Tries
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey.Played (caps limits Codes relay forger)
/-- **With one try both runs of `ActivePlay` pass**, along one path: the relay to a signature, and the forger to a win. -/
def Passes : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < chance party F₀ Ψ (board 1 caps T limits 4).delivered (Played.handing a b (relay T num msg)) ∧
    0 < forgery 1 party F₀ Ψ (Played.handing a b (forger T num msg))
/-- **The store takes a key generation of a fit committee under a new number just if it took fewer than `G` before**, within the other caps. It then names the session, counts it and
holds the outputs that the engine hands over. Else it stays as it was. -/
def Room : Prop := ∀ G Q (Z : Members) C R (v : Entry) e (w : Store Z C R) c, taskOf v.key e.t = .keygen c → Fit (· ∈ C) c → w.1.1.named v.sid = none →
  w.1.1.count.2 ≤ (Q.resharings, Q.batches) → let b := w.1.1
  around G Q Z C R (.enter v e) w = if b.count.1 < G then (fun f => (some (), (⟨update b.named v.sid (some (.keygen c, ⟨0, 0, 0, 0, 0, 0, 0⟩)), b.count + (1, 0, 0),
    update b.drawn v.sid (some f), b.fetched⟩, update w.1.2 v.sid (Live e.t (Layout.unlisted e.told))), w.2)) <$> sample (handed v (Engine.honestPart e))
  else pure (some (), w)
end MoulinUnaided.Active.Tries
