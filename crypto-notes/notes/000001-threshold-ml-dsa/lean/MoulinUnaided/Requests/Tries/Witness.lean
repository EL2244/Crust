import MoulinUnaided.Requests.Tries.Statement
import MoulinUnaided.Requests.Witness
/-! # With one try, a request with a list passes the screen and signs

The relay and two forgers of `Requests/Witness`, behind the screen. The chances are positive along one path, on which the key, the matrix and the nonces are 0 and the hash is constant.
`Second` plays two tries. Not played: a resharing, and so the screen's test on empty echoes, which `Echoes` compares with that of `Refused/Keyed`. -/
noncomputable section
namespace MoulinUnaided.Requests.Tries
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ')
open OneKey.Played (G₃ limits)
open Played (caps Codes relay forger handing)
/-- The goal of the claims is met, and party 0 has taken the request. -/
def despite (G : ℕ) (T : Tools G₃) : Goal (heard G caps T limits 4).onBoard (Forgery τ' × Request τ') := fun x g => do
  pure ((← (board G caps T limits 4).bearing.unanswered 4 x.1 g) ∧ g.log.Started 0 2 (.sign x.2) ∧ g.log.Noted 0 2 (.release []))
/-- The coordinator notes a valid signature on the request, and each signer has taken this request in its run 2. -/
def taken (G : ℕ) (T : Tools G₃) : Goal (heard G caps T limits 4).onBoard (Session τ' × Request τ') := fun x g => do
  pure ((← (board G caps T limits 4).delivered x g) ∧ ∀ i ∈ x.2.signers, g.log.Started i 2 (.sign x.2) ∧ g.log.Noted i 2 (.release []))
/-- **The runs pass behind the screen**, for each nonempty list of attempts of block 0 without a repeat: the relay to a signature on one listed attempt, a forger after
a request on another message has signed, and a forger before any request. -/
def Passes : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ u v, Codes T num →
  party (σ.host u) = 1 → party (σ.host v) = 0 → κ.failure < 1 / 2 →
  (∀ l : List Slot, l.Nodup → (∀ b ∈ l, b.1 = 0) → ∀ a ∈ l, 0 < chance party F₀ Ψ (taken 1 T) (handing u v (relay T num msg l a)) ∧
    ∀ msg' ≠ msg, 0 < chance party F₀ Ψ (despite 1 T) (handing u v (Played.second T num msg l a msg'))) ∧
    0 < forgery 1 party F₀ Ψ (handing u v (forger T num msg))
/-- **The store takes a key generation of a fit committee under a new number just if it took fewer than `G` before**, within the other caps. It then names the session, counts it and
holds the outputs that the engine hands over. Else it stays as it was. -/
def Room : Prop := ∀ G Q (Z : Members) C R (v : Entry) e (w : Store Z C R) c, taskOf v.key e.t = .keygen c → Fit (· ∈ C) c → w.1.1.named v.sid = none →
  w.1.1.count.2 ≤ (Q.resharings, Q.batches) → let b := w.1.1
  around G Q Z C R (.enter v e) w = if b.count.1 < G then (fun f => (some (), (⟨update b.named v.sid (some (.keygen c, ⟨0, 0, 0, 0, 0, 0, 0⟩)), b.count + (1, 0, 0),
    update b.drawn v.sid (some f), b.fetched⟩, update w.1.2 v.sid (Live e.t (Layout.unlisted e.told))), w.2)) <$> sample (handed v (Engine.honestPart e))
  else pure (some (), w)
/-- **Outside the requests, the screen tests an empty echo as that of `Refused/Keyed` does.** -/
def Echoes : Prop := ∀ (E : Engine.Setup) (T : Tools E) (N : Set (ℕ × Task)) (p : Place) (S : Finset ℕ),
  (T.suite.keyOf (.inl p) ∈ N ∧ S = (T.suite.keyOf (.inl p)).2.S) ↔ ((p.sid, p.task) ∈ N ∧ (p, S) = p.at)
end MoulinUnaided.Requests.Tries
