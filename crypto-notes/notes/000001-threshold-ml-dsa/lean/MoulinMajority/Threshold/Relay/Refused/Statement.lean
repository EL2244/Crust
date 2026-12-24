import MoulinMajority.Threshold.Relay
import Common.Threshold.Refused.Statement.Bearing
/-! # MoulinMajority with an honest coordinator: refused or ignored commands to reshare do not void the bounds

The bounds of Threshold/Relay, for the chance in which no command makes the key count as lost, as in
Threshold/Refused/Statement. They hold since parties act only for the listed committees, each within the bound by the
premise Setup.Ok. The list is a premise on the deployment: where holders accept a move to an unfit committee off the
list, they hand over the key, and this win counts the forgery. Only the two bounds below are restated. -/
noncomputable section
namespace MoulinMajority.Threshold.Relay.Refused
open Classical Function Shared.Games Moulin.Proof Common Common.Threshold
open Moulin.Proof.Box (Ora X)

/-- Threshold.UnforgeableCoordinated for this chance. -/
def UnforgeableCoordinated : Prop := ∀ (G : Setup) (M n : ℕ) (level : Fin 5) (A : Threshold.Adversary (forming G).scheme (Forgery (types G))),
  G.Ok → Clean.Sizes G (5 * (M + 2)) → n + 40 * M ≤ 2 ^ 258 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → let B := (toGame G).run ((forming G).strip G.corrupt A)
  (coordinated G).adv (.random Ora.law) G.corrupt ((coordinated G).bearing.unapproved level) A ≤
    loss G (fun κ => World.rom.nma65 true (forger G κ B) + fixedPoint (n + 40 * M) (5 * (M + 2))) + collision (n + 40 * M) (5 * (M + 2))
/-- Threshold.UnforgeableCoordinatedQuantum for this chance. -/
def UnforgeableCoordinatedQuantum : Prop := ∀ (G : Setup) (M n d h : ℕ) (level : Fin 5)
  (A : Quantum.Attacker _ (Threshold.Move (forming G).scheme) Threshold.Move.Reply (Forgery (types G))), G.Ok → Clean.Sizes G (5 * (M + 4)) →
  n + d + h ≤ 2 ^ 258 → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := 5 * (M + 4) + 2; let v := Gains.quantum n d h; let B := (toGame G).run ((forming G).strip G.corrupt A.shadow)
  (coordinated G).adv (.random Ora.law) G.corrupt ((coordinated G).bearing.unapproved level) A.shadow ≤ loss G (fun κ =>
    World.rom.nma65 true (forger G κ B) + v.search 1 (4096 * N + 40 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * N + 40 * (M + 2)) (1 / 2 ^ 512)
end MoulinMajority.Threshold.Relay.Refused
