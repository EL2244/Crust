import MoulinMajority.Sealed.Adaptive.Keys.WitnessHands
/-! # How little voids the claims on all keys, and how little excuses a message

The budget ranges over all keys, and keys move with no approval. These controls show the price of both. Five steps at each member of one committee void the budget for good, with no fall, no approval and an exact
repeat of an honest reply, in a key generation that never ends. A key of a large committee can move to a committee of three, where two approvals and one fall excuse a message. In the one committee of 128 no resharing fits.

*Limits.* The five steps are run at tables under which no ciphertext fails, with a code that decodes. `Weakest` reads the goal on a log. The move itself is the run of `Keys/WitnessHands`, whose premises the setup meets,
and no claim plays the move, the approvals and a signature in one run. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Common Common.Threshold
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Adaptive.Witness (large)
variable {G : Setup} (W : Gear G) (dec : Bytes → Inner G)

/-- Each member of committee 0 starts, takes the reply to round 1 and is copied. Then both processes take the same reply to round 2. All five steps are orders, so nothing is approved. -/
def repeating : Net W Unit := do
  let all := everyone (born G); let y ← starting W; let x ← greeting W 0 (born G) y (sentTo (born G) y)
  let _ ← toEach W all fun _ => .copy 0 1
  let _ ← roundOn W dec 0 (born G) false x
  let z ← replyOn W dec (born G) all false x
  let _ ← toEach W all fun i => .give 1 (z.2 i)
  pure ()
/-- These steps void the budget with no fall, and a budget that has failed stays failed, whatever follows. -/
def Spoils : Prop := (∀ G, Ready G → ∀ (W : Gear G) dec, Sends Threshold.Move.isOracle (fun _ : Unit => repeating W dec) (5 * #(G.members 0)) ∧
    ∀ o K h x, Undoes W dec → Unfailing W o h x → ∃ z, ((), z) ∈ outcomes o (repeating W dec) (opening W K h x) ∧ fallen z.log = ∅ ∧ ¬ Budget z.log) ∧
  ∀ (G : Setup) (W : Gear G) (w : Log (layered W)) e, Budget (w.add e) → Budget w
/-- A committee of 125 machines at threshold 125, and one of 3 machines at threshold 3. -/
def uneven : Setup := ⟨128, 2 ^ 64, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, fun j => if j.val < 125 then 0 else 1, fun j => if j.val < 125 then j.val + 1 else j.val - 124,
  fun ρ => if ρ = 0 then 125 else 3, fun _ => .c32⟩
/-- This setup meets the premises of the move from the large committee to the small one. Once a share is stored there, one fall and the approvals of the two other members excuse a message under each sharing of the same
key generation. In the setup of `Met` no resharing is fit. -/
def Weakest : Prop := (Twice uneven ∧ #(uneven.members 0) = 125 ∧ #(uneven.members 1) = 3 ∧ uneven.f 1 = 1 ∧
    ∀ (W : Gear uneven) (w : Log (layered W)) key key' msg ts, Stored w key' → key'.keyNo = key.keyNo → key'.committee = 1 → ∀ i ∈ uneven.members 1, w.Corrupt i →
      (∀ j ∈ (uneven.members 1).erase i, w.Approved j ⟨holding uneven Unit (formOf W).level [key'] key', uneven.members 1, msg, .attempts ts⟩) → Excused w key msg) ∧
  ∀ S key ρ, ¬ (Task.reshare (G := large) S key ρ).Ok
end MoulinMajority.Adaptive.Sealed.Keys.Witness
