import Refine.MoulinBlock.Statement.Blocking
import Refine.MoulinUnaided.Statement.Played
/-! # A block sends what the scheme's party sends

After the final check, the padded message of Blocking carries the value that Machine.batch hands to the board, less the void
attempts, and the check commits to the same share. The attempts that the block keeps are those that Machine.online reads.
Each step is claimed alone, on a view that is given to both sides. -/
noncomputable section
namespace Refine.MoulinBlock
open Common _root_.Moulin Classical
open Refine.MoulinUnaided (authValues)
open Refine.MoulinUnaided.Wire hiding play acts Plays Weighted Played
open _root_.Block (Machine Task τ rank lagrange)
open MoulinTracked.Signer (Slot)
variable [set : Grade]

/-- The acts of a step on the board, where each release and each pass is granted. -/
def acts {α : Type} (g : (z : IdealSigner.Oracle) → z.Answer) (x : Block.Party α) :
    List (Channels.Act Block.rounds Block.Val F) := ((play g True x).map (·.2)).getD []
omit set in
/-- The weight of a place among the signers is the model's weight, where the indices are the ranks in the committee. -/
def Weighted : Prop := ∀ (K : Type) [_root_.Field K] (ps S : Finset ℕ) (r n), S ⊆ ps → ∀ j ∈ S,
  Parties.weight ⟨r, (S.sort (· ≤ ·)).map (rank ps), n⟩ K ((S.sort (· ≤ ·)).idxOf j) = lagrange K ps S j
/-- The message that loads a block, its check, what the model's party stores once the check has passed, and what the block
keeps, which is the data that Plays reads from that store. -/
def PlaysBlock : Prop := ∀ (ε ω : Type) O (ch : Chan) (s : Blocking ε ω) g i n (m : Machine) sid (t : Task) old (h : Threshold.Holding τ),
  ch.party → m.sh old = s.sh → t.weight Fp i = ch.parties.weight Fp ch.place → t.first i = decide (ch.place = 0) →
  s.pk = ⟨h.key.1, g (.expandA h.key.1), h.key.2⟩ → m.sq old = s.sq → t.weight Fq i = ch.parties.weight Fq ch.place →
  (∀ x, s.loadedShares O ch x = .ok (m.got sid false) → ∃ p v, acts g (m.batch i n sid t old h []) = [.send p v] ∧
    (·.1.data) <$> s.load O ch x = .ok [packMod (ch.pad O "load" [ch.dg, ch.parties.lw O]
      (List.ofFn (authValues (v .load)) ++ x.2.flatMap fun a => List.ofFn (v .dw a)))]) ∧
  ∀ l live dw, let me := m.got sid false
    (∃ p δ, acts g (m.batch i n sid t old h [.loaded (authOf (l.values P 0)) dw]) = [.commit p δ] ∧
      (·.1) <$> s.checkKey O ch l (me, live) = commits O ch s.coins "load-commit" "load-open" δ) ∧
    (∀ x, ∃ y ∈ play g True (m.batch i n sid t old h [.go, x, .loaded (authOf (l.values P 0)) dw]), y.1.2.got = m.got ∧
      y.1.2.stored = m.stored ∧ y.1.2.loaded sid = some ⟨t, n, old, h, authOf (l.values P 0), dw⟩) ∧
    ∀ r k b, s.checkKey O ch l (me, live) = .ok (r, { s with coins := s.coins.erase .check, phase := .commit k b }) →
      (∀ a ∈ live, dw a = chunk 768 ((l.values P 0).drop 5895) (live.idxOf a)) →
      b.fixed = ⟨true, t.first i, set.size, s.pk, (authOf (l.values P 0)).1, t.weight Fq i • m.sq old + me.pads.2⟩ ∧
      ∀ a, b.left.getD a.val none =
        if a ∈ live then some ⟨dw a, liftVec set.size.lift₁ (me.pub a).1 0, me.attempt (t.first i) s.pk.A a⟩ else none
/-- The attempts left in b are those of the block sid that are live and not spent. -/
def Unspent (b : Batch) (sid : ℕ) (live : Slot → Prop) (spent : Set (ℕ × Slot)) : Prop :=
  b.left.length ≤ 238 ∧ ∀ a : Slot, (b.left.getD a.val none).isSome ↔ live a ∧ (sid, a) ∉ spent
/-- **Each attempt serves once.** The step of a request that spends attempts (Batch.spend) passes just when the list rises and names one or more attempts, all
live and unspent, and it then marks them,
while a refusal in this step changes nothing. On one live attempt it passes just when the model's party starts to sign, and both
then hold the same attempts as spent. -/
def Spends : Prop := ∀ O (b : Batch) sid live (m : Machine) msg, Unspent b sid live m.spent →
  (∀ listed, let r := b.spend O listed msg
    if h : ∃ ns, rising listed = some ns ∧ ns ≠ [] ∧ ∀ n ∈ ns, ∃ a : Slot, a.val = n ∧ live a ∧ (sid, a) ∉ m.spent then
      r.1.isOk ∧ Unspent r.2 sid live (m.spent ∪ {x | x.1 = sid ∧ x.2.val ∈ h.choose})
    else r = (.error .Request, b)) ∧
  ∀ g ok i n h S (a : Slot), live a → (∃ L ∈ m.loaded sid, L.hold = h ∧ L.task.S = S) → let r := b.spend O (counted [a.val]) msg
    ∃ y ∈ play g ok (m.start i n (.sign ⟨h, S, msg, .attempt sid a⟩)), (r.1.isOk ↔ y.2 ≠ []) ∧ Unspent r.2 sid live y.1.2.spent
omit set in
def Played : Prop := Weighted ∧ ∀ [Grade], PlaysBlock ∧ Plays ∧ Spends
end Refine.MoulinBlock
