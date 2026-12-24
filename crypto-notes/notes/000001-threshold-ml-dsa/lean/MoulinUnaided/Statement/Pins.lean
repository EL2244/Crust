import MoulinUnaided.Statement.Scheme
/-! # What the win and the caps mean at 17 of 25

The bounds on forgery stay true if the game bears fewer corrupt parties, counts more messages as signed or takes fewer requests. The witnesses play
one attempt with one corrupt party. These claims fix the three rules at the size of the tables. They read the log and one step. The win and the cap on
attempts hold for the model of each game on forgery, in a log with no command to reshare. The step is that over ideal preprocessing. No run at this size is played. -/
noncomputable section
namespace MoulinUnaided.Pins
open Common Common.Threshold Moulin Classical
/-- A key of 25 parties at `T = 17`, born while parties 9 to 24 are corrupt, with no command to reshare. -/
structure Scene {O : Type} {R : O → Type} {S : Scheme τ O R} (w : Log S) (key : Key) : Prop where
  card : ∀ i, S.card w.pub i = i
  corrupt : ∀ i, w.Corrupt i ↔ 9 ≤ i ∧ i < 25
  born : w.Born ⟨key, ⟨17, Finset.range 25, 0⟩⟩
  stays : ∀ i n h c a, ¬ w.Started i n (.reshare h c a)
/-- **The key is protected at 16 corrupt parties**, and a message counts as signed exactly if, in one request for it, an honest member answered and the honest
parties that answered are the honest signers. -/
def Win : Prop := ∀ (O : Type) (R : O → Type) (S : Scheme τ O R) Q (w : Log S) key, Scene w key → let h : Holding τ := ⟨key, ⟨17, Finset.range 25, 0⟩⟩
  (capped S Q).Protects w (strictAt 4) h ∧ ∀ msg sig, (capped S Q).New w w.Answered true 4 ⟨h, msg, sig⟩ ↔
    ¬ ∃ r : Request τ, r.share = h ∧ r.msg = msg ∧ (∃ i < 9, w.Answered i r) ∧ ∀ i, ¬ w.Corrupt i → (i ∈ r.signers ↔ w.Answered i r)
/-- **Below the cap each step is allowed**, and a party takes each request for an attempt of a loaded batch that it has not spent, whatever else it has spent. -/
def Takes : Prop := (∀ (O : Type) (R : O → Type) (S : Scheme τ O R) Q (w : Log S) i n x,
    (attempts fun c => ∃ i n, w.Started i n c).encard + 1 ≤ (Q.attempts : ℕ) → (capped S Q).allows w i n x) ∧
  ∀ i n (m : Machine) sid a b msg, m.loaded sid = some b → (sid, a) ∉ m.spent →
    Leaves (fun r => .release [] ∈ r.1.2 ∧ r.2.spent = insert (sid, a) m.spent) (m.step i n (.inl (.sign ⟨b.hold, b.task.S, msg, .attempt sid a⟩)))
end MoulinUnaided.Pins
