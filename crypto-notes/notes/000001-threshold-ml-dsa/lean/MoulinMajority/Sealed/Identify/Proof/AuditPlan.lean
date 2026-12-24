import MoulinMajority.Sealed.Identify.Audit
import MoulinMajority.Sealed.Identify.Proof.SeatRest
import MoulinMajority.Sealed.Identify.Proof.FindRowWalk
/-! # The steps of the bound on far pairs -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure.Audit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sealed.Identify.Row (Top chosen)
open MoulinMajority.Find (rowDraw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}

def bound (t : Task G) : ℤ := 8027 * (2816 * t.audits * #t.rounders) * Moulin.P ^ 2
/-- The place of coefficient number n of a row. -/
def pos (r : Broadcast G) (n : ℕ) : ℕ := 2816 * (r.audited.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816
/-- Each row sums the errors E to a small value. -/
def Passes (t : Task G) (r : Broadcast G) (E : ℕ → ZMod (Moulin.P * q)) : Prop :=
  ∀ g < 40, 500 * (∑ n ∈ range (2816 * t.audits) with r.rows g n, E (pos r n)).valMinAbs ^ 2 ≤ bound t
/-- The pairs with no seeds or with a large error. -/
def farSet (t : Task G) (Met : ℕ → Prop) (E : ℕ → ZMod (Moulin.P * q)) : Finset (Fin 64) :=
  {c : Fin 64 | c.1 < t.candidates ∧ (¬ Met c ∨ ∃ k < 2816, 4 * bound t < 500 * (E (2816 * c + k)).valMinAbs ^ 2)}
def Slips (t : Task G) (p : ℝ) (s : ℕ) (Met : ℕ → Prop) (E : ℕ → ZMod (Moulin.P * q)) (r : Broadcast G) : Prop :=
  t.Batch ∧ (t.attempts : ℝ) ≤ p * t.candidates ∧ s ≤ #(farSet t Met E) ∧ (∀ c ∈ r.audited, Met c) ∧ Passes t r E
/-- **The draw.** -/
def Draws : Prop := ∀ (G : Setup) (t : Task G) (p : ℝ) s Met E, 0 ≤ p → avg (rowDraw t) (fun r => Row.ind (Slips t p s Met E r)) ≤ .ofReal (p ^ s + 1 / 2 ^ 40)

variable (w : World D) (t : Task G) (h : Record G)
def tableOf : Seeds G := fun i c u => (w.o (.inr (.bindSeed u (h.nonces i) i c)), dithered w u h.rid h.salt i c)
/-- A seed with the hash of round 2, if there is one. -/
def seedAt (c : Fin 64) (i : Party G) : Dig := chosen (fun u => (tableOf w h i c u).1) ((h.seeds i).getD ((places t i).idxOf c) 0)
def metAt (c : ℕ) : Prop := Meets t h (tableOf w h) (.ofNat 64 c) (seedAt w t h (.ofNat 64 c))
/-- What party j holds after the reply to round 2, but for its dithers. -/
def dealtTo (j : Party G) : PartyState G := ⟨streams w j h.rid, h.log.rounds[1]?.elim 0 fun y => (y.2.priv j).received, 0⟩
def errAt (n : ℕ) : ZMod (Moulin.P * q) := let c : Fin 64 := .ofNat 64 (n / 2816)
  (slip t h (dealtTo w h) (∑ i ∈ t.rounders, (tableOf w h i c (seedAt w t h c i)).2) (n / 2816) (n % 2816) : ℤ)
/-- The event on the record alone. -/
def Bad (p : ℝ) (s : ℕ) : Prop := ∃ y ∈ h.log.rounds[2]?, Slips t p s (metAt w t h) (errAt w t h) y.2.broadcast
/-- The tests of the coordinator on the messages of round 4 have passed. -/
def Checked : Prop := ∀ y₂ ∈ h.log.rounds[2]?, ∀ y₃ ∈ h.log.rounds[3]?, (h.log.audit t y₂.2.broadcast y₃.1).2 ∧ ∀ i ∈ t.rounders, ∀ c : Fin 64, c.1 ∈ y₂.2.broadcast.audited →
  ∃ u, (h.seeds i)[(places t i).idxOf c]? = some (tableOf w h i c u).1 ∧ (y₃.1 i).seeds c = some (tableOf w h i c u).2
/-- What the walk keeps of a batch at its commit point. -/
structure Kept (e : Seat G) : Prop where
  (batch : t.Batch) (len : h.log.rounds.length = lock t + 1) (checked : Checked w t h)
  done : ∃ i ∈ t.signers, ∃ κ, (t.plan.party t i).after h.log.gots = .done κ
  formed : ∀ n y, 1 ≤ n → h.log.rounds[n]? = some y → Formed t h.salt { rounds := h.log.rounds.take n } y
  sent : ∀ j ∈ t.parties \ G.corrupt, ∀ n y s k, 1 ≤ n → h.log.rounds[n]? = some y → (t.plan.party t j).after (h.log.gots.take n) = .send s k →
    y.1 j = s.body (own w t h e j)
def Binds : Prop := ∀ i ∈ t.rounders, ∀ c ∈ places t i, Injective fun u => (tableOf w h i c u).1
/-- **The verdict.** -/
def Judges : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (w : World D) t h e (o : Party G → PartyState G) (p : ℝ) s, G.Ok → Kept w t h e → Binds w t h →
  (∀ j ∈ t.signers \ G.corrupt, o j = own w t h e j) → (t.attempts : ℝ) ≤ p * t.candidates →
  s ≤ #{c : Fin 64 | c.1 < t.candidates ∧ Far t h o (tableOf w h) c} → Bad w t h p s
/-- The whole program of the coordinator. -/
def whole (dec : Reader G) (pub : List KeyInfo) (n : ℕ) : Coordinator D (KeyInfo × (Selector G × List (List (Party G) × Finding G)) × List (Committed G)) := do
  let a ← askCorrupt {}; pure (a.key, ← lifetimeAudited dec pub a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
/-- **The mean.** -/
def Means : Prop := Draws → ∀ (G : Setup) (V : Type) (D : Form G V) (w : World D) dec pub n (p : ℝ) s, 0 ≤ p →
  (∀ k, Top (fun y _ => Row.ind (∃ x ∈ y.2.2, x.h.no = k ∧ Bad w x.t x.h p s)) (whole (D := D) dec pub n) {} ≤ .ofReal (p ^ s + 1 / 2 ^ 40)) ∧
  Top (fun y _ => Row.ind (∃ x ∈ y.2.2, Bad w x.t x.h p s)) (whole (D := D) dec pub n) {} ≤ n * .ofReal (p ^ s + 1 / 2 ^ 40)
/-- The entry is kept, and its processes hold what the record gives. -/
def Sound (z : St D) (x : Committed G) : Prop := ∃ e, Kept w x.t x.h e ∧ ∀ j ∈ x.t.signers \ G.corrupt,
  ∃ a, proc z j (x.c j) = some a ∧ ∃ b ∈ a.memory.batch, b.own = own w x.t x.h e j
/-- **The walk.** -/
def Walks : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (w : World D) dec n, G.Ok → Reads D dec → Base w (first' w) →
  Gives w.o (whole (D := D) dec w.pub.1 n) {} (first' w) fun y m z => Base w z ∧ (Clashed w m ∨ ∀ x ∈ y.2.2, Sound w z x)
/-- Some hash of a seed of a logged batch has two inputs. -/
def loose : Goal (layered D) (Audited G) := fun y _ => (fun l => ∃ p ∈ l, ¬ p) <$> (y.1.2.filter (·.t.Ok)).mapM fun x => (⟨x.t, x.h, 0, 0⟩ : Shown G).binds
/-- **The hashes bind.** -/
def Loose : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n M (v : Gains), G.Ok → v.Bounds marked (B.opened dec n) →
  Common.Sends marked (B.opened dec n) M → advOf loose (B.audited dec n) ≤ max 0 (v.search 1 (Sealed.own G M) (1 / 2 ^ 513))
end MoulinMajority.Sealed.Identify.Sure.Audit
