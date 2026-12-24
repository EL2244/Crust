import Refine.MoulinSealedBound.Statement
/-! # Forked signers on the code

The four bounds speak of `chance`, where each session of all keys keeps an honest signer whose steps lie on one line (`Good` and `Budget` in `OnBytes/Process`). This file bounds
`chanceForked` by `chance`, so each bound holds for it by one step. A signer forks if two of its steps carry one identifier and one step number (`Forked` in
`OnBytes/Claims`). A copy can do this, and so can a new process on a repeated draw, if both take a step under one identifier, the first reply included.

Limits. A signer's copy forks also if it only replays the same bytes or, once the first reply has passed, only drops. Refused calls, drops before the first reply and helpers of a packed batch are not counted.
The number f stays (T - 1)/2 whatever the real count of corrupt parties is, so the premise on e says e ≤ T/2 rounded down, costs nothing up to there, and no control shows the need for it. One session with
more than e forked signers leaves the count for all keys. The count covers no run that the budget does not cover, and it ignores signers beyond T. No claim bounds how often forks occur. The run with
a fork is the degenerate one of `WitnessRun`, with no corrupt party and outside the caps. No fork fits the caps that are shown beside a key. -/
noncomputable section
namespace Refine.MoulinSealedBound
open Finset Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinMajority.Sessions (types holding)
open Refine.Moulin (Tables)

/-- Where f + e is below the threshold of each committee, each goal is reached with at most e forked signers in each session no more often than within the budget. This holds at e = T/2. -/
def ForksWithin : Prop := ∀ (G : Setup) (V α : Type) (N : Setting G V) K r (win : Goal (layered N.form) α) A, Suits N → Refine.Moulin.Sized K →
  (∀ e : ℕ → ℕ, (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) → chanceForked N K r e win A ≤ chance N K r win A) ∧
  chanceForked N K r (G.threshold · / 2) win A ≤ chance N K r win A
/-- The premise is met at e = T/2 beside a protected key, f corrupt parties and room for one step. In another set-up a forgery with no call has a chance above 0 at each e and level. -/
def ForksMet : Prop := System.Platform.numBits = 64 →
  (∃ (G : Setup) (N : Setting G Unit) (X : Tables) (n₀ M₀ S₀ : ℕ), Suits N ∧ Refine.Moulin.Sized X.K ∧ Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 1) 1 ∧
    (∀ ρ, (G.members ρ).Nonempty → G.f ρ + G.threshold ρ / 2 < G.threshold ρ) ∧ 0 < G.f N.home ∧ #(G.members N.home ∩ G.corrupt) = G.f N.home ∧
    ∃ y ∈ (fixed (table X) (onBytes N).setup).support, ∃ key ∈ y.1.1,
      (model N.form).Protects ⟨y.1, G.corrupt.toList.map .corrupt⟩ true (holding G Unit N.level y.1.1 key)) ∧
  ∃ (G : Setup) (N : Setting G Unit) (K : Kem) (f : Forgery (types G Unit)), Suits N ∧ Refine.Moulin.Sized K ∧
    ∀ e r level, 0 < chanceForked N K r e ((model N.form).unapproved level) fun _ => pure f
/-- An honest signer makes a call that carries an identifier and a step number. A copy that replays it breaks the count at e = 0, and so does a later process on the same task, period and seed. -/
def ReplayForks : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (X : Tables) (i : Party G) p p', p' ≠ p →
  (∀ (w : World N) run e y z t rid n, (w.bench i).procs p = some e → (w.bench i).procs p' = none → feeds N X (w.store i) (w.bench i) p e y = some z →
    z.1.2 = some (t, rid, n) → ¬ w.log.Corrupt i → i ∈ t.signers \ G.corrupt → Short (G := G) (V := V) (.inr (.feed p y)) → Short (G := G) (V := V) (.inr (.feed p' y)) →
    let move (b : Bid) (w : World N) := (World.move X (.step i run (.inr b)) w).2
    ¬ Forked N.form (move (.feed p' y) (move (.feed p y) (move (.copy p p') w))).log fun _ => 0) ∧
  ∀ (w : World N) run task period seed u d₁ e y z t rid n, (w.bench i).procs p = none → (w.bench i).procs p' = none →
    opens N X i (w.store i) (w.bench i) p task period seed = some (u, d₁) → d₁.procs p = some e → feeds N X (w.store i) d₁ p e y = some z →
    z.1.2 = some (t, rid, n) → ¬ w.log.Corrupt i → i ∈ t.signers \ G.corrupt → task.length < 2 ^ 60 → Short (G := G) (V := V) (.inr (.feed p y)) → Short (G := G) (V := V) (.inr (.feed p' y)) →
    let move (b : Bid) (w : World N) := (World.move X (.step i run (.inr b)) w).2
    ¬ Forked N.form (move (.feed p' y) (move (.open p' task period seed) (move (.feed p y) (move (.open p task period seed) w)))).log fun _ => 0
/-- After a set-up that suits the code, some attacker ends in a world where each call has returned and the count at e = 0 is broken. -/
def WholeFork : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables), Suits N ∧ Refine.Moulin.Sized X.K ∧
  ∃ y ∈ (fixed (table X) (onBytes N).setup).support, ∃ (p : Prog (Call G Unit) Call.Reply Unit) (w : World N),
    ((), w) ∈ (lawWith (fun x w => .pure (World.move X x w)) p ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩).support ∧
    w.broke = false ∧ ¬ Forked N.form w.log fun _ => 0
end Refine.MoulinSealedBound
