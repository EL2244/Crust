import Refine.MoulinHelpedSealed.Statement
/-! # Forked signers on the code of helped Moulin

The four bounds speak of `chance`, where each session of all keys keeps an honest signer whose steps lie on one line (`Good` and `Budget` in `OnBytes/Process`). This file bounds
`chanceForked` by `chance`, and shows that `chanceFew` equals it, so each bound holds for both by one step. A signer forks if two of its steps carry one identifier and one step number (`Forked` in
`OnBytes/Claims`). A copy can do this, and so can a new process on a repeated draw, if both take a step under one identifier, the first reply included.

Limits. A signer's copy forks also if it only replays the same bytes or, once the first reply has passed, only drops. Refused calls, drops before the first reply and helpers are not counted.
The count e reads the bound f and not the real number of corrupt signers, so at f = T - 1 it leaves e = 0. The count of `chanceFew` reads that number: it is the budget itself, in other words.
One session outside a count leaves it for all keys. No claim bounds how often forks occur, and no control shows a loss from a fork of all honest signers. The run with a fork is the degenerate one of `WitnessRun`, at T = 2 and f = 1 with no corrupt party. The count admits a fork from T = 3 on, where it is met with no key alone, so no run forks
inside the count e. -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Finset Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinHelped.Sessions (types holding)
open Refine.Helped (Tables)

/-- The chance of a break, or of the goal where in each session the corrupt signers and the honest signers whose steps fork are together fewer than T. -/
def chanceFew {G : Setup} {V α : Type} (N : Setting G V) (K : Kem) (r : Refine.Helped.Rest) (win : Goal (layered N.form) α) (A : Adversary G V α) : ℝ :=
  Refine.Helped.upper fun d => playWith N (tablesOf K r d) (FewForks N.form) win A True
/-- Where f + e is below the threshold of each committee, each goal is reached with at most e forked signers in each session no more often than within the budget. This holds at
e = T - 1 - f. With few forks beside the corrupt signers, each goal has the chance that it has within the budget. -/
def ForksWithin : Prop := ∀ (G : Setup) (V α : Type) (N : Setting G V) K r (win : Goal (layered N.form) α) A, Suits N → Refine.Helped.Sized K →
  (∀ e : ℕ → ℕ, (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) → chanceForked N K r e win A ≤ chance N K r win A) ∧
  chanceForked N K r (fun ρ => G.threshold ρ - 1 - G.f ρ) win A ≤ chance N K r win A ∧ chanceFew N K r win A = chance N K r win A
/-- The premise is met at e = 0 beside a protected key, f = T - 1 corrupt parties and room for 2^59 steps, where it admits no fork. A forgery with no call has a chance above 0 at each e and level, and with few forks. -/
def ForksMet : Prop := System.Platform.numBits = 64 →
  (∃ (G : Setup) (N : Setting G Unit) (X : Tables) (n₀ M₀ S₀ : ℕ), Suits N ∧ Refine.Helped.Sized X.K ∧ Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧
    (∀ ρ, (G.members ρ).Nonempty → G.f ρ + 0 < G.threshold ρ) ∧ G.f N.home + 1 = G.threshold N.home ∧ 0 < G.f N.home ∧ #(G.members N.home ∩ G.corrupt) = G.f N.home ∧
    ∃ y ∈ (fixed (table X) (onBytes N).setup).support, ∃ key ∈ y.1.1,
      (model N.form).Protects ⟨y.1, G.corrupt.toList.map .corrupt⟩ true (holding G Unit N.level y.1.1 key)) ∧
  ∃ (G : Setup) (N : Setting G Unit) (K : Kem) (f : Forgery (types G Unit)), Suits N ∧ Refine.Helped.Sized K ∧
    ∀ e r level, 0 < chanceForked N K r e ((model N.form).unapproved level) (fun _ => pure f) ∧ 0 < chanceFew N K r ((model N.form).unapproved level) fun _ => pure f
/-- The premise is met at e = 1 beside a corrupt party and room for 2^59 steps. No key is claimed. -/
def CountMet : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (n₀ M₀ S₀ : ℕ), Suits N ∧ Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧
  (G.members N.home ∩ G.corrupt).Nonempty ∧ ∀ ρ, (G.members ρ).Nonempty → G.f ρ + 1 < G.threshold ρ
/-- An honest signer makes a call that carries an identifier and a step number. A copy that replays it breaks the count at e = 0, and so does a later process on the same task, period and seed. -/
def ReplayForks : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (X : Tables) (i : Party G) p p', p' ≠ p →
  (∀ (w : World N) run e y z t rid n, (w.bench i).procs p = some e → (w.bench i).procs p' = none → feeds N X i (w.store i) (w.bench i) p e y = some z →
    z.1.2 = some (t, rid, n) → ¬ w.log.Corrupt i → i ∈ t.signers \ G.corrupt → Short (G := G) (V := V) (.inr (.feed p y)) → Short (G := G) (V := V) (.inr (.feed p' y)) →
    let move (b : Bid) (w : World N) := (World.move X (.step i run (.inr b)) w).2
    ¬ Forked N.form (move (.feed p' y) (move (.feed p y) (move (.copy p p') w))).log fun _ => 0) ∧
  ∀ (w : World N) run task period seed u d₁ e y z t rid n, (w.bench i).procs p = none → (w.bench i).procs p' = none →
    opens N X i (w.store i) (w.bench i) p task period seed = some (u, d₁) → d₁.procs p = some e → feeds N X i (w.store i) d₁ p e y = some z →
    z.1.2 = some (t, rid, n) → ¬ w.log.Corrupt i → i ∈ t.signers \ G.corrupt → task.length < 2 ^ 60 → Short (G := G) (V := V) (.inr (.feed p y)) → Short (G := G) (V := V) (.inr (.feed p' y)) →
    let move (b : Bid) (w : World N) := (World.move X (.step i run (.inr b)) w).2
    ¬ Forked N.form (move (.feed p' y) (move (.open p' task period seed) (move (.feed p y) (move (.open p task period seed) w)))).log fun _ => 0
/-- After a set-up that suits the code, some attacker ends in a world where each call has returned and the count at e = 0 is broken. -/
def WholeFork : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables), Suits N ∧ Refine.Helped.Sized X.K ∧
  ∃ y ∈ (fixed (table X) (onBytes N).setup).support, ∃ (p : Prog (Call G Unit) Call.Reply Unit) (w : World N),
    ((), w) ∈ (lawWith (fun x w => .pure (World.move X x w)) p ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩).support ∧
    w.broke = false ∧ ¬ Forked N.form w.log fun _ => 0
end Refine.MoulinHelpedSealed
