import Refine.MoulinSealedBound.Forks
import Refine.MoulinSealedBound.WitnessRun
/-! # More witnesses on forks

A run of the code forks within the count e = 1: alone, after the run that signs, and beside a forgery. The premises of the claim on a repeated draw are met in a world that an attacker
can reach. All rest on the degenerate run of `WitnessRun`: chosen tables, no corrupt party, more steps than the caps shown beside a key, and a signature that needs no signer.
No chance is bounded, and no control shows the count at 1 failing in a reached world. -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}

open MoulinMajority.ByteMove.Run (Tri)
/-- Some attacker can reach the world w from some end of the set-up. -/
def Reaches (N : Setting G V) (X : Tables) (w : World N) : Prop := ∃ y ∈ (fixed (table X) (onBytes N).setup).support, ∃ p : Prog (Call G V) Call.Reply Unit,
  ((), w) ∈ (lawWith (fun x w => .pure (World.move X x w)) p ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩).support
/-- The count at e = 0 is broken, and the count at e = 1 holds. No goal is reached, and the other signers may be idle. -/
def ForksOnce : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables), Suits N ∧ Refine.Moulin.Sized X.K ∧
  ∃ w, Reaches N X w ∧ w.broke = false ∧ (¬ Forked N.form w.log fun _ => 0) ∧ Forked N.form w.log fun _ => 1
/-- No signer has forked. An honest signer has two free places, a task starts at the first, and its next call carries an identifier and a step number. -/
def DrawRepeats : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables), Suits N ∧ Refine.Moulin.Sized X.K ∧
  ∃ w, Reaches N X w ∧ (Forked N.form w.log fun _ => 0) ∧ ∃ i p p' task period seed u d e y z t rid n, p' ≠ p ∧ (w.bench i).procs p = none ∧ (w.bench i).procs p' = none ∧
    opens N X i (w.store i) (w.bench i) p task period seed = some (u, d) ∧ d.procs p = some e ∧ feeds N X (w.store i) d p e y = some z ∧
    z.1.2 = some (t, rid, n) ∧ ¬ w.log.Corrupt i ∧ i ∈ t.signers \ G.corrupt ∧ task.length < 2 ^ 60 ∧
    Short (G := G) (V := Unit) (.inr (.feed p y)) ∧ Short (G := G) (V := Unit) (.inr (.feed p' y))
/-- A forgery is counted in a world with a fork inside the count at 1. The signature is that of the degenerate run and needs no signer. -/
def ForgedInside : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables) (f : Forgery (types G Unit)), Suits N ∧ Refine.Moulin.Sized X.K ∧
  ∃ w, Reaches N X w ∧ w.broke = false ∧ (¬ Forked N.form w.log fun _ => 0) ∧ (Forked N.form w.log fun _ => 1) ∧
    ∀ level, True ∈ (fixed (table X) (((model N.form).unapproved level f ⟨w.log, fun i => (w.store i, {}), ()⟩).via N.oracle)).support
/-- The run that ends in a signature has no fork. Two more steps at one signer, a start and a reply on a new process, fork against a step of that run, within the count at 1. -/
def SignedFork : Prop := System.Platform.numBits = 64 → ∃ (N : Setting Tri Unit) (X : Tables) (key : KeyInfo) (task : Bytes) (B W : _) (r : Request (types Tri Unit)),
  Suits N ∧ Refine.Moulin.Sized X.K ∧ ∃ y ∈ (fixed (table X) (onBytes N).setup).support,
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calls key task B W r) (⟨⟨y.1, []⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N)).support,
    (∀ n < 6, ∀ j, ∃ u, e.1.2.1.getD n 0 j = .octets u) ∧
    (∃ σ ∈ e.1.2.2, fixed (table X) (((model N.form).valid e.2.log 4 ⟨r.share, r.msg, σ⟩).via N.oracle) = .pure True) ∧ (Forked N.form e.2.log fun _ => 0) ∧
    ∃ i p task' period seed a, let w := (World.move X (.step i 0 (.inr (.feed p a))) (World.move X (.step i 0 (.inr (.open p task' period seed))) e.2).2).2
      w.broke = false ∧ (¬ Forked N.form w.log fun _ => 0) ∧ Forked N.form w.log fun _ => 1
end Refine.MoulinSealedBound
