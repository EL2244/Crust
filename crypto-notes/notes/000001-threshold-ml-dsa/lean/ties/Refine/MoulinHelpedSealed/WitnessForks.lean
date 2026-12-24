import Refine.MoulinHelpedSealed.Forks
import Refine.MoulinHelpedSealed.WitnessRun
/-! # More witnesses on forks

One of two signers forks on the code, so the forks are few and the budget holds: alone, after the run that signs, and beside a forgery. At T = 2 and f = 1 this lies outside the count by committee, which leaves e = 0,
so no run forks inside that count. The premises of the claim on a repeated draw are met in a world that an attacker can reach. All rest on the degenerate run of `WitnessRun`: chosen tables, no corrupt party,
and a signature that needs no signer. Its setting leaves room for 2^59 steps. `Reaches` does not count the steps of the attacker, which are four at most in the proofs. No chance is bounded, and no control
shows the budget failing in a reached world. -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}

open MoulinHelped.ByteMove.Two (Tri)
/-- Some attacker can reach the world w from some end of the set-up. -/
def Reaches (N : Setting G V) (X : Tables) (w : World N) : Prop := ∃ y ∈ (fixed (table X) (onBytes N).setup).support, ∃ p : Prog (Call G V) Call.Reply Unit,
  ((), w) ∈ (lawWith (fun x w => .pure (World.move X x w)) p ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩).support
/-- The count at e = 0 is broken, the count at e = 1 holds, and the forks are few. No goal is reached, and the other signers may be idle. -/
def ForksOnce : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables), Suits N ∧ Refine.Helped.Sized X.K ∧
  Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ ∃ w, Reaches N X w ∧ w.broke = false ∧ (¬ Forked N.form w.log fun _ => 0) ∧ (Forked N.form w.log fun _ => 1) ∧ FewForks N.form w.log
/-- No signer has forked. An honest signer has two free places, a task starts at the first, and its next call carries an identifier and a step number. -/
def DrawRepeats : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables), Suits N ∧ Refine.Helped.Sized X.K ∧
  ∃ w, Reaches N X w ∧ (Forked N.form w.log fun _ => 0) ∧ ∃ i p p' task period seed u d e y z t rid n, p' ≠ p ∧ (w.bench i).procs p = none ∧ (w.bench i).procs p' = none ∧
    opens N X i (w.store i) (w.bench i) p task period seed = some (u, d) ∧ d.procs p = some e ∧ feeds N X i (w.store i) d p e y = some z ∧
    z.1.2 = some (t, rid, n) ∧ ¬ w.log.Corrupt i ∧ i ∈ t.signers \ G.corrupt ∧ task.length < 2 ^ 60 ∧
    Short (G := G) (V := Unit) (.inr (.feed p y)) ∧ Short (G := G) (V := Unit) (.inr (.feed p' y))
/-- A forgery is counted in a world with one fork, where the forks are few. The signature is that of the degenerate run and needs no signer. -/
def ForgedInside : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables) (f : Forgery (types G Unit)), Suits N ∧ Refine.Helped.Sized X.K ∧
  Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ ∃ w, Reaches N X w ∧ w.broke = false ∧ (¬ Forked N.form w.log fun _ => 0) ∧ (Forked N.form w.log fun _ => 1) ∧ FewForks N.form w.log ∧
    ∀ level, True ∈ (fixed (table X) (((model N.form).unapproved level f ⟨w.log, fun i => (w.store i, {}), ()⟩).via N.oracle)).support
/-- The run that ends in a signature has no fork. Two more steps at one signer, a start and a reply on a new process, fork against a step of that run, and the forks are few. -/
def SignedFork : Prop := System.Platform.numBits = 64 → ∃ (N : Setting Tri Unit) (X : Tables) (key : KeyInfo) (task : Bytes) (B W : _) (r : Request (types Tri Unit)),
  Suits N ∧ Refine.Helped.Sized X.K ∧ Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ ∃ y ∈ (fixed (table X) (onBytes N).setup).support,
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calls key task B W r) (⟨⟨y.1, []⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N)).support,
    Worded key B W e.1.1 e.1.2.1 ∧ key ∈ e.2.log.pub.1 ∧ r.share = holding Tri Unit N.level e.2.log.pub.1 key ∧
    (∃ σ ∈ e.1.2.2, fixed (table X) (((model N.form).valid e.2.log 4 ⟨r.share, r.msg, σ⟩).via N.oracle) = .pure True) ∧ (Forked N.form e.2.log fun _ => 0) ∧
    ∃ i p task' period seed a, let w := (World.move X (.step i 0 (.inr (.feed p a))) (World.move X (.step i 0 (.inr (.open p task' period seed))) e.2).2).2
      w.broke = false ∧ (¬ Forked N.form w.log fun _ => 0) ∧ (Forked N.form w.log fun _ => 1) ∧ FewForks N.form w.log
end Refine.MoulinHelpedSealed
