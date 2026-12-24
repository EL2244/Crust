import Refine.MoulinSealedBound.Statement
import MoulinMajority.Live.Network
/-! # The sealed game on the code at 17 of 25

The premises of the bounds hold at the size of the benchmarks: one committee of 25 parties with T = 17, of which f = 8 are corrupt and sign, packed batches of 32
attempts on 5 slots, 2^59 steps and 2^128 calls. The set-up is the key generation of `MoulinMajority/Live/Faithful`, run until it ends well, at most r times, beside corrupt
parties that follow the protocol and add no wide mask. With random oracles it ends with a protected key that each honest party holds, but for a stated chance, and on such
a key the code of each honest party starts the packed batch, at each table, period and seed. The bound on forgery is evaluated at these counts.

Limits. The claim stops at the first message of the batch. The goal is that of `Statement`, within the budget on forks. With all 25 honest and 0.58 signatures an attempt, a signature takes about 2^8 steps (for a batch 18 at
a helper and 21 at a signer, and 7 at each signer for each attempt), so 2^59 steps are about 2^51 signatures. One run fails with chance at most 0.93, since the proved rate at which a fresh key passes its
tests is 1/13 (computed: 0.96). The figure is no margin: work is not counted, and with the reduction as written, which takes over 2^176 steps at 2^59 steps, the first
term is void from r = 14 to 25 by the order of evaluation, if no call is made. At 2^128 calls the scans of its lists take over 2^191 steps, which void this term for each
r. -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding)
open Refine.Moulin (Tables Rest)

/-- One committee of 25 with T = 17, whose 8 least parties are corrupt, and caps of r keys, 2^70 runs and 2^64 batches and attempts. -/
def sized (r : ℕ) : Setup := ⟨25, 2 ^ 70, r, 2 ^ 64, 0, 2 ^ 64, univ.filter (·.val < 8), fun _ => 0, fun j => j.val + 1, fun _ => 17, fun _ => .c32⟩
/-- What the corrupt parties hold after key generation, their shares among it. The attacker gets it. -/
abbrev Known (r : ℕ) := Live.FaithfulState (sized r)
/-- At most r runs of key generation. The parties keep the key of the run that ends well. -/
def making (r : ℕ) (z : Search (sized r)) : Sessions.Driver (sized r) (Known r) :=
  (Live.FaithfulState.keygenRuns (Live.oneSession 0 r 32 z [] ∅) (⟨0, by decide⟩ : Fin 25) r { left := 1 }).bind fun s => .ret (s, fun k => decide (k = s.key))
/-- All 25 parties prepare 32 attempts on 5 slots for the 17 least, among them the 8 corrupt ones. -/
def packed (r : ℕ) (key : KeyInfo) : Task (sized r) := .batch univ key ⟨32, 5, 17⟩
variable {r : ℕ} (N : Setting (sized r) (Known r))
/-- The key is protected at the threshold 17, and each honest party admits the packed batch under it. -/
def Kept (pub : (types (sized r) (Known r)).Pub) (store : Party (sized r) → Store (sized r)) (key : KeyInfo) : Prop :=
  key ∈ pub.1 ∧ (holding (sized r) (Known r) N.level pub.1 key).com.T = 17 ∧
  (model N.form).Protects ⟨pub, (sized r).corrupt.toList.map .corrupt⟩ true (holding (sized r) (Known r) N.level pub.1 key) ∧
  ∀ j ∉ (sized r).corrupt, Admits j (store j).1 (packed r key)
/-- The premises hold, the set-up fails with chance at most ε, the code starts, and the bound is r (1.07 (Y + 2^-383)^(511/512) + 2^-133) + 2^-190. -/
def AtSize (r : ℕ) (ε : ℝ) : Prop := System.Platform.numBits = 64 → ∀ z, ∃ (N : Setting (sized r) (Known r)) (n₀ M₀ S₀ : ℕ), N.driver = making r z ∧
  Suits N ∧ Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧
  (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law _)) (sized r).corrupt
    (fun _ g => pure (¬ ∃ key, Kept N g.log.pub (fun j => (g.state j).1) key)) (fun _ => pure ()) ≤ ε ∧
  (∀ X : Tables, Refine.Moulin.Sized X.K → ∀ y ∈ (fixed (table X) (onBytes N).setup).support, ∀ key, Kept N y.1 (fun j => (y.2.1 j).1) key →
    ∃ task, ∀ j ∉ (sized r).corrupt, ∀ period seed, ∃ u d, step N X j (y.2.1 j).1 {} (.inr (.open 0 task period seed)) = some ((.nonce u, none), d) ∧
      ∃ s x, d.procs 0 = some s ∧ s.t = packed r key ∧ s.stands = .batch x) ∧
  ∀ K rest (level : Fin 5) A (Y : ℝ), Refine.Moulin.Sized K → (∀ i, Law.Calls Call.isOra (A i) (2 ^ 128)) → Sends Call.isOra A (2 ^ 59) →
    (∀ κ < r, World.rom.nma65 true (forger _ κ ((unlayer N.form).run ((relay N _).run (lifted N A)))) ≤ Y) →
    chance N K rest ((model N.form).unapproved level) A ≤ r * (1.07 * (Y + 1 / 2 ^ 383) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) + 1 / 2 ^ 190
/-- With up to 2,048 runs of key generation, and with one run. -/
def AtSizeMany : Prop := AtSize 2048 (1 / 2 ^ 88)
def AtSizeOne : Prop := AtSize 1 0.93
end Refine.MoulinSealedBound
