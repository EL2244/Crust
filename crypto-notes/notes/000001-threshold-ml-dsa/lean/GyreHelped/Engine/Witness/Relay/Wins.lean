import GyreHelped.Engine.Witness.Relay.Key
import GyreHelped.Engine.Proof.Joins
import GyreHelped.Engine.Proof.Luck.Holds
import GyreHelped.Engine.Proof.Carry.Final
import GyreHelped.Engine.Proof.Carry.Counts
/-! # The engine's game is won far above luck

The forger `relayForger` relays one key generation, reading only the parties' replies and running the protocol for its corrupt
parties, and then searches for a signature under the key that opened, on the empty formatted message. With any corrupt parties that
the rules allow and any coins of theirs, room for all processes (`M + N ≤ procs`) and a lock field of degree `d ≤ 32`, it wins with
chance at least `99/100` when a run may count, with at most 21 calls of the coin hash and one key generation, where the term for luck is below
`2^-300` (`relay_wins`). So key generations of the engine end and count. The search is free here, since a program may compute any
function.

Against this forger the simulator of `Realizes` wins the bare layer with chance at least `98/100`, if also `ℓ · d ≤ 3124` and one run
counts (`relay_bare`). This tests how the simulator plants the bare layer's key, and nothing else: the forger asks for no batch,
hand-off, take, round or value of `G`. It tests the planting only at a hash under which the verdict reads the key: `Relay.Plant` shows a
simulator with no planting lose at one such hash, and `Relay.Forges` tests the other moves. The premises hold for the design's lock field at 3 of 5 holders that
are their own helpers, two of them corrupt (`badA`), and at 2 of 3 holders with five helpers apart, one holder and one helper corrupt
(`badB`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common

variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)

/-- **The game is won far above luck**, with any corrupt parties that the rules allow, room for all processes, `d ≤ 32` and at least one
run that may count. -/
theorem relay_wins (hp : p.Ok) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (w : Own p L) (r : Run p) {count : ℕ} (h1 : 1 ≤ count)
    (n : ℕ) : WinsRelayed H E sl w r count n :=
  ⟨relayForger_bounded coins_key r, relay_wins_of hp (key_relays H E sl w hp hM hd r) coins_key h1 n, luck_small hp⟩

/-- **The simulator of `Realizes` plants the key.** Against the forger that relays one key generation it wins the bare layer with chance
at least `98/100`, with room for all processes, `d ≤ 32` and `ℓ · d ≤ 3124`. -/
theorem relay_bare (hp : p.Ok) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (hl : L.ℓ * sl.d ≤ 3124) (w : Own p L) (r : Run p) (n : ℕ) :
    WinsBare H E sl w r n := by
  obtain ⟨h1, h2, h3⟩ := relay_wins H E sl hp hM hd w r le_rfl n
  have h := (realizes_of Luck.luckBound_holds perRun_holds counts p L sl H E _ 1 n 21 0 0 1 hp hl h1).1
  rw [Finset.sum_range_one] at h
  have : (1 : ℝ) / 2 ^ 300 ≤ 1 / 100 := by
    gcongr
    exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 7 ≤ 300 by norm_num))
  unfold WinsBare
  linarith

/-! ## Two setups with corrupt parties -/

/-- Setting A at 3 of 5: the five holders are their own helpers, with one lane, and parties 0 and 3 are corrupt. -/
def badA : Setup := { setupA with Ch := ({0, 3} : Finset (Fin 5)), Cs := ({0, 3} : Finset (Fin 5)) }
/-- Setting B at 2 of 3 holders, with five helpers apart, two lanes and one level of two lanes; helper 1 and holder 0 are corrupt. -/
def badB : Setup := { setupB with Ch := ({1} : Finset (Fin 5)), Cs := ({0} : Finset (Fin 3)) }
theorem badA_ok : badA.Ok := by
  refine ⟨setupA_ok.1, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun _ => ⟨rfl, rfl, fun j i h => ?_⟩, le_rfl⟩
  obtain rfl : j = i := Fin.ext h
  rfl
theorem badB_ok : badB.Ok :=
  ⟨setupB_ok.1, by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => (by cases h), le_rfl⟩

/-- **The game is won far above luck at 3 of 5**, two of them corrupt, with the design's lock field. -/
theorem relay_wins_A (w : Own badA GyreHelped.Witness.designLock) (n : ℕ) : WinsRelayed H E Key.designSlots w (0 : Fin 1) 1 n :=
  relay_wins H E Key.designSlots badA_ok (by decide) (by decide) w _ le_rfl n
/-- **The same with helpers apart**, one helper and one holder corrupt. -/
theorem relay_wins_B (w : Own badB GyreHelped.Witness.designLock) (n : ℕ) : WinsRelayed H E Key.designSlots w (0 : Fin 1) 1 n :=
  relay_wins H E Key.designSlots badB_ok (by decide) (by decide) w _ le_rfl n
/-- **The simulator plants the key at 3 of 5**, two of them corrupt, with the design's lock field. -/
theorem relay_bare_A (w : Own badA GyreHelped.Witness.designLock) (n : ℕ) : WinsBare H E Key.designSlots w (0 : Fin 1) n :=
  relay_bare H E Key.designSlots badA_ok (by decide) (by decide) (by decide) w _ n
/-- **The same with helpers apart**, one helper and one holder corrupt. -/
theorem relay_bare_B (w : Own badB GyreHelped.Witness.designLock) (n : ℕ) : WinsBare H E Key.designSlots w (0 : Fin 1) n :=
  relay_bare H E Key.designSlots badB_ok (by decide) (by decide) (by decide) w _ n

/-- Five helpers apart with `h = 1`, two lanes and one level of three lanes. -/
def tight : Setup := { setupB with levels := [3] }
/-- **A limit of the claims on signing.** This setup meets the rules, and no set of senders meets the first rule of a request at its
level, so no hand-off can happen in it. -/
theorem tight_void : tight.Ok ∧ ∀ level ∈ tight.levels, ∀ senders : Finset (Fin tight.M),
    ¬ tight.D₀ + tight.h + level - 1 < senders.card := by
  refine ⟨⟨setupB_ok.1, by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => (by cases h), le_rfl⟩,
    fun level hl senders => ?_⟩
  have h1 : level = 3 := by simpa [tight] using hl
  have h2 : senders.card ≤ 5 := (by simpa using Finset.card_le_univ senders : senders.card ≤ tight.M)
  have h3 : tight.D₀ + tight.h = 3 := by decide
  omega
end GyreHelped.Engine.Witness
