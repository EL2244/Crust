import Seed.Proof.Lock
import Seed.Proof.Hidden
import Common.Tools.Calls
/-! # The lock's bound in the adversary's own counts of calls, and that its challenge is answered -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup
open Classical Common Seed.Keys
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop)


/-- A keyed row with its dealing, whose tail was not shown and which is safe, can be named first. -/
theorem name_taken (σ : p.LockState K Lb) (s : S) (v : V) (hn : σ.named = none) (hk : keyed v)
    (hd : σ.game.deal s ≠ none) (ht : (s, v) ∉ σ.game.tails) (h1 : σ.game.seedTests = ∅) (h2 : σ.game.tailTests = ∅)
    (hs : Safe σ.game s v true) : (lockStep keyed (.name s v : p.LockCall K Lb C) σ).named = some (s, v) := by
  have hm : move σ.game (.testTail s v) = { σ.game with tailTests := {(s, v)} } := by simp [move, hd, ht, h2]
  have : step σ.game Safe (.testTail s v) = { σ.game with tailTests := {(s, v)} } := by
    rw [step, hm, if_pos]
    refine ⟨by simp [h1], fun y hy => ?_⟩
    rw [Finset.mem_singleton.1 hy]
    exact hs
  simp [lockStep, hn, hk, this]
/-- Once a row with a key is named, the first challenge is answered. -/
theorem challenge_answered (d : p.LockDraws K Y Lb C) (σ : p.LockState K Lb) (s : S) (v : V) (l : Lb)
    (M₀ M₁ : Timelock.Word) (hn : σ.named = some (s, v)) (hh : σ.held = none) (hk : (secret (d.2.1 s v).1).isSome) :
    (lockReply k keyed d { lockStep keyed (.seal (.challenge l M₀ M₁) : p.LockCall K Lb C) σ with held := σ.held }
      (.seal (.challenge l M₀ M₁))).isSome := by
  simp [lockReply, lockStep, hn, hh, Timelock.answer, hk]

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb]

theorem toGame_calls (o : p.Call K → Bool) (h1 : ∀ s v, o (.tail s v) = false) (h2 : ∀ s v, o (.testTail s v) = false)
    {𝒜 : p.LockAdversary K Y Lb C} {n : ℕ} (hn : 𝒜.Calls (onGame o) n) : (toGame k keyed 𝒜).Calls o n := by
  unfold toGame
  refine Prog.Calls.sample_bind fun e => Prog.Calls.bind_le (Prog.Calls.serve (k := 1) (fun x st => ?_) hn _)
    (fun _ => Prog.Calls.pure _ 0) (by omega)
  rw [one_mul]
  cases x with
  | game y => cases y <;> first | exact (Prog.Calls.call _).map | exact Prog.Calls.pure _ _
  | keys s v =>
    exact Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.call_zero (h1 s v) _).map)
  | name s v => exact Prog.Calls.ite (Prog.Calls.call_zero (h2 s v) _).map (Prog.Calls.pure _ _)
  | «seal» u =>
    obtain ⟨n, -⟩ := st
    cases n <;> exact Prog.Calls.pure _ _

theorem toTimelock_calls (o : Timelock.Call Lb C → Bool) (h1 : o .start = false)
    {𝒜 : p.LockAdversary K Y Lb C} {n : ℕ} (hn : 𝒜.Calls (onTimelock o) n) : (toTimelock k keyed 𝒜).Calls o n := by
  unfold toTimelock
  refine Prog.Calls.sample_bind fun e => Prog.Calls.bind_le (Prog.Calls.serve (k := 1) (fun x st => ?_) hn _)
    (fun _ => Prog.Calls.pure _ 0) (by omega)
  rw [one_mul]
  cases x with
  | game y => exact Prog.Calls.pure _ _
  | keys s v => exact Prog.Calls.ite (Prog.Calls.call_zero h1 _).map (Prog.Calls.pure _ _)
  | name s v => exact Prog.Calls.pure _ _
  | «seal» u =>
    refine Prog.Calls.map (Prog.Calls.ite (Prog.Calls.call _) ?_)
    cases u <;> first | exact Prog.Calls.call _ | exact Prog.Calls.pure _ _

/-- The timelock end to end. n bounds the calls of H(key; ·) and H(pad; ·), m those of H(seed; ·), r the verdicts, and h
the calls of H(tag; ·), H(mask; ·) and H(reject; ·) with the verdicts. -/
theorem lock_bound {N : ℕ} {ε : ℝ} (hp : p.Ok N ε) (ht : ∀ v, keyed v → 205 ≤ p.t v) (hseal : Timelock.Hidden (Lb := Lb) k)
    (𝒜 : p.LockAdversary K Y Lb C) (n m h r : ℕ)
    (hn : 𝒜.Calls (onGame (· matches .hashKey .. | .hashPad ..)) n) (hm : 𝒜.Calls (onGame (· matches .hashSeed ..)) m)
    (hh : 𝒜.Calls (onTimelock (· matches .tag _ | .mask _ | .reject _ | .verdict ..)) h)
    (hr : 𝒜.Calls (onTimelock (· matches .verdict ..)) r) :
    let ℬ := toTimelock k keyed 𝒜
    |lockWin k keyed 𝒜 - 1 / 2| ≤ (n + Fintype.card S * N ^ 2) / Fintype.card K + m / Fintype.card Zp ^ p.a +
      (1 / 2 ^ 261 + |Timelock.cca k (Timelock.toCca k ℬ) true - Timelock.cca k (Timelock.toCca k ℬ) false| +
        |Timelock.cca k (Timelock.toFind k ℬ) true - Timelock.cca k (Timelock.toFind k ℬ) false| + Timelock.advG k ℬ + Timelock.advPrf k ℬ +
        Timelock.fails k + Timelock.failsStock k + 2 * (r + h) / 2 ^ 256) := by
  have a1 := toGame_calls k keyed _ (fun _ _ => rfl) (fun _ _ => rfl) hn
  have a2 := toGame_calls k keyed _ (fun _ _ => rfl) (fun _ _ => rfl) hm
  have a3 := toTimelock_calls k keyed _ rfl hh
  have a4 := toTimelock_calls k keyed _ rfl hr
  exact (lockClaim k keyed ht 𝒜).trans (add_le_add
    (hidden hp _ n m (a1.of_le fun x => by cases x <;> exact id) (a2.of_le fun x => by cases x <;> exact id))
    (hseal _ h r (a3.of_le fun x => by cases x <;> exact id) (a4.of_le fun x => by cases x <;> exact id)))
end Seed.Setup
