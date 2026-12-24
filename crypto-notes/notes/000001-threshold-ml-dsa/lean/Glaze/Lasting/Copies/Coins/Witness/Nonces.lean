import Glaze.Lasting.Copies.Coins.Proof.Game

/-! # Two answers on one nonce, at nine honest parties and coins of 64 bytes

A small core draws a nonce at its start and answers one message `e` with the nonce plus `e` times the key. Answers on the
messages 1 and 2 that differ by the key count as a forgery on the message 99. The core is no secure scheme: it answers over the
natural numbers, so one answer on the message `2^512` shows its key. Each chance below is that of one pattern in one play, and no
witness gives a core on which the plain side of the win is small for all adversaries. -/

set_option exponentiation.threshold 600
set_option maxRecDepth 20000

noncomputable section

namespace Glaze.Lasting.Copies.Coins.Witness

open MeasureTheory

/-- Coins of 64 bytes. -/
abbrev Bytes : Type := Fin (2 ^ 512)

/-- The uniform distribution on them. -/
def uniform : Measure Bytes := (PMF.uniformOfFintype Bytes).toMeasure

instance : IsProbabilityMeasure uniform := PMF.toMeasure.isProbabilityMeasure _

/-- A pool of 17 signers on the dealt store. -/
def pool : Task := ⟨some (0, Finset.range 17), 0⟩

/-- Nine honest parties on the small core with the key 12345, and a list of moves at party 3. All bytes `r` are zero. -/
def parties (moves : List Move) : Parties (Fin 9) ℕ Unit Bytes where
  σ _ := ⟨2 ^ 10, true, fun _ _ => .other⟩
  κ _ := ⟨fun _ _ _ => 0, fun m x r => if x = 0 then (⟨∅, 0, true⟩, r.val) else (⟨∅, m + x * 12345, false⟩, m), fun _ => ()⟩
  dealt _ := some ()
  A vs := (3, moves.getD vs.length (.close 0))

/-- The answers that the views show, newest first. -/
def answers (vs : List (Fin 9 × View)) : List ℕ :=
  vs.filterMap fun v => match v.2.2 with | .showed _ 1 o => some o.reply | _ => none

/-- Two answers differ by the key. -/
def Leaks (vs : List (Fin 9 × View)) : Prop := ∃ a, answers vs = [a + 12345, a]

/-- The left side of `WinAt`. -/
def Wins (vs : List (Fin 9 × View)) : Prop :=
  ∃ μ, (μ = 99 ∧ Leaks vs) ∧ ∀ v ∈ vs, ∀ h ∈ v.2.1.log.entries, ∀ y ∈ h.calls, ¬ y.1 = μ

/-- Two starts on equal bytes, and one answer in each. -/
def twoStarts : List Move :=
  [.start pool 0, .start pool 0, .step 0, .step 0, .step 1, .step 1, .take 0 [1], .take 1 [2], .step 0, .step 0, .step 1, .step 1]

/-- One start, a copy, and a request for an answer at each process. -/
def twoTakes : List Move :=
  [.start pool 0, .step 0, .step 0, .copy 0, .take 0 [1], .take 1 [2], .step 0, .step 0, .step 1, .step 1]

theorem starts_answers (coins : Fin 9 → Hist → ℕ → Bytes) : answers ((parties twoStarts).logged rules coins 12).2 =
    [(coins 3 ⟨2, pool, 0, []⟩ 0).val + 2 * 12345, (coins 3 ⟨1, pool, 0, []⟩ 0).val + 1 * 12345] := by
  simp [answers, Parties.logged, plays, twoStarts, parties, real, move, advance, State.starts, State.first, pool, Log.passes, Log.admits, Proc.idle, Hist.calls, callsOf,
    Shape.place, Shape.act, Code.local]

theorem starts_parts (coins : Fin 9 → Hist → ℕ → Bytes) :
    (((parties twoStarts).logged rules coins 12).2.all fun v => v.2.1.log.entries.all fun h => h.calls.all fun y => y.1 ≠ 99) = true := by
  simp [Parties.logged, plays, twoStarts, State.outside, parties, real, move, advance, State.starts, State.first, pool, Log.passes, Log.admits, Proc.idle, Hist.calls, callsOf,
    Shape.place, Shape.act, Code.local]

theorem starts_wins (coins : Fin 9 → Hist → ℕ → Bytes) :
    Wins ((parties twoStarts).logged rules coins 12).2 ↔ coins 3 ⟨1, pool, 0, []⟩ 0 = coins 3 ⟨2, pool, 0, []⟩ 0 := by
  have := starts_parts coins
  simp only [List.all_eq_true, decide_eq_true_eq] at this
  simp only [Wins, Leaks, starts_answers, List.cons.injEq, and_true, Fin.ext_iff]
  exact ⟨fun ⟨_, ⟨_, a, h1, h2⟩, _⟩ => by omega, fun h => ⟨99, ⟨rfl, _, by omega, rfl⟩, this⟩⟩

theorem two_cells {ι : Type} {a b : ι} (h : a ≠ b) : chance uniform (fun T : ι → Bytes => T a = T b) = 1 / 2 ^ 512 := by
  have one : ∀ x : Bytes, uniform {x} = 1 / 2 ^ 512 := fun x => by
    rw [uniform, PMF.toMeasure_apply_singleton _ _ (.singleton x), PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, one_div]
  have := Reads.chance_eq uniform id (fun p : Prop => p) (P := fun _ _ => True) (.read a fun x => .read b fun y => .ret (x = y))
    ⟨Finset.notMem_empty _, fun _ => ⟨by simpa using h.symm, fun _ => trivial⟩⟩
  refine this.trans ?_
  simp only [Reads.law, one, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, one_div,
    ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]

/-- Under all rules, two starts of one party on equal bytes give the forgery with chance `2^-512`, that of two equal nonces. -/
theorem equal_bytes : chance uniform (fun T => Wins ((parties twoStarts).logged rules (table T) 12).2) = 1 / 2 ^ 512 := by
  simp only [starts_wins]
  exact two_cells (by simp)

/-- If the cells do not read the count, the same play gives the forgery with chance 1. -/
theorem count_needed :
    chance uniform (fun T : ℕ × ℕ → Bytes => Wins ((parties twoStarts).logged rules (fun _ h n => T (h.bytes, n)) 12).2) = 1 := by
  simp [starts_wins, chance]

/-- The same core, with one start and one answer at each of the parties 3 and 4. -/
def two : Parties (Fin 9) ℕ Unit Bytes :=
  { parties [] with
    A := fun vs => [(3, .start pool 0), (4, .start pool 0), (3, .step 0), (3, .step 0), (4, .step 0), (4, .step 0), (3, .take 0 [1]),
      (4, .take 0 [2]), (3, .step 0), (3, .step 0), (4, .step 0), (4, .step 0)].getD vs.length (0, .close 0) }

theorem two_leaks (coins : Fin 9 → Hist → ℕ → Bytes) :
    Leaks (two.logged rules coins 12).2 ↔ coins 3 ⟨1, pool, 0, []⟩ 0 = coins 4 ⟨1, pool, 0, []⟩ 0 := by
  have : answers (two.logged rules coins 12).2 =
      [(coins 4 ⟨1, pool, 0, []⟩ 0).val + 2 * 12345, (coins 3 ⟨1, pool, 0, []⟩ 0).val + 1 * 12345] := by
    simp [answers, Parties.logged, plays, two, real, Code.local, parties, move, advance, State.starts, State.first, pool, Log.passes, Log.admits, Proc.idle, Hist.calls, callsOf,
    Shape.place, Shape.act]
  simp only [Leaks, this, List.cons.injEq, and_true, Fin.ext_iff]
  exact ⟨fun ⟨a, h1, h2⟩ => by omega, fun h => ⟨_, by omega, rfl⟩⟩

/-- Under all rules the reduction delivers the first part of the start and the request for an answer to each of the parties 3 and 4. -/
theorem two_delivered (coins : Fin 9 → Hist → ℕ → Bytes) :
    (two.delivered rules coins 12).filterMap (fun x => match x.2 with | .step y => some (x.1, y.1) | _ => none) =
      [(4, 2), (3, 1), (4, 0), (3, 0)] := by
  simp [two, Parties.delivered, Parties.reduced, plays, ideal, asks, moment, frees, repeats, Plain.move, Plain.shown, parties, move,
    advance, State.starts, State.first, pool, Log.passes, Log.admits, Proc.idle, Hist.calls, callsOf, Shape.place, Shape.act]

/-- Two parties with one key and on equal counts and bytes give two answers that differ by the key with chance `2^-512`, and with chance 1 if the
cells do not read the party. -/
theorem party_needed : chance uniform (fun T => Leaks (two.logged rules (table T) 12).2) = 1 / 2 ^ 512 ∧
    chance uniform (fun T : Hist × ℕ → Bytes => Leaks (two.logged rules (fun _ h n => T (h, n)) 12).2) = 1 := by
  simp only [two_leaks]
  exact ⟨two_cells (by simp), by simp [chance]⟩

/-- A core that shows its coins, on a request of two parts. -/
def shows : Parties (Fin 9) ℕ Unit Bytes :=
  { parties [.start pool 0, .step 0, .step 0, .take 0 [1, 2], .step 0, .step 0, .step 0, .step 0] with
    κ := fun _ => ⟨fun _ _ _ => 0, fun m _ r => (⟨∅, r.val, true⟩, m), fun _ => ()⟩ }

/-- The last two calls show one value. -/
def Twice (vs : List (Fin 9 × View)) : Prop :=
  ∃ a, (vs.filterMap fun v => match v.2.2 with | .showed _ (_ + 1) o => some o.reply | _ => none) = [a, a]

theorem shows_twice (coins : Fin 9 → Hist → ℕ → Bytes) :
    Twice (shows.logged rules coins 8).2 ↔ coins 3 ⟨1, pool, 0, [[1, 2]]⟩ 2 = coins 3 ⟨1, pool, 0, [[1, 2]]⟩ 1 := by
  simp [Twice, shows, Parties.logged, plays, real, Code.local, parties, move, advance, State.starts, State.first, pool, Log.passes,
    Log.admits, Proc.idle, Hist.calls, callsOf, Shape.place, Shape.act, Fin.ext_iff, eq_comm]

/-- Two calls on one request show equal coins with chance `2^-512`, and with chance 1 if the cells do not read the place. -/
theorem place_needed : chance uniform (fun T => Twice (shows.logged rules (table T) 8).2) = 1 / 2 ^ 512 ∧
    chance uniform (fun T : Fin 9 × Hist → Bytes => Twice (shows.logged rules (fun i h _ => T (i, h)) 8).2) = 1 := by
  simp only [shows_twice]
  exact ⟨two_cells (by simp), by simp [chance]⟩

/-- Under all rules a copy and two requests give one answer alone, on each table. -/
theorem one_answer (coins : Fin 9 → Hist → ℕ → Bytes) : answers ((parties twoTakes).logged rules coins 10).2 =
    [(coins 3 ⟨1, pool, 0, []⟩ 0).val + 1 * 12345] := by
  simp [answers, Parties.logged, plays, twoTakes, real, Code.local, parties, move, advance, State.starts, State.first, pool, Log.passes, Log.admits, Proc.idle, Hist.calls, callsOf,
    Shape.place, Shape.act]

/-- All rules but the test on the entry at a take. -/
def noTake : Test → Bool := fun y => y = .take

theorem takes_logged (coins : Fin 9 → Hist → ℕ → Bytes) : Wins ((parties twoTakes).logged noTake coins 10).2 := by
  have parts : (((parties twoTakes).logged noTake coins 10).2.all fun v =>
      v.2.1.log.entries.all fun h => h.calls.all fun y => y.1 ≠ 99) = true := by
    simp [Parties.logged, plays, twoTakes, noTake, State.outside, parties, real, move, advance, State.starts, State.first, pool, Log.passes, Log.admits, Proc.idle, Hist.calls, callsOf,
    Shape.place, Shape.act, Code.local]
  have out : answers ((parties twoTakes).logged noTake coins 10).2 =
      [(coins 3 ⟨1, pool, 0, []⟩ 0).val + 2 * 12345, (coins 3 ⟨1, pool, 0, []⟩ 0).val + 1 * 12345] := by
    simp [answers, Parties.logged, plays, twoTakes, noTake, parties, real, move, advance, State.starts, State.first, pool, Log.passes, Log.admits, Proc.idle, Hist.calls, callsOf,
    Shape.place, Shape.act, Code.local]
  simp only [List.all_eq_true, decide_eq_true_eq] at parts
  exact ⟨99, ⟨rfl, _, out⟩, parts⟩

theorem takes_reduced (coins : Fin 9 → Hist → ℕ → Bytes) : ¬ Leaks ((parties twoTakes).reduced noTake coins 10).2 := by
  have out : answers ((parties twoTakes).reduced noTake coins 10).2 =
      [(coins 3 ⟨1, pool, 0, []⟩ 0).val + 1 * 12345, (coins 3 ⟨1, pool, 0, []⟩ 0).val + 1 * 12345] := by
    simp [answers, Parties.reduced, plays, twoTakes, noTake, ideal, asks, moment, frees, repeats, Plain.move, Plain.shown, parties, move, advance, State.starts, State.first, pool, Log.passes, Log.admits, Proc.idle, Hist.calls, callsOf,
    Shape.place, Shape.act]
  simp only [Leaks, out, List.cons.injEq, and_true]
  rintro ⟨a, h1, h2⟩
  omega

/-- Without the test on the entry at a take, a copy gives the forgery with chance 1, and the claims on coins and on the win fail. -/
theorem take_needed : chance uniform (fun T => Wins ((parties twoTakes).logged noTake (table T) 10).2) = 1 ∧
    ¬ CoinsAt noTake ∧ ¬ WinAt noTake := by
  have one : chance uniform (fun T => Wins ((parties twoTakes).logged noTake (table T) 10).2) = 1 := by simp [takes_logged, chance]
  refine ⟨one, fun c => ?_, fun c => ?_⟩
  · have := one.symm.trans (c _ _ _ _ uniform (parties twoTakes) 10 Wins)
    simp [chance, Wins, takes_reduced] at this
  · have := one.symm.trans_le (c _ _ _ _ uniform (parties twoTakes) 10 (fun vs μ => μ = 99 ∧ Leaks vs) fun _ x μ => x = μ)
    simp [chance, takes_reduced] at this

/-- All rules but the test on the list at a resume. -/
def noList : Test → Bool := fun y => y = .list

/-- A resume on a list that no entry holds. -/
def unlisted : List Move := [.resume ⟨1, pool, 0, [[99]]⟩, .step 0, .step 0, .step 0, .step 0]

/-- Without the test on the list at a resume, an answer on the message 99 shows in both games with no entry that holds it. The
reduction has delivered this part, and the claim on the win fails. -/
theorem list_needed : (∀ coins : Fin 9 → Hist → ℕ → Bytes,
      answers ((parties unlisted).logged noList coins 5).2 = [(coins 3 ⟨1, pool, 0, []⟩ 0).val + 99 * 12345] ∧
      answers ((parties unlisted).reduced noList coins 5).2 = [(coins 3 ⟨1, pool, 0, []⟩ 0).val + 99 * 12345] ∧
      ∀ v ∈ ((parties unlisted).logged noList coins 5).2, v.2.1.log.entries = []) ∧
    (∀ coins : Fin 9 → Hist → ℕ → Bytes, (3, .step (99, ⟨1, pool, 0, [[99]]⟩)) ∈ (parties unlisted).delivered noList coins 5) ∧
    ¬ WinAt noList := by
  have r : ∀ coins : Fin 9 → Hist → ℕ → Bytes,
      (3, .step (99, ⟨1, pool, 0, [[99]]⟩)) ∈ (parties unlisted).delivered noList coins 5 := fun coins => by
    simp [Parties.delivered, Parties.reduced, plays, unlisted, noList, ideal, asks, moment, frees, repeats, Plain.move, Plain.shown,
      parties, move, advance, State.first, pool, Log.passes, Log.admits, Hist.calls, callsOf, Shape.place, Shape.act]
  refine ⟨fun coins => ?_, r, fun c => ?_⟩
  · simp [answers, State.outside, Parties.logged, Parties.reduced, plays, unlisted, noList, real, ideal, asks, moment, frees, repeats, Plain.move,
      Plain.shown, Code.local, parties, move, advance, State.first, pool, Log.passes, Log.admits, Hist.calls, callsOf, Shape.place,
      Shape.act]
  have := c _ _ _ _ uniform (parties unlisted) 5 (fun vs μ => μ = 99 ∧ answers vs ≠ []) fun _ x μ => x = μ
  have l : ∀ coins : Fin 9 → Hist → ℕ → Bytes, answers ((parties unlisted).logged noList coins 5).2 ≠ [] ∧
      ∀ v ∈ ((parties unlisted).logged noList coins 5).2, v.2.1.log.entries = [] := fun coins => by
    simp [answers, Parties.logged, plays, unlisted, noList, real, State.outside, Code.local, parties, move, advance, State.first, pool,
      Log.passes, Log.admits, Hist.calls, callsOf, Shape.place, Shape.act]
  unfold chance at this
  have one := (measure_mono (μ := Measure.infinitePi fun _ : Fin 9 × Hist × ℕ => uniform) (s := Set.univ) fun T _ =>
    (⟨99, ⟨rfl, (l _).1⟩, fun v m h hh => by simp [(l _).2 v m] at hh⟩ :
      T ∈ {T | let vs := ((parties unlisted).logged noList (table T) 5).2
        ∃ μ, (μ = 99 ∧ answers vs ≠ []) ∧ ∀ v ∈ vs, ∀ h ∈ v.2.1.log.entries, ∀ y ∈ h.calls, ¬y.1 = μ})).trans this
  have zero := one.trans (measure_mono (t := ∅) fun T ⟨_, μ, ⟨e, _⟩, h⟩ => h 3 _ (r (tapes T)) e.symm)
  simp at zero

end Glaze.Lasting.Copies.Coins.Witness

end
