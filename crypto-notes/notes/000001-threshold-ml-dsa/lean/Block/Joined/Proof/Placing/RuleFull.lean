import Block.Joined.Proof.Placing.Busy
import MoulinUnaided.Proof.Placing.RuleFull
/-! # A test on numbers that finds runs of slots in use -/
noncomputable section
namespace Block.Joined.Placing
open Finset MoulinUnaided.Box Block.Joined.Layout
open MoulinUnaided.Proof.Placing (Numbers ungap_mono tritNo_surj)
variable {k : Kind}

def Full (f : Numbers) (a n : ℕ) : Prop := let m := a / 16384; let x := a % 16384; let s := f.stack m
  let j := m - ((3 + f.c) * min s (f.full + 1) + 4 * (s - (f.full + 1))); let v := 16384 * s + x
  let w := f.ungap (v + n - 1)
  x + n ≤ 16384 ∧ if m < f.copies then
    (if f.K = 0 then v + n ≤ f.top ∧ j < 4 else v + n ≤ 2946 ∨ x + n ≤ 16356 ∧ 3 ≤ 12 * s + x / 1363 ∧
      12 * s + (x + n - 1) / 1363 < f.K + 3) ∨
    (if f.K = 0 then f.top ≤ v else 2946 ≤ v ∧ v + n ≤ 4089 ∨ 4089 ≤ v ∧ (16356 ≤ x ∨ f.K + 3 ≤ 12 * s + x / 1363)) ∧
      (w < f.tag ∨ w < f.rowed ∧ j < 4 ∨ f.rowed ≤ f.ungap v ∧ j % 3 < f.each ∧ f.each * (w - f.rowed) + j % 3 < f.spare)
  else if m < f.twinsAt then x + n ≤ 16356 ∧ x / 1363 = (x + n - 1) / 1363 ∧
    3 * ((x + n - 1) % 1363) + (m - f.copies) % 3 < 2816
  else m < f.plainAt ∧ 16384 * ((m - f.twinsAt) / 2) + x + n ≤ f.rest
instance (f : Numbers) (a n : ℕ) : Decidable (Full f a n) := by unfold Full; infer_instance
theorem full_one {f : Numbers} {a n : ℕ} (h : Full f a n) (y : ℕ) (h1 : a ≤ y) (h2 : y < a + n) : Full f y 1 := by
  obtain ⟨h0, h⟩ := h
  have e : y / 16384 = a / 16384 := by omega
  have e' : a % 16384 ≤ y % 16384 ∧ y % 16384 < a % 16384 + n ∧ y % 16384 < 16384 := by omega
  simp only [Full, e, Nat.add_sub_cancel]
  generalize y % 16384 = z at *; generalize a % 16384 = x at *; generalize a / 16384 = c at *
  generalize f.stack c = s at *
  have m1 := ungap_mono f (show 16384 * s + x ≤ 16384 * s + z by omega)
  have m2 := ungap_mono f (show 16384 * s + z ≤ 16384 * s + x + n - 1 by omega)
  have m3 := Nat.mul_le_mul_left f.each (Nat.sub_le_sub_right m2 f.rowed)
  refine ⟨by omega, ?_⟩
  have d := Nat.div_le_div_right (c := 1363) e'.1
  have d' := Nat.div_le_div_right (c := 1363) (show z ≤ x + n - 1 by omega)
  have q := Nat.div_add_mod z 1363; have q' := Nat.div_add_mod (x + n - 1) 1363
  have r := Nat.mod_lt z (show 0 < 1363 by norm_num); have r' := Nat.mod_lt (x + n - 1) (show 0 < 1363 by norm_num)
  generalize z % 1363 = z₂ at *; generalize (x + n - 1) % 1363 = y₂ at *
  generalize z / 1363 = z₁ at *; generalize x / 1363 = x₁ at *; generalize (x + n - 1) / 1363 = y₁ at *
  split_ifs at h ⊢
  · omega
  · omega
  · obtain ⟨a1, a2, a4⟩ := h
    obtain rfl : z₁ = x₁ := by omega
    exact ⟨by omega, trivial, by omega⟩
  · omega
theorem has_row {r : RowId} {u j : ℕ} (hr : r.Uses k) (hu : k.c * u < r.size) (hj : j < 3 ∨ j < 3 + k.c ∧ k.c * u + (j - 3) < r.size) :
    ¬ k.Empty (k.atPlace (k.rowAt r u) j) := fun e => by
  have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
  by_cases h : j < 3
  · exact e (.mask (.key r ⟨u, by rcases hc with hc | hc <;> rw [hc] at hu <;> omega⟩ ⟨j, h⟩)) ⟨hr, hu⟩ rfl
  · refine e (.mask (.mask r ⟨k.c * u + (j - 3), by omega⟩)) hr (congrArg some (congrArg₂ _ (congrArg _ ?_) ?_)) <;>
      rcases hc with hc | hc <;> simp only [hc] at hj ⊢ <;> omega
theorem has_twin {t side : ℕ} (ht : t < k.blind + 2816 * k.tries) (hs : side < 2) : ¬ k.Empty (k.twinAt t side) := fun e => by
  rcases k with _ | _ | _ <;> simp only [Kind.blind, Kind.tries] at ht
  · by_cases h : t < 1408
    · have n : (Factors.gm ⟨t / 128, by omega⟩ ⟨t % 128, by omega⟩).no = t := Nat.div_add_mod t 128
      interval_cases side
      · exact e (.mask (.left (.gm _ _))) rfl (congrArg (fun t => some (Kind.keygen.twinAt t 0)) n)
      · exact e (.mask (.right (.gm _ _))) rfl (congrArg (fun t => some (Kind.keygen.twinAt t 1)) n)
    · obtain ⟨i, n⟩ := tritNo_surj (n := t - 1408) (by omega)
      replace n : 1408 + tritNo i = t := by omega
      interval_cases side
      · exact e (.mask (.tw i)) rfl (congrArg (fun t => some (Kind.keygen.twinAt t 0)) n)
      · exact e (.source i) rfl (congrArg (fun t => some (Kind.keygen.twinAt t 1)) n)
  · by_cases h : t < 670400
    · interval_cases side
      · exact e (.mask (.left (.line ⟨t, h⟩))) rfl rfl
      · exact e (.mask (.right (.line ⟨t, h⟩))) rfl rfl
    · have n : 670400 + (t - 670400) = t := by omega
      interval_cases side
      · exact e (.sign (.sg ⟨t - 670400, by omega⟩)) rfl (congrArg (fun t => some (Kind.block.twinAt t 0)) n)
      · exact e (.mask (.sg ⟨t - 670400, by omega⟩)) rfl (congrArg (fun t => some (Kind.block.twinAt t 1)) n)
  · omega
theorem main_row {v : ℕ} (h : Main k v) :
    ∃ r u, RowId.Uses k r ∧ k.c * u < r.size ∧ k.rowAt r u = v ∧ (k.tries ≠ 0 → k.c * u + 2 < r.size) := by
  have tie (k : Kind) (hy : k.Deals) (hc : k.c = 2) (hb : k.tries = 0) (h : v < 4502) :
      ∃ r u, RowId.Uses k r ∧ k.c * u < r.size ∧ k.rowAt r u = v ∧ (k.tries ≠ 0 → k.c * u + 2 < r.size) := by
    by_cases a : v < 4494
    · exact ⟨.tie ⟨v / 642, by omega⟩, v % 642, hy, by rw [hc, RowId.size]; omega, Nat.div_add_mod v 642, fun h => absurd hb h⟩
    · exact ⟨.omega ⟨(v - 4494) / 2, by omega⟩, v % 2, hy, by rw [hc, RowId.size]; omega,
        by simp only [Kind.rowAt]; omega, fun h => absurd hb h⟩
  rcases k with _ | _ | _ <;> simp only [Main] at h
  · by_cases a : v < 4502
    · exact tie _ (.inl rfl) rfl rfl a
    by_cases b : v = 4502
    · exact ⟨.bits, 0, rfl, by decide, b.symm, fun h => absurd rfl h⟩
    exact ⟨.tz (⟨(v - 4503) / 8, by omega⟩, ⟨(v - 4503) / 4 % 2, by omega⟩), (v - 4503) % 4, rfl,
      by simp only [Kind.c, RowId.size]; omega, by simp only [Kind.rowAt]; omega, fun h => absurd rfl h⟩
  · by_cases a : v < 2946
    · exact ⟨.key ⟨v / 3, by omega⟩, v % 3, nofun, by simp only [Kind.c, RowId.size]; omega,
        by simp only [Kind.rowAt, reduceCtorEq, if_false]; omega, fun _ => by simp only [Kind.c, RowId.size]; omega⟩
    obtain ⟨b1, b2, b3⟩ := h.resolve_left a
    have d := Nat.div_add_mod v 16384; have d' := Nat.div_add_mod (v % 16384) 1363
    have m := Nat.mod_lt (v % 16384) (show 0 < 1363 by norm_num)
    have σ : v % 16384 / 1363 < 12 := by omega
    generalize v / 16384 = s at *; generalize v % 16384 % 1363 = o at *; generalize v % 16384 / 1363 = z at *
    let i : Tn := ⟨12 * s + z - 3, by omega⟩
    have hi : Kind.block = .block := rfl
    have st : Tn.start i + o = v := by
      have : i.val + 3 = 12 * s + z := by simp only [i]; omega
      unfold Tn.start; rw [this, show (12 * s + z) / 12 = s by omega, show (12 * s + z) % 12 = z by omega]; omega
    by_cases g : o < 1067
    · exact ⟨.gate i, o, hi, by simp only [Kind.c, RowId.size]; omega, st, fun _ => by simp only [Kind.c, RowId.size]; omega⟩
    by_cases g' : o < 1107
    · exact ⟨.cell i, o - 1067, hi, by simp only [Kind.c, RowId.size]; omega, by simp only [Kind.rowAt]; omega,
        fun _ => by simp only [Kind.c, RowId.size]; omega⟩
    exact ⟨.digit i ⟨o - 1107, by omega⟩, 0, hi, show 3 * 0 < 3 by decide, by simp only [Kind.rowAt]; omega,
      fun _ => show 3 * 0 + 2 < 3 by decide⟩
  · by_cases a : v < 4502
    · exact tie _ (.inr rfl) rfl rfl a
    exact ⟨.key ⟨(v - 4502) / 5, by omega⟩, (v - 4502) % 5, nofun, by simp only [Kind.c, RowId.size]; omega,
      by simp only [Kind.rowAt, if_true]; omega, fun h => absurd rfl h⟩
theorem gap_ungap {v : ℕ} (h : ¬ Main k v) : k.gap ((fig k).ungap v) = v := by
  rcases k with _ | _ | _
  · simp only [Main] at h; simp only [Numbers.ungap, fig, Kind.tries, Kind.gap, if_true]; omega
  · have a := gap_block ((fig .block).ungap v)
    revert a
    generalize Kind.block.gap _ = g
    have e : (fig .block).K = 238 ∧ (fig .block).full = 20 := ⟨rfl, rfl⟩
    have d' := Nat.div_add_mod (v % 16384) 1363
    have m := Nat.mod_lt (v % 16384) (show 0 < 1363 by norm_num)
    unfold Numbers.ungap
    simp only [Main] at h
    rw [e.1, e.2, if_neg (by omega)]
    generalize v % 16384 / 1363 = z at *; generalize v % 16384 % 1363 = o at *
    split_ifs <;> omega
  · simp only [Main] at h; simp only [Numbers.ungap, fig, Kind.tries, Kind.gap, if_true]; omega
theorem decode (m : ℕ) : let s := (fig k).stack m
    k.first s ≤ m ∧ m - k.first s < 3 + k.c ∧ (k.full < s → m - k.first s < 4) := by
  have e : (fig k).c = k.c ∧ (fig k).full = k.full := ⟨rfl, rfl⟩
  have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
  unfold Numbers.stack Kind.first
  rw [e.1, e.2]
  rcases hc with hc | hc <;> rw [hc] <;> split_ifs <;> omega
theorem not_empty {a : ℕ} (h : Full (fig k) a 1) : ¬ k.Empty a := by
  have e : (fig k).tag = 2946 / k.c ∧ (fig k).rowed = k.rowed ∧ (fig k).each = k.each ∧ (fig k).spare = k.spare ∧
    (fig k).copies = k.copies ∧ (fig k).twinsAt = k.twinsAt ∧ (fig k).plainAt = k.plainAt ∧ (fig k).K = k.tries ∧
    (fig k).rest = k.blind - k.spare + 2816 * k.tries := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
  have sp := spare_le (k := k)
  have hx := Nat.mod_lt a (show 0 < 16384 by norm_num)
  have ha := Nat.div_add_mod a 16384
  obtain ⟨-, h⟩ := h
  simp only [Nat.add_sub_cancel, e1, e2, e3, e4, e5, e6, e7, e9] at h
  by_cases h1 : a / 16384 < k.copies
  · rw [if_pos h1] at h
    obtain ⟨d1, d2, d3⟩ := decode (k := k) (a / 16384)
    change _ ∨ _ ∧ (_ ∨ _ ∧ a / 16384 - k.first _ < 4 ∨ _ ∧ (a / 16384 - k.first _) % 3 < _ ∧ _ + (a / 16384 - k.first _) % 3 < _) at h
    have at' : a = k.atPlace (16384 * (fig k).stack (a / 16384) + a % 16384) (a / 16384 - k.first ((fig k).stack (a / 16384))) := by
      unfold Kind.atPlace
      rw [show (16384 * (fig k).stack (a / 16384) + a % 16384) / 16384 = (fig k).stack (a / 16384) by omega]; omega
    have mi := main_iff (k := k) (16384 * (fig k).stack (a / 16384) + a % 16384)
    simp only [Numbers.main, show ∀ s, (16384 * s + a % 16384) / 16384 = s from fun s => by omega,
      show ∀ s, (16384 * s + a % 16384) % 16384 = a % 16384 from fun s => by omega] at mi
    rw [at']
    rcases h with h | ⟨h, h'⟩
    · change (if _ then _ ∧ a / 16384 - k.first _ < 4 else _) at h
      have m : Main k (16384 * (fig k).stack (a / 16384) + a % 16384) := mi.1 (by
        split_ifs at h ⊢ <;> simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] <;> omega)
      obtain ⟨r, u, r1, r2, r3, r4⟩ := main_row m
      rw [← r3]
      refine has_row r1 r2 ?_
      split_ifs at h with h0 <;> rcases hc with hc | hc <;> simp only [hc, e8] at * <;> omega
    · have m : ¬ Main k (16384 * (fig k).stack (a / 16384) + a % 16384) := fun m => by
        have := mi.2 m
        split_ifs at h this <;> simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this <;> omega
      have g := gap_ungap m
      generalize (fig k).ungap _ = w at g h'
      generalize a / 16384 - k.first _ = j at *
      rw [← g]
      by_cases t : w < 2946 / k.c
      · refine has_row (r := .tag) trivial ?_ ?_ <;> rcases hc with hc | hc <;> simp only [hc, RowId.size] at * <;> omega
      rcases h' with h' | h' | h'
      · exact absurd h' t
      · rcases k with _ | _ | _ <;> simp only [Kind.rowed, Kind.c, Kind.tries] at h' t
        · omega
        · let i : Tn := ⟨(w - 982) / 429, by omega⟩
          have := has_row (k := .block) (r := .cover i ⟨(w - 982) % 429, by omega⟩) (u := 0) (j := j)
            rfl (show 3 * 0 < 1 by decide) (by simp only [Kind.c, RowId.size]; omega)
          rwa [Kind.rowAt, show 2946 / Kind.block.c + 429 * i.val + (w - 982) % 429 + 0 = w by
            simp only [Kind.c, i]; omega] at this
        · omega
      · have := has_twin (k := k) (t := k.each * (w - k.rowed) + j % 3) (side := j / 3) (by omega) (by omega)
        rwa [Kind.twinAt, if_pos h'.2.2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h'.2.1, Nat.mul_add_mod,
          Nat.mod_eq_of_lt h'.2.1, add_zero, Nat.add_sub_cancel' h'.1, Nat.mod_add_div] at this
  rw [if_neg h1] at h
  by_cases h2 : a / 16384 < k.twinsAt
  · rw [if_pos h2] at h
    rcases k with _ | _ | _
    · exact absurd h2 h1
    · have tw : Kind.block.twinsAt = Kind.block.copies + 12 := rfl
      have d := Nat.div_add_mod (a % 16384) 1363
      have z : a % 16384 / 1363 < 12 := by omega
      have d' := Nat.div_add_mod (a / 16384 - Kind.block.copies) 3
      have z' : (a / 16384 - Kind.block.copies) / 3 < 4 := by omega
      have m := Nat.mod_lt (a / 16384 - Kind.block.copies) (show 0 < 3 by norm_num)
      generalize a % 16384 / 1363 = σ at *; generalize a % 16384 % 1363 = o at *
      generalize (a / 16384 - Kind.block.copies) / 3 = γ at *; generalize (a / 16384 - Kind.block.copies) % 3 = j at *
      refine fun e => e (.mask (.copy ⟨γ, z'⟩ ⟨σ, z⟩ ⟨3 * o + j, by omega⟩)) rfl (congrArg some ?_)
      dsimp only; omega
    · exact absurd h2 h1
  · rw [if_neg h2] at h
    have := has_twin (k := k) (t := k.spare + (16384 * ((a / 16384 - k.twinsAt) / 2) + a % 16384)) (side := (a / 16384 - k.twinsAt) % 2)
      (by omega) (by omega)
    rwa [Kind.twinAt, if_neg (by omega), Nat.add_sub_cancel_left, show 16384 * (k.twinsAt + 2 * ((16384 * ((a / 16384 - k.twinsAt) / 2) +
      a % 16384) / 16384) + (a / 16384 - k.twinsAt) % 2) + (16384 * ((a / 16384 - k.twinsAt) / 2) + a % 16384) % 16384 = a by omega] at this
end Block.Joined.Placing
