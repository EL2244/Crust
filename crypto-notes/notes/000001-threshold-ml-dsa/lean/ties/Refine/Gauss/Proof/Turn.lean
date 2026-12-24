import Refine.Gauss.Proof.Base
/-! # The transposition of 64 words -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

/-- Whether the bit of weight j of x is set, for a power of two j. -/
def upper (j x : ℕ) : Bool := decide (x / j % 2 = 1)
/-- The number of the pair of rows to which row r belongs. -/
def turnOf (j r : ℕ) : ℕ := r / (2 * j) * j + r % j
/-- The place that an exchange reads for row r and column c. -/
def swap (j : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if upper j p.1 = upper j p.2 then p else if upper j p.2 then (p.1 + j, p.2 - j) else (p.1 - j, p.2 + j)
/-- What the proof needs of a weight j and its mask m. -/
structure Good (j m : ℕ) : Prop where
  pos : 0 < j ∧ j ≤ 32
  row : ∀ q < 32, q + q / j * j + j < 64 ∧ upper j (q + q / j * j) = false ∧ upper j (q + q / j * j + j) = true
  pair : ∀ r < 64, turnOf j r < 32 ∧ ∀ q < 32, (turnOf j r = q ↔ r = q + q / j * j ∨ r = q + q / j * j + j)
  mask : ∀ c < 64, m.testBit c = !upper j c
  up : ∀ c < 64, upper j c = true → j ≤ c ∧ upper j (c - j) = false
  down : ∀ c < 64, upper j c = false → c + j < 64 ∧ (j ≤ c → upper j (c - j) = true)
theorem good32 : Good 32 4294967295 := by constructor <;> decide +kernel
theorem good16 : Good 16 281470681808895 := by constructor <;> decide +kernel
theorem good8 : Good 8 71777214294589695 := by constructor <;> decide +kernel
theorem good4 : Good 4 1085102592571150095 := by constructor <;> decide +kernel
theorem good2 : Good 2 3689348814741910323 := by constructor <;> decide +kernel
theorem good1 : Good 1 6148914691236517205 := by constructor <;> decide +kernel
theorem swap_lt {j m : ℕ} (h : Good j m) (p : ℕ × ℕ) (h1 : p.1 < 64) (h2 : p.2 < 64) :
    (swap j p).1 < 64 ∧ (swap j p).2 < 64 := by
  unfold swap
  split_ifs with e e'
  · exact ⟨h1, h2⟩
  · have : upper j p.1 = false := by rw [e'] at e; simpa using e
    exact ⟨(h.down _ h1 this).1, by dsimp only; omega⟩
  · exact ⟨by dsimp only; omega, (h.down _ h2 (by simpa using e')).1⟩
theorem swap_all : ∀ r < 64, ∀ c < 64, swap 32 (swap 16 (swap 8 (swap 4 (swap 2 (swap 1 (r, c)))))) = (c, r) := by
  decide +kernel

theorem low_row {j m : ℕ} (h : Good j m) (x y c : ℕ) (hc : c < 64) :
    (x ^^^ ((((x >>> j) ^^^ y) &&& m) <<< j) % 2 ^ 64).testBit c = if upper j c then y.testBit (c - j) else x.testBit c := by
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
    h.mask (c - j) (by omega), hc, decide_true, Bool.true_and]
  cases e : upper j c
  · by_cases hj : j ≤ c
    · simp [(h.down c hc e).2 hj]
    · simp [hj]
  · obtain ⟨hj, e'⟩ := h.up c hc e
    simp [hj, e', show j + (c - j) = c by omega]
theorem high_row {j m : ℕ} (h : Good j m) (x y c : ℕ) (hc : c < 64) :
    (y ^^^ (((x >>> j) ^^^ y) &&& m)).testBit c = if upper j c then y.testBit c else x.testBit (c + j) := by
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, h.mask c hc]
  cases upper j c
  · rw [Nat.add_comm j c]; cases y.testBit c <;> simp
  · simp

/-- Bit p.2 of word p.1. -/
def cell (a : Array U64 64#usize) (p : ℕ × ℕ) : Bool := (a.val[p.1]!).val.testBit p.2
theorem exchange_spec (a : Array U64 64#usize) (j : Usize) (mask : U64) (h : Good j.val mask.val) :
    sampler.exchange a j mask ⦃ r => ∀ p : ℕ × ℕ, p.1 < 64 → p.2 < 64 → cell r p = cell a (swap j.val p) ⦄ := by
  unfold sampler.exchange sampler.exchange_loop
  refine range_loop _ 32 (fun q r => ∀ p : ℕ × ℕ, p.1 < 64 → p.2 < 64 →
    cell r p = if turnOf j.val p.1 < q then cell a (swap j.val p) else cell a p) _ _ a rfl (by simp) (by simp) ?_ ?_
  · rintro q it it' s hq e inv
    simp only [sampler.exchange_loop.body, e, bind_tc_ok, Std.lift]
    obtain ⟨r1, r2, r3⟩ := h.row q.val hq
    have hp := h.pos
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨k, hk⟩
    rw [h1, hi] at hk
    rw [← hk] at r1 r2 r3
    step with at_spec as ⟨x, hx⟩
    step as ⟨i3, h3, _⟩
    step as ⟨i4, h4⟩
    step with at_spec as ⟨y, hy⟩
    step as ⟨i7, h7, _⟩
    step with at_spec as ⟨x', hx'⟩
    step with put_spec as ⟨a1, ha1⟩
    step as ⟨i10, h10⟩
    step with at_spec as ⟨y', hy'⟩
    step with put_spec as ⟨a2, ha2⟩
    refine ⟨_, rfl, fun p p1 p2 => ?_⟩
    have pr := fun r hr => (h.pair r hr).2 q.val hq
    rw [← hk] at pr
    have ek : ∀ c < 64, x.val.testBit c = cell a (k.val, c) := fun c hc => by
      have := inv (k.val, c) (by dsimp only; omega) hc
      rw [if_neg (by rw [(pr _ (by omega)).2 (Or.inl rfl)]; omega)] at this
      rw [hx]; exact this
    have ej : ∀ c < 64, y.val.testBit c = cell a (k.val + j.val, c) := fun c hc => by
      have := inv (k.val + j.val, c) (by dsimp only; omega) hc
      rw [if_neg (by rw [(pr _ (by omega)).2 (Or.inr rfl)]; omega)] at this
      rw [hy, h4]; exact this
    obtain ⟨r, c⟩ := p
    dsimp only at p1 p2 ⊢
    by_cases e1 : r = k.val + j.val
    · subst e1
      rw [if_pos (by rw [(pr _ p1).2 (Or.inr rfl)]; omega)]
      have : y' = y := by rw [hy', ha1, h10, if_neg (by omega), hy, h4]
      unfold cell
      dsimp only
      rw [ha2, h10, if_pos rfl, this, UScalar.val_xor, UScalar.val_and, UScalar.val_xor, h3, high_row h _ _ _ p2]
      unfold swap
      dsimp only
      rw [r3]
      cases e2 : upper j.val c
      · simpa [cell] using ek _ (h.down c p2 e2).1
      · simpa [cell] using ej _ p2
    · by_cases e0 : r = k.val
      · subst e0
        rw [if_pos (by rw [(pr _ p1).2 (Or.inl rfl)]; omega)]
        unfold cell
        dsimp only
        rw [ha2, h10, if_neg e1, ha1, if_pos rfl, hx', ← hx, UScalar.val_xor, h7, UScalar.val_and, UScalar.val_xor, h3,
          show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], low_row h _ _ _ p2]
        unfold swap
        dsimp only
        rw [r2]
        cases e2 : upper j.val c
        · simpa [cell] using ek _ p2
        · simpa [cell] using ej (c - j.val) (by omega)
      · have ne : turnOf j.val r ≠ q.val := fun e2 => ((pr r p1).1 e2).elim e0 e1
        have : cell a2 (r, c) = cell s (r, c) := by
          unfold cell; dsimp only; rw [ha2, h10, if_neg e1, ha1, if_neg e0]
        rw [this, inv (r, c) p1 p2]
        exact if_congr (by dsimp only; omega) rfl rfl
  · rintro it s e inv
    simp only [sampler.exchange_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun p p1 p2 => by rw [inv p p1 p2, if_pos (h.pair _ p1).1]⟩

theorem transpose_cells (a : Array U64 64#usize) : sampler.transpose a
    ⦃ r => ∀ i < 64, ∀ j < 64, (r.val[i]!).val.testBit j = (a.val[j]!).val.testBit i ⦄ := by
  unfold sampler.transpose
  refine spec_bind (exchange_spec _ _ _ good32) fun a1 h1 => spec_bind (exchange_spec _ _ _ good16) fun a2 h2 => ?_
  refine spec_bind (exchange_spec _ _ _ good8) fun a3 h3 => spec_bind (exchange_spec _ _ _ good4) fun a4 h4 => ?_
  refine spec_bind (exchange_spec _ _ _ good2) fun a5 h5 => spec_mono (exchange_spec _ _ _ good1) fun a6 h6 i hi j hj => ?_
  have b1 := swap_lt good1 (i, j) hi hj
  have b2 := swap_lt good2 _ b1.1 b1.2
  have b3 := swap_lt good4 _ b2.1 b2.2
  have b4 := swap_lt good8 _ b3.1 b3.2
  have b5 := swap_lt good16 _ b4.1 b4.2
  exact (h6 (i, j) hi hj).trans ((h5 _ b1.1 b1.2).trans ((h4 _ b2.1 b2.2).trans ((h3 _ b3.1 b3.2).trans
    ((h2 _ b4.1 b4.2).trans ((h1 _ b5.1 b5.2).trans (congrArg (cell a) (swap_all i hi j hj)))))))
end Refine.Gauss
