import Refine.SeedEngineFirm.Proof.Sweep.AddRows
import Refine.SeedEngineFirm.Proof.Sweep.AddWide
/-! # What the sums of a job hold during a pass -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums Read)
open Common (Bytes)

/-- The place of the first string in its word, the weight of residues as a number, and the most that one seed adds to a sum of residues. -/
def skipOf (J : Job) : ℕ := J.«at».val % each (isShort J)
def resOf (J : Job) (w : Weights) : ℕ := if isShort J then w.s.val else w.q.val
def topOf (J : Job) : ℕ := if isShort J then 2 ^ 20 else 2 ^ 46
/-- The seeds after which the sums of a job are reduced. -/
def spanOf (J : Job) : ℕ := if J.«class».val = 2 then 4000 else if J.«class».val = 1 then 2 ^ 17 else 2 ^ 14
/-- S holds the sums over the seeds in I, where seed i has the weight w i and the rows x i. At most c seeds came since the last reduction, and n in all. -/
structure Acc (m : ℕ) (J : Job) (s : Weights) (w : ℕ → Weights) (x : ℕ → ℕ → ℕ → ℕ) (I : Finset ℕ) (c n : ℕ) (S : Sums) : Prop where
  len : S.len.val = sumLen J
  plain : S.plain.val.val.length = J.own.toNat * (each (isShort J) * sumLen J)
  big : S.big.val.val.length = if J.«class».val = 4 then sumLen J else 0
  bits : J.«class».val = 0 → WordsFit m J.own S ∧ (∀ p < 64 * len0 J, bitSum m (decide (S.by_weight = 1#usize)) (len0 J) S.words.val.val p =
    ∑ i ∈ I, ∑ d ∈ range (rows J), (w i).k * s.k ^ d * bitOf (x i d) p) ∧
    (J.own = true → ∀ p < 64 * len0 J, bitK (bit S.plain.val.val p) = ∑ i ∈ I, ∑ d ∈ range (rows J), bitOf (x i d) p)
  cells : J.«class».val = 1 ∨ J.«class».val = 2 → CellsFit J S ∧ (∀ k < each (isShort J), ∀ i < rows J * sumLen J, cellOf J S k i ≤ (c + 1) * topOf J) ∧
    (∀ d < rows J, ∀ p < len0 J, cellOf J S ((skipOf J + p) % each (isShort J)) (d * sumLen J + (skipOf J + p) / each (isShort J)) ≡
      ∑ i ∈ I, resOf J (w i) * x i d p [MOD bound (isShort J)]) ∧
    (J.own = true → (∀ j < each (isShort J) * sumLen J, (S.plain.val.val[j]!).val ≤ n * 2 ^ 23) ∧
      ∀ p < len0 J, (S.plain.val.val[skipOf J + p]!).val = ∑ i ∈ I, x i 0 p)
  numbers : J.«class».val = 3 → S.short.val.val.length = m * len0 J ∧
    ∀ j < len0 J, pt32 m (len0 J) S.short.val.val j = ∑ i ∈ I, ∑ d ∈ range (rows J), (w i).l 32 * s.l 32 ^ d * x i d j
  large : J.«class».val = 4 → S.short.val.val.length = 0 ∧
    ∀ j < len0 J, (S.big.val.val[j]!).val ≤ (c + 1) * 2 ^ 113 ∧ ((S.big.val.val[j]!).val : Large.Fp) = ∑ i ∈ I, (w i).g * x i 0 j

variable {m c c' n n' i : ℕ} {J : Job} {s : Weights} {w : ℕ → Weights} {x : ℕ → ℕ → ℕ → ℕ} {I : Finset ℕ} {S : Sums} {e : small.Small} {L : Logs}
theorem sumLen_long (h : J.«class».val ≠ 2) : sumLen J = len0 J := wordsIn_long h _
theorem each_long (h : J.«class».val ≠ 2) : each (isShort J) = 1 := by simp [each, Bool.eq_false_iff.2 (mt short_iff.1 h)]
theorem each_pos (b : Bool) : 0 < each b ∧ each b ≤ 3 := by cases b <;> decide
theorem Acc.mono (h : Acc m J s w x I c n S) (hc : J.«class».val = 0 ∨ J.«class».val = 3 ∨ c ≤ c') (hn : n ≤ n') : Acc m J s w x I c' n' S :=
  ⟨h.len, h.plain, h.big, h.bits, fun e => let ⟨a, b, d, f⟩ := h.cells e
    ⟨a, fun k hk i hi => (b k hk i hi).trans (Nat.mul_le_mul_right _ (by omega)), d,
      fun o => ⟨fun j hj => ((f o).1 j hj).trans (Nat.mul_le_mul_right _ hn), (f o).2⟩⟩, h.numbers,
    fun e => ⟨(h.large e).1, fun j hj => ((h.large e).2 j hj).imp_left (·.trans (Nat.mul_le_mul_right _ (by omega)))⟩⟩
/-- A seed whose rows are empty adds nothing. -/
theorem Acc.skip (h : Acc m J s w x I c n S) (hi : i ∉ I) (h0 : ∀ d u, x i d u = 0) : Acc m J s w x (insert i I) c n S := by
  have : ∀ d p, bitOf (x i d) p = 0 := fun d p => by simp [bitOf, h0]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩ <;> simpa only [sum_insert hi, this, h0, mul_zero, Nat.cast_zero, sum_const_zero, zero_add]

theorem acc_words (W : Words64) (hm : Degree m) (hL : IsLogs m L) (hJ : Sized J) (hc : J.«class».val = 0) (hs : IsUnits m J.step s) (s0 : s.k ≠ 0)
    (h : Acc m J s w x I c n S) (hi : i ∉ I) (b : Slice U8) (t log : Usize) (ht : t.val < rows J) (hw : generator m ^ log.val = (w i).k) {z}
    (hx : x i = seedRow J t.val z) (hb : HasUnits 8 b.val z J.«at».val (units J t.val)) :
    firm.sweep.add_words L J S b t log ⦃ Acc m J s w x (insert i I) c n ⦄ := by
  have el := h.len.trans (sumLen_long (by omega))
  obtain ⟨h1, h2, h3⟩ := h.bits hc
  refine spec_mono (words_spec W hm hL hJ hs.1 s0 S h1 el b t log ht hw hb) fun S' ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7⟩ => ?_
  rw [el] at a6 a7
  refine ⟨a1 ▸ h.len, by rw [a5.2, a1, h.len, each_long (by omega), one_mul], a4 ▸ h.big, fun _ => ⟨a5, fun p hp => ?_, fun o p hp => ?_⟩, by omega, by omega, by omega⟩
  · rw [a2, a6 p hp, h2 p hp, sum_insert hi, hx, add_comm]
  · rw [a7 o p hp, h3 o p hp, sum_insert hi, hx, add_comm]
theorem acc_numbers (W : Words64) (he : IsSmall e m) (hJ : Sized J) (hc : J.«class».val = 3) (hs : IsUnits m J.step s) (h : Acc m J s w x I c n S) (hi : i ∉ I)
    (b : Slice U8) (t : Usize) (ht : t.val < rows J) (a : Array U64 8#usize) (hw : IsZ m a (w i).l) {z} (hx : x i = seedRow J t.val z)
    (hb : HasUnits 4 b.val z J.«at».val (units J t.val)) (y : Slice U32) (hy : len0 J ≤ y.val.length) :
    firm.sweep.add_numbers e J S b t a y ⦃ S' y' => y'.val.length = y.val.length ∧ Acc m J s w x (insert i I) c n S' ⦄ := by
  have el := h.len.trans (sumLen_long (by omega))
  obtain ⟨h1, h2⟩ := h.numbers hc
  refine spec_mono (numbers_spec W he hJ (Bool.eq_false_iff.2 fun o => by have := hJ.own o; omega) hs.2.2.2.1 S (el ▸ h1) el b t ht a hw hb y hy)
    fun ⟨S', _⟩ ⟨l, ⟨a1, _, _, a4, a5⟩, a6, a7⟩ => ⟨l, ?_⟩
  rw [el] at a6 a7
  exact ⟨a1 ▸ h.len, a4 ▸ h.plain, a5 ▸ h.big, by omega, by omega, fun _ => ⟨a6, fun j hj => by rw [a7 j hj, h2 j hj, sum_insert hi, hx, add_comm]⟩, by omega⟩
theorem acc_large [X : Ext] {aes} (W : Words64) (A : Aes X aes) (hJ : Sized J) (hc : J.«class».val = 4) (h : Acc m J s w x I c n S) (hi : i ∉ I) (lt : c < spanOf J)
    (b : Slice U8) (a : U64) (hw : Large.IsP a (w i).g) (form : keys.Long) (key : Array U8 64#usize) (hx : x i = seedRow J 0 (largeAt aes form (bytes key.val)))
    (hb : HasUnits 8 b.val (Draw.wordAt (longTape aes form (bytes key.val))) J.«at».val (units J 0)) :
    firm.sweep.add_large J S b a form key ⦃ Acc m J s w x (insert i I) (c + 1) n ⦄ := by
  have el := h.len.trans (sumLen_long (by omega))
  obtain ⟨h1, h2⟩ := h.large hc
  obtain ⟨u1, u2⟩ := single_units (hJ.single.resolve_right (by omega))
  have lt : c < 2 ^ 14 := by simpa [spanOf, hc] using lt
  refine spec_mono (large_spec W A hJ S (by rw [h.big, if_pos hc, h.len]) el b a hw.1 form key (B := (c + 1) * 2 ^ 113) (fun j hj => (h2 j (el ▸ hj)).1)
    (by omega) (by rwa [el, ← u1])) ?_
  rintro _ ⟨⟨y, rfl⟩, l, g⟩
  refine ⟨h.len, h.plain, by rw [l, if_pos hc, h.len], by omega, by omega, by omega, fun _ => ⟨h1, fun j hj => ⟨(g j (el ▸ hj)).1.trans (by omega), ?_⟩⟩⟩
  rw [(g j (el ▸ hj)).2, (h2 j hj).2, sum_insert hi, hx, seedRow, u2, if_pos hj, pre_zero, add_zero, hw.2, add_comm]

theorem words_pre (hJ : Sized J) {t d : ℕ} (h0 : rows J = 1 → t = 0) (hd : t + d ≤ rows J) (hd' : d = 0 ∨ rows J ≠ 1) :
    each (isShort J) * (J.«at».val / each (isShort J) + pre (wordsFrom J t) d) + skipOf J = J.«at».val + pre (lensFrom J t) d := by
  induction d with
  | zero => simp [pre_zero, skipOf, Nat.div_add_mod]
  | succ d ih =>
    have := ih (by omega) (by omega)
    rw [pre_succ, pre_succ, words_get (by omega), ← add_assoc, Nat.mul_add]
    by_cases c : J.«class».val = 2
    · have ⟨h1, h2⟩ := (hJ.single.resolve_left (by omega)).2.2 c
      have := lens_all (p := (3 ∣ ·)) (by simp) h2 t d
      simp only [wordsIn_short c, short_iff.2 c, each, if_true] at *; omega
    · simp only [wordsIn_long c, each_long c] at *; omega
theorem words_sum (hJ : Sized J) {t : ℕ} (h0 : rows J = 1 → t = 0) (ht : t < rows J) : J.«at».val / each (isShort J) + (wordsFrom J t).sum =
    (J.«at».val + units J t + each (isShort J) - 1) / each (isShort J) := by
  by_cases r : rows J = 1
  · rw [h0 r, ← pre_all (d := 1) (by simp [wordsFrom, lens_length]; omega), pre_succ, pre_zero, words_get (by omega), (single_units r).1, (single_units r).2, wordsIn]
    cases isShort J <;> simp [each] <;> omega
  · have := words_pre hJ h0 (d := rows J - t) (by omega) (.inr r)
    rw [pre_all (by simp [wordsFrom, lens_length]), pre_all (by simp [lens_length])] at this
    by_cases c : J.«class».val = 2
    · have := ((hJ.single.resolve_left r).2.2 c).1
      simp only [skipOf, short_iff.2 c, each, if_true, units] at *; omega
    · simp only [skipOf, each_long c, units] at *; omega
theorem acc_residues (W : Words64) (hJ : Sized J) (hc : J.«class».val = 1 ∨ J.«class».val = 2) (h : Acc m J s w x I c n S) (hi : i ∉ I) (lt : c < spanOf J)
    (hn : n < 2 ^ 40) (r : Read) (t : Usize) (ht : t.val < rows J) (h0 : rows J = 1 → t.val = 0) (a : U32) (ha : a.val = resOf J (w i)) {z}
    (hx : x i = seedRow J t.val z) (hz : ∀ u, z u < bound (isShort J)) (h1 : r.count.val = (wordsFrom J t.val).sum) (h2 : r.count.val ≤ r.x.val.val.length)
    (h3 : ∀ j < r.count.val, ∀ k < each (isShort J), field (isShort J) (r.x.val.val[j]!).val k = z (each (isShort J) * (J.«at».val / each (isShort J) + j) + k)) :
    firm.sweep.add_residues J S r t a ⦃ Acc m J s w x (insert i I) (c + 1) (n + 1) ⦄ := by
  obtain ⟨g1, g2, g3, g4⟩ := h.cells hc
  obtain ⟨e0, e3⟩ := each_pos (isShort J)
  have hb : a.val < bound (isShort J) := by
    rw [ha, resOf, bound]; split
    exacts [ZMod.val_lt _, ZMod.val_lt _]
  have top (u) : a.val * z u ≤ topOf J ∧ (c + 1 + 1) * topOf J < 2 ^ cellBits J ∧ z u ≤ 2 ^ 23 := by
    have := Nat.mul_le_mul (hb.le.trans (bound_le _)) ((hz u).le.trans (bound_le _))
    have := (hz u).le.trans (bound_le _)
    unfold spanOf at lt
    have iff := short_iff (J := J)
    cases e : isShort J <;> simp only [e, topOf, cellBits, Bool.false_eq_true, if_false, if_true, true_iff, false_iff] at *
    · rw [if_neg iff, if_pos (by omega)] at lt; omega
    · rw [if_pos iff] at lt; omega
  refine spec_mono (residues_spec W hJ S g1 h.plain r t ht (by omega) h1 a fun e => by simpa [e] using hb.trans_le (bound_le _)) fun S' ⟨⟨b1, b2, b3, _⟩, b5, b6, b7⟩ => ?_
  have cell (k) (hk : k < each (isShort J)) (d) (hd : d < rows J) (j) (hj : j < sumLen J) : cellOf J S' k (d * sumLen J + j) = cellOf J S k (d * sumLen J + j) +
      if j < (wordsFrom J t.val)[d]! then a.val * z (each (isShort J) * (J.«at».val / each (isShort J) + (pre (wordsFrom J t.val) d + j)) + k) else 0 := by
    rw [b6 k hk d hd j hj]
    split
    · have := pre_le (wordsFrom J t.val) (d + 1)
      rw [pre_succ] at this
      rw [h3 _ (by omega) k hk, Nat.mod_eq_of_lt]
      have := g2 k hk (d * sumLen J + j) (by have := row_le (n := sumLen J) hd; omega)
      have := top (each (isShort J) * (J.«at».val / each (isShort J) + (pre (wordsFrom J t.val) d + j)) + k)
      rw [Nat.succ_mul] at this; omega
    · rfl
  have pos := hJ.sumLen_lt.1
  have inside {p} (hp : p < len0 J) : (skipOf J + p) / each (isShort J) < sumLen J := by
    unfold skipOf sumLen wordsIn; cases isShort J <;> simp [each] <;> omega
  refine ⟨b3.1, b5.trans h.plain, b2 ▸ h.big, by omega, fun _ => ⟨b3, fun k hk j hj => ?_, fun d hd p hp => ?_, fun o => ?_⟩, by omega, by omega⟩
  · rw [← Nat.div_add_mod' j (sumLen J), cell k hk _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) _ (Nat.mod_lt _ pos), Nat.div_add_mod', Nat.succ_mul]
    exact Nat.add_le_add (g2 k hk j hj) (by split; exacts [(top _).1, Nat.zero_le _])
  · rw [cell _ (Nat.mod_lt _ e0) d hd _ (inside hp), sum_insert hi, add_comm, hx, ← ha]
    refine Nat.ModEq.add (congrArg (· % _) ?_) (g3 d hd p hp)
    rw [seedRow, mul_ite, mul_zero]
    by_cases c : t.val + d < rows J
    · have := words_pre hJ h0 c.le (by omega)
      have e : p < (lensFrom J t.val)[d]! ↔ (skipOf J + p) / each (isShort J) < (wordsFrom J t.val)[d]! := by
        rw [words_get c]
        by_cases r : rows J = 1
        · rw [h0 r, show d = 0 by omega, (single_units r).2]; exact iff_of_true hp (inside hp)
        by_cases c : J.«class».val = 2
        · have ⟨h1, h2⟩ := (hJ.single.resolve_left r).2.2 c
          have := lens_all (p := (3 ∣ ·)) (by simp) h2 t.val d
          simp only [skipOf, wordsIn_short c, short_iff.2 c, each, if_true]; omega
        · simp only [skipOf, wordsIn_long c, each_long c]; omega
      refine if_congr e.symm (congrArg (_ * z ·) ?_) rfl
      rw [← add_assoc, Nat.mul_add, add_assoc, Nat.div_add_mod, ← this]; omega
    · rw [words_past (by omega), lens_past (by omega)]; simp
  · obtain ⟨p1, p2⟩ := g4 o
    have r1 := hJ.single.resolve_right (by simp [o])
    have := words_sum hJ h0 ht
    have cnt : r.count.val = sumLen J := by
      rw [h1, h0 r1, ← pre_all (d := 1) (by simp [wordsFrom, lens_length]; omega), pre_succ, pre_zero, words_get (by omega), (single_units r1).2, zero_add, sumLen]
    have own (j) (hj : j < each (isShort J) * sumLen J) : (S'.plain.val.val[j]!).val =
        (S.plain.val.val[j]!).val + z (each (isShort J) * (J.«at».val / each (isShort J)) + j) := by
      have lt := Nat.div_lt_of_lt_mul hj
      have := b7 o _ lt _ (Nat.mod_lt j e0)
      rw [Nat.div_add_mod, h3 _ (cnt ▸ lt) _ (Nat.mod_lt j e0), Nat.mul_add, add_assoc, Nat.div_add_mod] at this
      rw [this, Nat.mod_eq_of_lt]
      have := p1 j hj
      have := (top (each (isShort J) * (J.«at».val / each (isShort J)) + j)).2.2
      omega
    refine ⟨fun j hj => by rw [own j hj, Nat.succ_mul]; exact Nat.add_le_add (p1 j hj) (top _).2.2, fun p hp => ?_⟩
    rw [own _ ((Nat.div_lt_iff_lt_mul e0).1 (inside hp) |>.trans_eq (mul_comm ..)), p2 p hp, sum_insert hi, add_comm, hx, seedRow, h0 r1, (single_units r1).2,
      if_pos hp, pre_zero, add_zero, ← add_assoc, skipOf, Nat.div_add_mod]

end Refine.SeedEngineFirm.Proof.Pass
