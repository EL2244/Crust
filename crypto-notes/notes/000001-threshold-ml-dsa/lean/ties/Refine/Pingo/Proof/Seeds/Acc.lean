import Refine.Pingo.Proof.Seeds.Defs
/-! # Sums of limbs over batches -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

/-- The limbs of all entries and elements. -/
abbrev extentOf (m : List ℕ) (n : ℕ) : ℕ := slot m m.length + 5 * n
/-- W holds the sums of the pieces of the streams st over the lanes in use, times the factors c. -/
def Acc (W : ℕ → ℤ) (bs : List seeds.Batch) (c : ℕ → ℤ) (st : ℕ → Masks.Stream) (m : List ℕ) (n : ℕ) : Prop :=
  (∀ a, |W a| ≤ 2 ^ 63 * across bs fun i => |c i|) ∧
  (∀ e < m.length, intAt W m e = across bs fun i => c i * Masks.read (m[e]! + 43) (st i) (place m e)) ∧
  ∀ k < n, elAt W m k = across bs fun i => c i * Masks.number (st i) (64 * span m k) 255

theorem Acc.nil {W c st m n} (h : ∀ a, W a = 0) : Acc W [] c st m n :=
  ⟨fun a => by simp [h, across], fun e _ => by simp [intAt, h, across], fun k _ => by
    simp only [elAt, five, h, across, List.map_nil, List.sum_nil, zero_mul, sum_const_zero]⟩
theorem slot_lt (m : List ℕ) {e : ℕ} (h : e < m.length) : slot m e + (if m[e]! ≤ 15 then 1 else 2) ≤ slot m m.length := by
  rw [← slot_succ m e h]; exact slot_mono m h le_rfl
theorem intAt_add {W W' : ℕ → ℤ} {L : ℕ → ℕ → ℤ} {c : ℕ → ℤ} {m : List ℕ} {N e : ℕ} (he : e < m.length) (hN : slot m m.length ≤ N)
    (h : ∀ a < N, W' a = W a + ∑ l ∈ range 4, c l * L l a) : intAt W' m e = intAt W m e + ∑ l ∈ range 4, c l * intAt (L l) m e := by
  have := slot_lt m he
  unfold intAt
  split_ifs at this ⊢
  · exact h _ (by omega)
  · rw [h _ (by omega), h _ (by omega)]; simp only [sum_range_succ, sum_range_zero]; ring
theorem five_add {W W' : ℕ → ℤ} {L : ℕ → ℕ → ℤ} {c : ℕ → ℤ} {a : ℕ}
    (h : ∀ i < 5, W' (a + i) = W (a + i) + ∑ l ∈ range 4, c l * L l (a + i)) :
    five W' a = five W a + ∑ l ∈ range 4, c l * five (L l) a := by
  unfold five
  rw [sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]]
  simp only [sum_range_succ, sum_range_zero]; ring
theorem Acc.snoc {W W' bs c st m n} {b : seeds.Batch} (h : Acc W bs c st m n) (L : ℕ → ℕ → ℤ) (hL : ∀ l a, |L l a| ≤ 2 ^ 63)
    (hc : ∀ l < 4, Cuts (L l) (st (idx b l)) m n) (hb : ∀ l < 4, 0 ≤ -live b l)
    (hW : ∀ a, W' a = W a + if a < extentOf m n then ∑ l ∈ range 4, -live b l * c (idx b l) * L l a else 0) :
    Acc W' (bs ++ [b]) c st m n := by
  have hW' : ∀ a < extentOf m n, W' a = W a + ∑ l ∈ range 4, -live b l * c (idx b l) * L l a := fun a ha => by rw [hW, if_pos ha]
  refine ⟨fun a => ?_, fun e he => ?_, fun k hk => ?_⟩
  · have pos : ∀ l ∈ range 4, 0 ≤ -live b l * |c (idx b l)| := fun l hl => mul_nonneg (hb l (mem_range.1 hl)) (abs_nonneg _)
    have : |∑ l ∈ range 4, -live b l * c (idx b l) * L l a| ≤ 2 ^ 63 * ∑ l ∈ range 4, -live b l * |c (idx b l)| := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hb l (mem_range.1 hl)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hL l a) (pos l hl)
    have h0 := sum_nonneg pos
    have h1 := h.1 a
    rw [hW, across_snoc, mul_add]
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    split_ifs
    · exact this
    · rw [abs_zero]; positivity
  · rw [intAt_add (c := fun l => -live b l * c (idx b l)) he (Nat.le_add_right _ _) hW', h.2.1 e he, across_snoc]
    exact congrArg _ (sum_congr rfl fun l hl => by rw [(hc l (mem_range.1 hl)).1 e he, mul_assoc])
  · rw [elAt, five_add (c := fun l => -live b l * c (idx b l)) (W := W) (L := L) fun i hi => hW' _ (by unfold extentOf; omega), across_snoc]
    exact congrArg₂ _ (h.2.2 k hk) (sum_congr rfl fun l hl => by rw [← elAt, (hc l (mem_range.1 hl)).2 k hk, mul_assoc])

theorem Fine.pos {s b} (h : Fine s b) : ∀ l < 4, 0 ≤ -live b l := fun l hl => by rcases (h l hl).2 with e | e <;> simp [e.1]
theorem Fine.wt {s b} (h : Fine s b) : ∀ l < 4, wt b l = -live b l * weightOf s (idx b l) := fun l hl => by
  rcases (h l hl).2 with e | e <;> simp [e.1, e.2]
theorem Fine.abs {s b} (h : Fine s b) : ∀ l < 4, |Sd.wt b l| = -live b l * |weightOf s (idx b l)| := fun l hl => by
  rw [h.wt l hl, abs_mul, abs_of_nonneg (h.pos l hl)]
theorem across_take_le {s} {bs : List seeds.Batch} (h : ∀ b ∈ bs, Fine s b) (g : ℕ → ℤ) (hg : ∀ i, 0 ≤ g i) (k : ℕ) :
    across (bs.take k) g ≤ across bs g := by
  conv_rhs => rw [← List.take_append_drop k bs]
  simp only [across, List.map_append, List.sum_append, le_add_iff_nonneg_right]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  exact sum_nonneg fun l hl => mul_nonneg ((h b (List.mem_of_mem_drop hb)).pos l (mem_range.1 hl)) (hg _)
theorem Batched.weight_le {s p bs} (h : Batched s p bs) (hs : Wf s) (k : ℕ) : across (bs.take k) (fun i => |weightOf s i|) < 2 ^ 64 := by
  refine lt_of_le_of_lt ((across_take_le h.1 _ (fun _ => abs_nonneg _) k).trans ?_) hs.total
  rw [h.2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
theorem Batched.count_le {s p bs} (h : Batched s p bs) (hs : Wf s) (k : ℕ) : across (bs.take k) (fun _ => |(1 : ℤ)|) ≤ 2 ^ 16 := by
  refine (across_take_le h.1 _ (fun _ => abs_nonneg _) k).trans ?_
  rw [h.2]
  have := (card_filter_le (range s.sets.length) p).trans (by simpa using hs.count : #(range s.sets.length) ≤ 2 ^ 16)
  simp only [abs_one, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast this

theorem read_shift (k : ℕ) (st : Masks.Stream) (d o : ℕ) : Masks.read k (fun b => st (d + b)) o = Masks.read k st (d + o) := by
  simp only [Masks.read, Masks.ones, Masks.number, Nat.add_assoc]
theorem number_shift (st : Masks.Stream) (d o n : ℕ) : Masks.number (fun b => st (d + b)) o n = Masks.number st (d + o) n := by
  simp only [Masks.number, Nat.add_assoc]
theorem prefix_even {m : List ℕ} {u : ℕ} (hu : u ≤ m.length) (h : ∀ e < u, m[e]! = 9) :
    ∀ e ≤ u, slot m e = e ∧ place m e = 136 * e := by
  intro e he
  induction e with
  | zero => simp [slot, place]
  | succ e ih => rw [slot_succ _ _ (by omega), place_succ _ _ (by omega), h e (by omega), (ih (by omega)).1, (ih (by omega)).2]; simp; ring
theorem split_at (m : List ℕ) (u e : ℕ) : slot m (u + e) = slot m u + slot (m.drop u) e ∧ place m (u + e) = place m u + place (m.drop u) e := by
  simp [slot, place, List.take_add]
/-- Leading pieces of the size 9 in whole blocks, and then the rest. -/
theorem Cuts.join {L st} {m : List ℕ} {n q : ℕ} (hu : 8 * q ≤ m.length) (h : ∀ e < 8 * q, m[e]! = 9)
    (h1 : ∀ e < 8 * q, L e = Masks.read 52 st (136 * e)) (h2 : Cuts (fun i => L (8 * q + i)) (fun b => st (1088 * q + b)) (m.drop (8 * q)) n) :
    Cuts L st m n := by
  obtain ⟨a1, a2⟩ := prefix_even hu h _ le_rfl
  have len : (m.drop (8 * q)).length = m.length - 8 * q := List.length_drop
  refine ⟨fun e he => ?_, fun k hk => ?_⟩
  · by_cases c : e < 8 * q
    · obtain ⟨b1, b2⟩ := prefix_even hu h e c.le
      rw [intAt, h e c, b1, b2, if_pos (by norm_num), h1 e c]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      have := h2.1 d (by omega)
      have g : (m.drop (8 * q))[d]! = m[8 * q + d]! := by simp [List.getElem!_eq_getElem?_getD]
      rw [intAt, read_shift, g] at this
      rw [intAt, (split_at m _ d).1, (split_at m _ d).2, a1, a2, show 136 * (8 * q) = 1088 * q by ring, ← this]
      simp only [Nat.add_assoc]
  · have := h2.2 k hk
    have e : m.length = 8 * q + (m.drop (8 * q)).length := by omega
    obtain ⟨s1, s2⟩ := split_at m (8 * q) (m.drop (8 * q)).length
    rw [← e, a1] at s1; rw [← e, a2] at s2
    rw [number_shift] at this
    rw [elAt, s1, show 64 * span m k = 1088 * q + 64 * span (m.drop (8 * q)) k by unfold span; omega, ← this]
    simp only [elAt, five, Nat.add_assoc]

end Sd
end Refine.Pingo
