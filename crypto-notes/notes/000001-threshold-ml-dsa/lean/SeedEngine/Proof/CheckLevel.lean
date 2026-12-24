import SeedEngine.Proof.CheckRing

/-! # A level of the check, Open and the last mask -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Polynomial
open scoped ENNReal

namespace Check
variable {σ Λ : Type} [CommRing Λ] {ν : ℕ → Λ}

theorem lag_eq (ν : ℕ → Λ) (b m : ℕ) (z : Λ) : lag ν b m z = wt (range b) ν m z := rfl

theorem apart_range (h : Nodes ν) {n : ℕ} (hn : n ≤ 15) : Apart (range n) ν := fun i hi j hj =>
  h i ((mem_range.1 hi).trans_le hn) j ((mem_range.1 hj).trans_le hn)

/-- A weight is a unit at a coin that meets no node. -/
theorem isUnit_lag (h : Nodes ν) {n m : ℕ} (hn : n ≤ 15) (hm : m < n) {z : Λ} (hz : ¬ Meets ν z) : IsUnit (lag ν n m z) :=
  isUnit_wt (apart_range h hn) (mem_range.2 hm) fun j hj => by_contra fun c => hz ⟨j, (mem_range.1 hj).trans_le hn, c⟩

/-- At node `m` the folded vector is block `m`. -/
theorem fold_node (h : Nodes ν) {b m : ℕ} (hb : b ≤ 15) (hm : m < b) (B : ℕ) (X : ℕ → Λ) (k : ℕ) :
    fold ν b B X (ν m) k = X (m * B + k) :=
  sum_wt_at (apart_range h hb) (mem_range.2 hm) fun m => X (m * B + k)

theorem sum_blocks {M : Type} [AddCommMonoid M] (b B : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (b * B), f i = ∑ m ∈ range b, ∑ k ∈ range B, f (m * B + k) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The parts at the first `b` nodes sum to the inner product of the claim. -/
theorem sum_part_nodes (h : Nodes ν) {b : ℕ} (hb : b ≤ 15) (B : ℕ) (c : Triple σ Λ) (s : σ) :
    ∑ m ∈ range b, c.part ν b B (ν m) s = inner (b * B) (c.X s) (c.Y s) := by
  rw [inner, sum_blocks]
  refine sum_congr rfl fun m hm => ?_
  simp only [Triple.part, inner, fold_node h hb (mem_range.1 hm)]

/-- A part is a polynomial of degree at most `2b - 2` in the coin. -/
theorem part_poly (ν : ℕ → Λ) (b B : ℕ) (c : Triple σ Λ) (s : σ) :
    ∃ G : Λ[X], G.natDegree ≤ 2 * b - 2 ∧ ∀ z, G.eval z = c.part ν b B z s := by
  refine ⟨∑ k ∈ range B, through (range b) ν (fun m => c.X s (m * B + k)) * through (range b) ν (fun m => c.Y s (m * B + k)),
    natDegree_sum_le_of_forall_le _ _ fun k _ => natDegree_mul_le.trans ?_, fun z => ?_⟩
  · refine (add_le_add (natDegree_through ..) (natDegree_through ..)).trans ?_
    rw [card_range]; omega
  · simp only [eval_finsetSum, eval_mul, eval_through]; rfl

/-- A part is fixed by its values at the first `2b - 1` nodes. -/
theorem part_interpolate (h : Nodes ν) {b : ℕ} (h1 : 1 ≤ b) (h8 : b ≤ 8) (B : ℕ) (c : Triple σ Λ) (z : Λ) (s : σ) :
    c.part ν b B z s = ∑ m ∈ range (2 * b - 1), lag ν (2 * b - 1) m z * c.part ν b B (ν m) s := by
  obtain ⟨G, hd, hG⟩ := part_poly ν b B c s
  simp only [← hG]
  exact (interpolate (apart_range h (by omega)) (by rw [card_range]; omega) z).symm

theorem sum_range_split {M : Type} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n) (f : ℕ → M) :
    ∑ m ∈ range n, f m = f 0 + ∑ m ∈ Ico 1 n, f m := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hn]
end Check
open Check

theorem levelError : LevelError := by
  intro σ Λ _ _ ν h b B h1 h8 c s₀ g z δ
  have e0 (s : σ) : c.part ν b B (ν 0) s = inner (b * B) (c.X s) (c.Y s) - ∑ m ∈ Ico 1 b, c.part ν b B (ν m) s := by
    rw [← sum_part_nodes h (by omega), sum_range_split h1, add_sub_cancel_right]
  have e1 (s : σ) : inner B ((c.next ν b B s₀ g z).X s) ((c.next ν b B s₀ g z).Y s) =
      lag ν (2 * b - 1) 0 z * (inner (b * B) (c.X s) (c.Y s) - ∑ m ∈ Ico 1 b, c.part ν b B (ν m) s) +
        ∑ m ∈ Ico 1 (2 * b - 1), lag ν (2 * b - 1) m z * c.part ν b B (ν m) s := by
    rw [← e0, ← sum_range_split (n := 2 * b - 1) (by omega) fun m => lag ν (2 * b - 1) m z * c.part ν b B (ν m) s]
    exact part_interpolate h h1 h8 B c z s
  simp only [Triple.error, e1, δ]
  simp only [Triple.next, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true, mul_sub, ← mul_sum]
  rw [sum_comm (s := univ) (t := Ico 1 b), sum_comm (s := univ) (t := Ico 1 (2 * b - 1))]
  simp only [← mul_sum]
  ring

namespace Check
variable {σ Λ : Type} [Fintype σ] [CommRing Λ] {ν : ℕ → Λ}

/-- The values of `G - G'` at the nodes. -/
def gap (ν : ℕ → Λ) (b B : ℕ) (c : Triple σ Λ) (g : ℕ → Λ) (m : ℕ) : Λ :=
  if m = 0 then c.error (b * B) - ∑ m ∈ Ico 1 b, (∑ s, c.part ν b B (ν m) s - g m) else ∑ s, c.part ν b B (ν m) s - g m

/-- The new error is the value at the coin of the polynomial through the gaps. -/
theorem error_next (h : Nodes ν) {b : ℕ} (h1 : 1 ≤ b) (h8 : b ≤ 8) (B : ℕ) (c : Triple σ Λ) (s₀ : σ) (g : ℕ → Λ) (z : Λ) :
    (c.next ν b B s₀ g z).error B = (through (range (2 * b - 1)) ν (gap ν b B c g)).eval z := by
  rw [levelError σ Λ ν h b B h1 h8, eval_through, sum_range_split (by omega)]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [gap, if_neg (by have := (mem_Ico.1 hm).1; omega), lag_eq]

/-- True kept values scale the error by the weight of node 0. So they keep an error of zero. -/
theorem error_next_true (h : Nodes ν) {b : ℕ} (h1 : 1 ≤ b) (h8 : b ≤ 8) (B : ℕ) (c : Triple σ Λ) (s₀ : σ) {g : ℕ → Λ}
    (hg : ∀ m ∈ Ico 1 (2 * b - 1), g m = ∑ s, c.part ν b B (ν m) s) (z : Λ) :
    (c.next ν b B s₀ g z).error B = lag ν (2 * b - 1) 0 z * c.error (b * B) := by
  rw [levelError σ Λ ν h b B h1 h8, sum_eq_zero, sum_eq_zero, sub_zero, add_zero]
  · exact fun m hm => by simp only [hg m hm, sub_self, mul_zero]
  · exact fun m hm => by simp only [hg m (Ico_subset_Ico_right (by omega) hm), sub_self]

/-- The polynomial through the gaps is not zero if the error is not zero or a kept value is false. -/
theorem through_gap_ne_zero (h : Nodes ν) {b : ℕ} (h1 : 1 ≤ b) (h8 : b ≤ 8) (B : ℕ) (c : Triple σ Λ) (g : ℕ → Λ)
    (hc : c.error (b * B) ≠ 0 ∨ ∃ m ∈ Ico 1 (2 * b - 1), g m ≠ ∑ s, c.part ν b B (ν m) s) :
    through (range (2 * b - 1)) ν (gap ν b B c g) ≠ 0 := by
  intro e
  have z (m : ℕ) (hm : m < 2 * b - 1) : gap ν b B c g m = 0 := by
    rw [← sum_wt_at (apart_range h (n := 2 * b - 1) (by omega)) (mem_range.2 hm) (gap ν b B c g), ← eval_through, e, eval_zero]
  have hg (m : ℕ) (hm : m ∈ Ico 1 (2 * b - 1)) : ∑ s, c.part ν b B (ν m) s - g m = 0 := by
    have := z m (mem_Ico.1 hm).2
    rwa [gap, if_neg (by have := (mem_Ico.1 hm).1; omega)] at this
  rcases hc with hc | ⟨m, hm, hc⟩
  · have := z 0 (by omega)
    rw [gap, if_pos rfl, sum_eq_zero fun m hm => hg m (Ico_subset_Ico_right (by omega) hm), sub_zero] at this
    exact hc this
  · exact hc (sub_eq_zero.1 (hg m hm)).symm

/-- A level with `b` blocks is sound with the count `2b - 2`. -/
theorem level_sound [IsLocalRing Λ] [Fintype Λ] (h : Nodes ν) {b : ℕ} (h1 : 1 ≤ b) (h8 : b ≤ 8) (B : ℕ) (c : Triple σ Λ)
    (s₀ : σ) (g : ℕ → Λ) (hc : c.error (b * B) ≠ 0 ∨ ∃ m ∈ Ico 1 (2 * b - 1), g m ≠ ∑ s, c.part ν b B (ν m) s) :
    mean (unif Λ) (fun z => ind ((c.next ν b B s₀ g z).error B = 0)) ≤ (2 * b - 2 : ℕ) / residues Λ := by
  simp only [error_next h h1 h8]
  exact fewRoots Λ _ _ (through_gap_ne_zero h h1 h8 B c g hc) ((natDegree_through ..).trans (by rw [card_range]; omega))

theorem sum_tested_some (c : Triple σ Λ) (x : σ → Λ) (t : σ) : ∑ s, c.tested x (some t) s = c.X t 0 - x t := by
  simp [Triple.tested]

theorem sum_tested_none (c : Triple σ Λ) (x : σ → Λ) :
    ∑ s, c.tested x none s = c.error 1 - ∑ s, (c.X s 0 - x s) * c.Y s 0 := by
  simp only [Triple.tested, Triple.error, inner, sum_range_one, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- All tested wires are zero exactly if the error is zero and all replies of Open are true. -/
theorem tested_eq_zero_iff (c : Triple σ Λ) (x : σ → Λ) :
    (∀ i, ∑ s, c.tested x i s = 0) ↔ c.error 1 = 0 ∧ ∀ s, x s = c.X s 0 := by
  refine ⟨fun h => ?_, fun ⟨h0, hx⟩ i => ?_⟩
  · have hx (s : σ) : c.X s 0 - x s = 0 := sum_tested_some c x s ▸ h (some s)
    exact ⟨by simpa [sum_tested_none, hx] using h none, fun s => (sub_eq_zero.1 (hx s)).symm⟩
  · cases i <;> simp [sum_tested_none, sum_tested_some, hx, h0]
end Check

theorem levelSound : LevelSound := fun _ Λ _ _ _ _ _ h b B h1 h8 c s₀ g hc =>
  (level_sound h h1 h8 B c s₀ g hc).trans (by
    gcongr
    exact_mod_cast (by omega : 2 * b - 2 ≤ 14))

theorem openIdeal : OpenIdeal := by
  intro σ Λ _ _ c x
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨_ | t, rfl⟩
    · simp only [sum_tested_none]
      exact sub_mem (Ideal.subset_span (Set.mem_insert _ _)) (sum_mem fun s _ =>
        Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨s, rfl⟩)))
    · simp only [sum_tested_some]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨t, rfl⟩)
  · have hs (s : σ) : c.X s 0 - x s ∈ Ideal.span (Set.range fun i => ∑ s, c.tested x i s) :=
      Ideal.subset_span ⟨some s, sum_tested_some c x s⟩
    rintro _ (rfl | ⟨s, rfl⟩)
    · rw [← sub_add_cancel (c.error 1) (∑ s, (c.X s 0 - x s) * c.Y s 0)]
      exact add_mem (Ideal.subset_span ⟨none, sum_tested_none c x⟩) (sum_mem fun s _ => Ideal.mul_mem_right _ _ (hs s))
    · exact hs s

namespace Check
variable {σ Λ : Type} [CommRing Λ] {ν : ℕ → Λ}

/-- The weight of entry `n` in the last entry after all levels. It reads the coins only. -/
def reach (ν : ℕ → Λ) : (bs : List ℕ) → (ℕ → Λ) → ℕ → Λ
  | [], _, _ => 1
  | b :: bs, z, n => lag ν b (n / bs.prod) (z 0) * reach ν bs (fun i => z (i + 1)) (n % bs.prod)

/-- A vector after all levels. -/
def folds (ν : ℕ → Λ) : (bs : List ℕ) → (ℕ → Λ) → (ℕ → Λ) → ℕ → Λ
  | [], _, X => X
  | b :: bs, z, X => folds ν bs (fun i => z (i + 1)) (fold ν b bs.prod X (z 0))

theorem levels_X (ν : ℕ → Λ) (s₀ : σ) (bs : List ℕ) (c : Triple σ Λ) (step : ℕ → (ℕ → Λ) × Λ) (s : σ) :
    (Triple.levels ν s₀ bs c step).X s = folds ν bs (fun i => (step i).2) (c.X s) := by
  induction bs generalizing c step with
  | nil => rfl
  | cons b bs ih => exact ih ..

theorem levels_Y (ν : ℕ → Λ) (s₀ : σ) (bs : List ℕ) (c : Triple σ Λ) (step : ℕ → (ℕ → Λ) × Λ) (s : σ) :
    (Triple.levels ν s₀ bs c step).Y s = folds ν bs (fun i => (step i).2) (c.Y s) := by
  induction bs generalizing c step with
  | nil => rfl
  | cons b bs ih => exact ih ..

/-- The last entry is a weighted sum of the entries below the product of the block counts. -/
theorem folds_zero (ν : ℕ → Λ) (bs : List ℕ) (z X : ℕ → Λ) : folds ν bs z X 0 = ∑ n ∈ range bs.prod, reach ν bs z n * X n := by
  induction bs generalizing z X with
  | nil => simp [folds, reach]
  | cons b bs ih =>
    rw [folds, ih, List.prod_cons, sum_blocks, sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [fold, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have hk := mem_range.1 hk
    rw [reach, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk, add_comm (m * _) k,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
    ring

/-- If no coin meets a node, each weight is a unit. -/
theorem isUnit_reach (h : Nodes ν) {bs : List ℕ} (hb : ∀ b ∈ bs, b ≤ 15) {z : ℕ → Λ} (hz : ∀ i < bs.length, ¬ Meets ν (z i))
    {n : ℕ} (hn : n < bs.prod) : IsUnit (reach ν bs z n) := by
  induction bs generalizing z n with
  | nil => exact isUnit_one
  | cons b bs ih =>
    rw [List.prod_cons] at hn
    have pos : 0 < bs.prod := Nat.pos_of_ne_zero fun e => by simp [e] at hn
    exact (isUnit_lag h (hb b (by simp)) ((Nat.div_lt_iff_lt_mul pos).2 hn) (hz 0 (by simp))).mul
      (ih (fun b' h' => hb b' (by simp [h'])) (fun i hi => hz (i + 1) (by simpa using hi)) (Nat.mod_lt _ pos))

/-- A change of one entry moves the last entry by the weight of this entry. -/
theorem folds_update (ν : ℕ → Λ) (bs : List ℕ) (z X : ℕ → Λ) {n : ℕ} (hn : n < bs.prod) (u : Λ) :
    folds ν bs z (update X n (X n + u)) 0 = folds ν bs z X 0 + reach ν bs z n * u := by
  rw [folds_zero, folds_zero, ← add_sum_erase _ _ (mem_range.2 hn), ← add_sum_erase _ _ (mem_range.2 hn), update_self,
    sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
  ring
end Check

theorem lastMask : LastMask := by
  intro σ Λ _ ν h s₀ bs hb n hn z hz
  refine ⟨(isUnit_reach h (fun b m => (hb b m).2.trans (by norm_num)) hz hn).unit, fun c u g g' Z' => ⟨fun s => ?_, funext fun s => ?_⟩⟩
  · simp only [levels_X, IsUnit.unit_spec]
    exact folds_update ν bs z (c.X s) hn (u s)
  · simp only [levels_Y]

end SeedEngine.Proof
