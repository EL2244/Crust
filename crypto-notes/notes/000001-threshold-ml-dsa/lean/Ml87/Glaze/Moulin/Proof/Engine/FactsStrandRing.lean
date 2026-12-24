import Ml87.Glaze.Moulin.Proof.Engine.FactsCo
-- A copy of `Moulin.Proof.Engine.FactsStrandRing`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {ι : Type} {d e j k : ℕ} {x y u : O}

theorem pos_of_dvd16384 (hd : d ∣ 16384) : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
theorem sum_range_div_mod {M : Type} [AddCommMonoid M] (hd : d ∣ 16384) (g : ℕ → M) :
    ∑ j ∈ range d, ∑ m ∈ range (16384 / d), g (d * m + j) = ∑ i ∈ range 16384, g i := by
  have h0 := pos_of_dvd16384 hd
  rw [← sum_product']
  refine sum_bij' (fun p _ => d * p.2 + p.1) (fun i _ => (i % d, i / d)) (fun p hp => ?_) (fun i hi => ?_)
    (fun p hp => ?_) (fun i _ => ?_) (fun _ _ => rfl)
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [mem_range] at h1 h2 ⊢
    calc d * p.2 + p.1 < d * p.2 + d := by omega
      _ = d * (p.2 + 1) := by ring
      _ ≤ d * (16384 / d) := Nat.mul_le_mul_left _ h2
      _ = 16384 := Nat.mul_div_cancel' hd
  · rw [mem_range] at hi
    exact mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ h0), mem_range.2 (Nat.div_lt_div_of_lt_of_dvd hd hi)⟩
  · obtain ⟨h1, -⟩ := mem_product.1 hp
    rw [mem_range] at h1
    ext
    · exact (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt h1)
    · exact (Nat.mul_add_div h0 _ _).trans (by rw [Nat.div_eq_of_lt h1, add_zero])
  · exact Nat.div_add_mod i d
theorem co_Z_pow_mul_of (hd : d ∣ 16384) (hy : ∀ m, ¬ d ∣ m → co y m = 0) {i n : ℕ} (hi : i < d) (hn : n < 16384) :
    co (Z ^ i * y) n = if i = n % d then co y (n - i) else 0 := by
  have hle : d ≤ 16384 := Nat.le_of_dvd (by norm_num) hd
  rw [co_Z_pow_mul (by omega) y hn]
  split_ifs with h1 h2 h2
  · rfl
  · apply hy; intro h; apply h2
    have := (Nat.modEq_iff_dvd' h1).2 h
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at this; exact this
  · exfalso; rw [h2] at h1; exact h1 (Nat.mod_le _ _)
  · rw [hy, neg_zero]; intro h
    obtain ⟨b, hb⟩ := hd
    have h' : d ∣ n + d * b - i := by rwa [← hb]
    have := (Nat.modEq_iff_dvd' (by omega)).2 h'
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.add_mul_mod_self_left] at this
    exact h2 this

theorem co_strand (hd : d ∣ 16384) (j : ℕ) (x : O) (i : ℕ) :
    co (strand d j x) i = if d ∣ i ∧ i < 16384 then co x (i + j) else 0 := by
  have h0 := pos_of_dvd16384 hd
  rw [strand, co_poly]
  by_cases hi : d ∣ i
  · have hlt : i / d < 16384 / d ↔ i < 16384 := by
      obtain ⟨a, rfl⟩ := hi; obtain ⟨b, hb⟩ := hd
      rw [hb, Nat.mul_div_cancel_left _ h0, Nat.mul_div_cancel_left _ h0, Nat.mul_lt_mul_left h0]
    simp only [hi, true_and, hlt, Nat.mul_div_cancel' hi]
  · simp [hi]
theorem In_iff (hd : d ∣ 16384) : In d x ↔ ∀ i, ¬ d ∣ i → co x i = 0 := by
  constructor
  · intro h i hi; rw [← h, co_strand hd]; simp [hi]
  · intro h; refine ext_co fun i hi => ?_
    rw [co_strand hd]; by_cases h' : d ∣ i
    · simp [h', hi]
    · simp [h', h i h']
theorem In_strand (hd : d ∣ 16384) (j : ℕ) (x : O) : In d (strand d j x) :=
  (In_iff hd).2 fun i hi => by rw [co_strand hd]; simp [hi]
theorem In_poly (hd : d ∣ 16384) (v : ℕ → ℤ) : In d (poly d v) :=
  (In_iff hd).2 fun i hi => by rw [co_poly]; simp [hi]
theorem sum_strand (hd : d ∣ 16384) (x : O) : ∑ j ∈ range d, Z ^ j * strand d j x = x := by
  refine ext_co fun n hn => ?_
  have h0 := pos_of_dvd16384 hd
  rw [co_sum, sum_congr rfl fun j hj => co_Z_pow_mul_of hd ((In_iff hd).1 (In_strand hd j x)) (mem_range.1 hj) hn,
    sum_ite_eq' (range d) (n % d), if_pos (mem_range.2 (Nat.mod_lt _ h0)), co_strand hd]
  have : d ∣ n - n % d := Nat.dvd_sub_mod n
  rw [if_pos ⟨this, by omega⟩, Nat.sub_add_cancel (Nat.mod_le _ _)]
theorem strand_sum (hd : d ∣ 16384) (y : ℕ → O) (hy : ∀ i < d, In d (y i)) (hj : j < d) :
    strand d j (∑ i ∈ range d, Z ^ i * y i) = y j := by
  refine ext_co fun n hn => ?_
  rw [co_strand hd]
  by_cases hdn : d ∣ n
  · have hnj : n + j < 16384 := by
      obtain ⟨a, rfl⟩ := hdn; obtain ⟨b, hb⟩ := hd
      have : a < b := by
        rw [hb] at hn; exact (Nat.mul_lt_mul_left (pos_of_dvd16384 ⟨b, hb⟩)).1 hn
      have : d * a + d ≤ d * b := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
      omega
    have hmod : (n + j) % d = j := by obtain ⟨a, rfl⟩ := hdn; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [if_pos ⟨hdn, hn⟩, co_sum, sum_congr rfl fun i hi =>
      co_Z_pow_mul_of hd ((In_iff hd).1 (hy i (mem_range.1 hi))) (mem_range.1 hi) hnj, hmod,
      sum_ite_eq' (range d) j, if_pos (mem_range.2 hj), Nat.add_sub_cancel]
  · rw [if_neg fun h => hdn h.1, (In_iff hd).1 (hy j hj) n hdn]
theorem strand_add (d j : ℕ) (x y : O) : strand d j (x + y) = strand d j x + strand d j y := by
  simp only [strand, co_add]; exact poly_add d _ _
theorem strand_smul (d j : ℕ) (a : ℤ) (x : O) : strand d j (a • x) = a • strand d j x := by
  simp only [strand, co_smul]; exact poly_smul d a _

theorem In_all (x : O) : In 1 x := (In_iff (one_dvd _)).2 fun i h => absurd (one_dvd i) h
theorem In_zero (hd : d ∣ 16384) : In d 0 := (In_iff hd).2 fun i _ => co_zero i
theorem In_one (hd : d ∣ 16384) : In d 1 :=
  (In_iff hd).2 fun i hi => by rw [co_one, if_neg]; rintro rfl; exact hi (dvd_zero d)
theorem In_intCast (hd : d ∣ 16384) (a : ℤ) : In d (a : O) :=
  (In_iff hd).2 fun i hi => by rw [co_intCast, if_neg]; rintro rfl; exact hi (dvd_zero d)
theorem In.add (hd : d ∣ 16384) (hx : In d x) (hy : In d y) : In d (x + y) :=
  (In_iff hd).2 fun i hi => by rw [co_add, (In_iff hd).1 hx i hi, (In_iff hd).1 hy i hi, add_zero]
theorem In.neg (hd : d ∣ 16384) (hx : In d x) : In d (-x) :=
  (In_iff hd).2 fun i hi => by rw [co_neg, (In_iff hd).1 hx i hi, neg_zero]
theorem In.sub (hd : d ∣ 16384) (hx : In d x) (hy : In d y) : In d (x - y) :=
  (In_iff hd).2 fun i hi => by rw [co_sub, (In_iff hd).1 hx i hi, (In_iff hd).1 hy i hi, sub_zero]
theorem In.smul (hd : d ∣ 16384) (a : ℤ) (hx : In d x) : In d (a • x) :=
  (In_iff hd).2 fun i hi => by rw [co_smul, (In_iff hd).1 hx i hi, mul_zero]
theorem In.mul (hd : d ∣ 16384) (hx : In d x) (hy : In d y) : In d (x * y) := by
  refine (In_iff hd).2 fun i hi => ?_
  by_cases hlt : i < 16384
  · rw [Facts.co_eq, Facts.c_mul x y hlt]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    by_cases ha : d ∣ a
    · by_cases hb : d ∣ b
      · have h1 : a + b ≠ i := fun h => hi (h ▸ dvd_add ha hb)
        have h2 : a + b ≠ i + 16384 := fun h => hi ((Nat.dvd_add_iff_left hd).2 (h ▸ dvd_add ha hb))
        rw [if_neg h1, if_neg h2, sub_zero, mul_zero]
      · rw [show Facts.c y b = 0 from (In_iff hd).1 hy b hb, mul_zero, zero_mul]
    · rw [show Facts.c x a = 0 from (In_iff hd).1 hx a ha, zero_mul, zero_mul]
  · exact co_eq_zero _ (not_lt.1 hlt)
theorem In_sum (hd : d ∣ 16384) (s : Finset ι) (f : ι → O) (h : ∀ i ∈ s, In d (f i)) : In d (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using In_zero hd
  | cons a s ha ih =>
    rw [sum_cons]
    exact (h a (mem_cons_self a s)).add hd (ih fun i hi => h i (mem_cons_of_mem hi))
theorem In_Z_pow (hd : d ∣ 16384) (h : d ∣ k) : In d (Z ^ k) := by
  have hr : d ∣ k % 16384 := (Nat.dvd_mod_iff hd).2 h
  have hZ : In d (Z ^ (k % 16384)) := (In_iff hd).2 fun i hi => by
    rw [co_Z_pow (Nat.mod_lt _ (by norm_num)), if_neg]; rintro rfl; exact hi hr
  rw [← Nat.div_add_mod k 16384, pow_add, pow_mul, Z_pow_16384]
  rcases neg_one_pow_eq_or O (k / 16384) with h1 | h1 <;> rw [h1]
  · rwa [one_mul]
  · rw [neg_one_mul]; exact hZ.neg hd
theorem In.mono (he : e ∣ 16384) (hde : d ∣ e) (hx : In e x) : In d x :=
  (In_iff (hde.trans he)).2 fun i hi => (In_iff he).1 hx i fun h => hi (hde.trans h)
theorem In.onCo (hd : d ∣ 16384) {f : ℤ → ℤ} (hf : f 0 = 0) (hx : In d x) : In d (Engine.onCo f x) :=
  (In_iff hd).2 fun i hi => by rw [co_onCo, (In_iff hd).1 hx i hi, hf, ite_self]
theorem strand_mul (hd : d ∣ 16384) (hj : j < d) (hy : In d y) (x : O) : strand d j (y * x) = y * strand d j x := by
  have h : y * x = ∑ i ∈ range d, Z ^ i * (y * strand d i x) := by
    conv_lhs => rw [← sum_strand hd x, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [h, strand_sum hd (fun i => y * strand d i x) (fun i _ => hy.mul hd (In_strand hd i x)) hj]
end Moulin.Engine
