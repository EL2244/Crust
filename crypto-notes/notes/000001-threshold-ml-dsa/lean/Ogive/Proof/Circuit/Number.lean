import Ogive.Proof.Circuit.Parts
/-! # Lines 1 to 6 of Kit on plain bits -/
noncomputable section
namespace Ogive.Wires.Point
open Classical Finset Function Common
variable (e : Point) (k : ℕ)

/-- The leading ones among n random wires from k on. -/
def run (k n : ℕ) : ℕ := ones fun i : Fin n => decide (e.x (k + i) = 1)
theorem pre_run {n j : ℕ} (h : j ≤ n) : pre (fun i => e.x (k + i)) j = bit (j ≤ e.run k n) := pre_ones n _ j h
theorem sum_blocks (n : ℕ) (F : ℕ → ZMod 2) : ∑ b ∈ range n, ∑ j ∈ range 8, F (8 * b + j) = ∑ i ∈ range (8 * n), F i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih, mul_add_one, sum_range_add]
theorem pre_add (y : ℕ → ZMod 2) (a b : ℕ) : pre y a * pre (fun i => y (a + i)) b = pre y (a + b) := (prod_range_add ..).symm
theorem keep_wp (thr : List ℕ) (m : List Wire) : e.Wp (Coin thr m) k fun w k' => k' = k + 80 ∧ ∀ X, (∀ f, e.ev (Table m f) = bit (f X)) →
    e.ev w = bit (e.run k 80 < 80 ∧ (thr.getD X 0).testBit (79 - e.run k 80)) := by
  let y i := e.x (k + i)
  let T i := e.ev (Table m fun X => (thr.getD X 0).testBit (79 - i))
  refine (Wp.each (0, 0) 8 (fun b (v : Wire × Wire) k₀ => e.ev v.2 = pre (fun i => e.x (k₀ + i)) 8 ∧
      e.ev v.1 = ∑ j ∈ range 8, (pre (fun i => e.x (k₀ + i)) j + pre (fun i => e.x (k₀ + i)) (j + 1)) * T (8 * b + j))
    (fun b k₀ => (e.prefix_wp k₀ 8).bind fun p _ => (Wp.dot _).bind fun v _ => Wp.ret ?_) 10 k).bind fun blocks k₁ =>
    (Wp.fold (fun j (bef : List Wire) k' => k' = k₁ ∧ bef.length = j + 1 ∧ ((∀ b < 10, e.ev (At (blocks.map (·.2)) b) = pre (fun i => y (8 * b + i)) 8) →
      ∀ i < j + 1, e.ev (At bef i) = pre y (8 * i))) 9 (fun bef j k' => (Wp.one _ _).bind fun c _ => Wp.ret ?_) 8 1 _ k₁).bind fun bef' _ =>
    (Wp.dot _).bind fun v' _ => Wp.ret ?_
  · rintro ⟨v, rfl⟩ h
    obtain ⟨rfl, q⟩ := h (by norm_num)
    refine ⟨rfl, q 8 (by norm_num), ?_⟩
    rw [v, List.map_map, sum_map_range]
    exact sum_congr rfl fun j hj => by have := mem_range.1 hj; simp only [comp, ev_add, q j (by omega), q (j + 1) (by omega), T, Nat.sub_sub]
  · rintro ⟨c, rfl⟩ hj ⟨rfl, len, h⟩
    exact ⟨rfl, by simp [len], fun f => e.concat len (h f) (by rw [c, h f j j.lt_succ_self, f j (by omega), pre_add, mul_add_one])⟩
  · rintro ⟨v, rfl⟩ h ⟨rfl, len, blk⟩
    have get {b} (hb : b < 10) (f : Wire × Wire → Wire) : At (blocks.map f) b = f (blocks.getD b (0, 0)) := by
      rw [At, List.getD_eq_getElem _ _ (by simpa [len]), List.getD_eq_getElem _ _ (len ▸ hb), List.getElem_map]
    have full : ∀ b < 10, e.ev (At (blocks.map (·.2)) b) = pre (fun i => y (8 * b + i)) 8 := fun b hb => by
      simp only [get hb, (blk b hb).1, y, add_assoc]
    obtain ⟨rfl, -, bef⟩ := h le_rfl ⟨rfl, rfl, fun f i hi => by
      interval_cases i
      exacts [rfl, (f 0 (by norm_num)).trans (by simp)]⟩
    refine ⟨rfl, fun X hX => ?_⟩
    have one : ∀ b < 10, e.ev (At bef' b) * e.ev (At (blocks.map (·.1)) b) = ∑ j ∈ range 8, bit (8 * b + j = e.run k 80) * T (8 * b + j) := fun b hb => by
      rw [bef full b hb, get hb, (blk b hb).2, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      simp only [add_assoc k]
      rw [← mul_assoc, mul_add, pre_add y, pre_add y, e.pre_run k (n := 80) (by omega), e.pre_run k (n := 80) (by omega), ← add_assoc, bit_step]
    have all : e.ev (At (blocks.map (·.1)) 0 + v') = ∑ b ∈ range 10, e.ev (At bef' b) * e.ev (At (blocks.map (·.1)) b) := by
      rw [ev_add, v, sum_range_succ', bef full 0 (by norm_num), List.range'_eq_map_range, List.map_map, List.map_map, sum_map_range, add_comm]
      simp [pre, add_comm]
    rw [all, sum_congr rfl fun b hb => one b (mem_range.1 hb), sum_blocks 10 fun i => bit (i = e.run k 80) * T i]
    rw [sum_congr rfl fun i _ => show bit (i = e.run k 80) * T i = if i = e.run k 80 then T i else 0 by by_cases h : i = e.run k 80 <;> simp [bit, h], sum_ite_eq']
    by_cases h : e.run k 80 < 80 <;> simp [bit, T, hX, h]
theorem many_wp (n : ℕ) : e.Wp ((List.range n).mapM fun _ => Rand) k fun x k' => k' = k + n ∧ x.length = n ∧ ∀ j < n, e.ev (At x j) = e.x (k + j) := by
  simpa only [one_mul, At] using Wp.each 0 1 (fun _ w k₀ => e.ev w = e.x k₀) (fun _ _ => Wp.rand.mono fun _ _ => And.symm) n k
theorem pick_bit (c a b : Bool) : bit b + bit c * (bit a + bit b) = bit (if c then a else b) := by revert a b c; decide
theorem or_bit (a b : Bool) : bit a + bit b + bit a * bit b = bit (a || b) := by revert a b; decide
theorem number_wp (g nb a : ℕ) (thr al : List ℕ) {nc : ℕ} (hn : 2 ^ (nb - g) - a = nc) : e.Wp (Number g nb a thr al) k fun w k' =>
    g ≤ 4 → g ≤ nb → 1 ≤ nc → (∀ i < 2 ^ g, al.getD i 0 < 2 ^ g) → k' = k + g + 80 + nc ∧ w.length = nb ∧
      let X := numeral g fun j => e.x (k + j); let o := e.run (k + g) 80; let c := e.run (k + g + 80) nc
      e.num w = (if c = nc then 2 ^ g - 1 else if o < 80 ∧ (thr.getD X 0).testBit (79 - o) then X else al.getD X 0) + 2 ^ g * (min c (nc - 1) + a) := by
  refine (e.many_wp k g).bind fun idx k₁ => (e.mono_wp k₁ idx).bind fun m k₂ => (e.keep_wp k₂ thr m).bind fun keep k₃ =>
    (Wp.each 0 0 (fun b w _ => let x := e.ev (Table m fun i => (al.getD i 0).testBit b); e.ev w = x + e.ev keep * (e.ev (At idx b) + x))
      (fun b _ => (Wp.one _ _).bind fun _ _ => Wp.ret fun h => ⟨h.2, by simp [h.1]⟩) g k₃).bind fun low k₄ => (e.prefix_wp k₄ _).bind fun p k₅ =>
    (Wp.each 0 0 (fun b w _ => let x := e.ev (At low b); let y := e.ev (At p (2 ^ (nb - g) - a)); e.ev w = x + y + x * y)
      (fun b _ => (Wp.one _ _).bind fun _ _ => Wp.ret fun h => ⟨h.2, by simp [h.1]⟩) g k₅).bind fun w k₆ => Wp.ret ?_
  rintro ⟨rfl, len, hw⟩ hp ⟨rfl, -, hlow⟩ ⟨rfl, hkeep⟩ ⟨rfl, hm⟩ ⟨rfl, leni, hidx⟩ h4 hg hnc hal
  rw [hn] at hw hp ⊢
  obtain ⟨rfl, q⟩ := hp hnc
  simp only [zero_mul, add_zero] at *
  refine ⟨trivial, by simp [len, hg], ?_⟩
  have num_idx : e.num idx = numeral g fun j => e.x (k + j) := by rw [num, leni]; exact numeral_congr hidx
  have tab := hm (leni ▸ h4)
  have keep := hkeep _ tab
  rw [num_idx] at tab keep
  clear num_idx hm hkeep hp
  generalize hX : (numeral g fun j => e.x (k + j)) = X at *
  have lt : X < 2 ^ g := hX ▸ numeral_lt _ _
  generalize e.run (k + g) 80 = o at *
  have pre (j) (hj : j ≤ nc) : e.ev (At p j) = bit (j ≤ e.run (k + g + 80) nc) := (q j (Nat.lt_succ_of_le hj)).trans (e.pre_run _ hj)
  have cle : e.run (k + g + 80) nc ≤ nc := ones_le _
  generalize e.run (k + g + 80) nc = c at *
  rw [num, List.length_append, len, numeral_add, List.length_map, List.length_range]
  congr 1
  · refine (numeral_congr fun b hb => ?_).trans (numeral_bits (by split_ifs; exacts [Nat.sub_lt (Nat.two_pow_pos _) one_pos, lt, hal X lt]))
    rw [At, List.getD_append _ _ _ _ (len ▸ hb), hw b hb, At, hlow b hb, tab, keep, hidx b hb, ← testBit_numeral (fun j => e.x (k + j)) hb, hX, pick_bit,
      pre nc le_rfl, or_bit]
    refine bit_congr ?_
    by_cases h : c = nc
    · simp [h, hb]
    · simp only [if_neg h, show ¬ nc ≤ c by omega, decide_false, Bool.or_false, decide_eq_true_eq]; split_ifs <;> rfl
  · refine congrArg _ ((numeral_congr fun b hb => ?_).trans (numeral_bits (n := nb - g) (by omega)))
    rw [At, List.getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range,
      ev_sum, List.map_map, sum_filter_range, sum_eq_single (min c (nc - 1))]
    · rw [comp, show e.ev _ = 1 from ?_, mul_one]
      split_ifs with h
      · rw [ev_add, pre _ (by omega), pre _ (by omega), bit_step]; simp [bit]; omega
      · rw [pre _ (by omega)]; simp [bit]
    · intro j hj ne
      have := mem_range.1 hj
      rw [comp, show e.ev _ = 0 from ?_, mul_zero]
      split_ifs with h
      · rw [ev_add, pre _ (by omega), pre _ (by omega), bit_step]; simp [bit]; omega
      · rw [pre _ (by omega)]; simp [bit]; omega
    · intro h; exact absurd (mem_range.2 (by omega)) h
end Ogive.Wires.Point
