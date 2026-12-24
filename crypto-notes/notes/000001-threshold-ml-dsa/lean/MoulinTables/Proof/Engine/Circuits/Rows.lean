import MoulinTables.Proof.Engine.Circuits.Place
import MoulinTables.Proof.Table.Masses

/-! # One place of a nonce from rows at the first 1 -/
noncomputable section
namespace MoulinTables.Run.Rows
open Common Finset Classical
open MoulinCores (byMass)
open MoulinCores.Run MoulinCores.Run.Tables MoulinCores.Circuits Place
open scoped ENNReal
variable {n t a w : ℕ}

/-! ## The place of the first 1 -/
/-- The place of the first 1, or `t` if there is none. -/
def first : (t : ℕ) → (Fin t → Bit) → ℕ
  | 0, _ => 0
  | t + 1, d => if d 0 = 1 then 0 else first t (Fin.tail d) + 1
/-- The number of strings whose first 1 stands at `G`. -/
def weight (t G : ℕ) : ℕ := if G < t then 2 ^ (t - 1 - G) else 1
theorem first_le : ∀ (t : ℕ) (d : Fin t → Bit), first t d ≤ t
  | 0, _ => le_rfl
  | t + 1, d => by have := first_le t (Fin.tail d); unfold first; split_ifs <;> omega
theorem sum_first : ∀ (t : ℕ) (g : ℕ → ℝ≥0∞), ∑ d : Fin t → Bit, g (first t d) = ∑ G ∈ range (t + 1), weight t G * g G
  | 0, g => by simp [first, weight]
  | t + 1, g => by
    have two (f : Bit → ℝ≥0∞) : ∑ b, f b = f 1 + f 0 := (Fin.sum_univ_two f).trans (add_comm _ _)
    rw [← (Fin.consEquiv fun _ => Bit).sum_comp, Fintype.sum_prod_type, two, sum_range_succ', add_comm]
    congr 1
    · refine Eq.trans (sum_congr rfl fun d _ => ?_) ((sum_first t fun G => g (G + 1)).trans (sum_congr rfl fun G _ => ?_))
      · simp [first, Fin.consEquiv]
      · simp only [weight, Nat.add_lt_add_iff_right, show t + 1 - 1 - (G + 1) = t - 1 - G by omega]
    · simp [first, Fin.consEquiv, weight]
/-- The product of the complements of the first `k` bits. -/
theorem prod_first : ∀ (t : ℕ) (d : Fin t → Bit) (k : ℕ), k ≤ t → ∏ i ∈ range k, (1 + pad d i) = if k ≤ first t d then 1 else 0
  | _, _, 0, _ => by simp
  | 0, _, k + 1, h => absurd h (by omega)
  | t + 1, d, k + 1, h => by
    have e (i : ℕ) : pad d (i + 1) = pad (Fin.tail d) i := by simp [pad, Fin.tail]
    rw [prod_range_succ']
    simp only [e, prod_first t (Fin.tail d) k (by omega), show pad d 0 = d 0 by simp [pad]]
    rcases bit_cases (d 0) with z | z
    · have f : first (t + 1) d = first t (Fin.tail d) + 1 := if_neg (by rw [z]; decide)
      simp [z, f]
    · have f : first (t + 1) d = 0 := if_pos z
      rw [z, f, if_neg (show ¬ k + 1 ≤ 0 by omega), show (1 : Bit) + 1 = 0 from rfl, mul_zero]

/-! ## The circuit -/
abbrev Wire (a t : ℕ) := Option (Fin (a + t)) ⊕ (Big a ⊕ Fin (t - 1))
def names (a t : ℕ) : Names (Wire a t) a 0 := ⟨fun i => .inl (some (Fin.castAdd t i)), Fin.elim0, fun S => .inr (.inl S), Fin.elim0⟩
/-- The complement of a fair bit. -/
def flip (a t i : ℕ) : Lin Unit (Wire a t) := .con 1 + filled (fun j => .inl (some (Fin.natAdd a j))) i
/-- The product of the first `k` complements: 1, one bit, or a gate. It is 0 past the last. -/
def run (a t k : ℕ) : Lin Unit (Wire a t) :=
  if k = 0 then .con 1 else if k = 1 then flip a t 0 else filled (fun j => .inr (.inr j)) (k - 2)
@[reducible] def gates (a t : ℕ) : Circuit Unit (Option (Fin (a + t))) where
  Gate := Big a ⊕ Fin (t - 1)
  layer | .inl S => #S.1 - 1 | .inr j => j + 1
  depth := max a t
  form | .inl S => (names a t).prodForm S | .inr j => .mul (run a t (j + 1)) (flip a t (j + 1)) 0
theorem reads_flip {U : Wire a t → Prop} (h : ∀ i, U (.inl i)) (i) : (flip a t i).Reads U :=
  Lin.reads_add.2 ⟨Lin.reads_con _, reads_filled (fun _ => h _) i⟩
theorem layered : (gates a t).Layered
  | .inl S => by
    have := Big.le S
    exact ⟨show 1 ≤ #S.1 - 1 by omega, show #S.1 - 1 ≤ max a t by omega,
      Names.reads_prod (fun _ => trivial) fun S' h => show #S'.1 - 1 < #S.1 - 1 by have := S'.2; omega⟩
  | .inr j => by
    refine ⟨Nat.succ_pos _, show j.val + 1 ≤ max a t by omega, Quad.reads_mul.2 ⟨?_, reads_flip (fun _ => trivial) _, Lin.reads_zero⟩⟩
    rw [run, if_neg (Nat.succ_ne_zero _)]
    by_cases h : j.val + 1 = 1
    · rw [if_pos h]; exact reads_flip (fun _ => trivial) _
    · rw [if_neg h, filled, dif_pos (by omega)]; exact (Lin.reads_var _).2 (show j.val + 1 - 2 + 1 < j.val + 1 by omega)
variable (R : ℕ → ℕ → ℕ)
/-- Bit `i` of the value, plus the sign. -/
def out (a t : ℕ) (i : Fin w) : Quad Unit (Wire a t) :=
  ⟨(List.range (t + 1)).map fun G => (run a t G + if G < t then run a t (G + 1) else 0, (names a t).look fun y => bitAt (R G (number y)) i),
    .var (.inl none)⟩
@[reducible] def place (w a t : ℕ) : PlaceCircuit w := ⟨a + t, gates a t, out R a t⟩

theorem value_run (b : Option (Fin (a + t)) → Bit) : ∀ k ≤ t, (run a t k).value () ((gates a t).wires () b) =
    ∏ i ∈ range k, (1 + pad (placeBits a t b).2.2 i) := by
  have f (i) : (flip a t i).value () ((gates a t).wires () b) = 1 + pad (placeBits a t b).2.2 i := by
    rw [flip, Lin.value_add, Lin.value_con, value_filled]; rfl
  intro k
  induction k with
  | zero => exact fun _ => by simp [run]
  | succ k ih =>
    intro hk
    rw [prod_range_succ, ← ih (by omega), ← f]
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp [run]
    · rw [run, if_neg (by omega), if_neg (by omega), filled, dif_pos (by omega), Lin.value_var]
      refine (Circuit.gate_value layered () b (.inr _)).trans (Quad.value_mul.trans ?_)
      simp only [Lin.value_zero, add_zero, show k + 1 - 2 + 1 = k by omega]
theorem value_out (b : Option (Fin (a + t)) → Bit) (i : Fin w) : (out R a t i).value () ((gates a t).wires () b) =
    bitAt (R (first t (placeBits a t b).2.2) (number (placeBits a t b).2.1)) i + b none := by
  have le := first_le t (placeBits a t b).2.2
  have look (f) : ((names a t).look f).value () ((gates a t).wires () b) = f (placeBits a t b).2.1 :=
    Names.value_look (N := names a t) (fun S => Circuit.gate_value layered () b (.inl S)) f
  rw [Quad.value, out, List.map_map, Lin.value_var, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  congr 1
  rw [sum_eq_single_of_mem (first t (placeBits a t b).2.2) (mem_range.2 (by omega)) fun G hG ne => ?_]
  all_goals simp only [Function.comp, look, Lin.value_add]
  · rw [value_run b _ le, prod_first _ _ _ le, if_pos le_rfl]
    split_ifs with h
    · rw [value_run b _ h, prod_first _ _ _ h, if_neg (by omega), add_zero, one_mul]
    · rw [Lin.value_zero, add_zero, one_mul]
  · have hG := Nat.lt_succ_iff.1 (mem_range.1 hG)
    rw [value_run b _ hG, prod_first _ _ _ hG]
    refine mul_eq_zero_of_left ?_ _
    by_cases h : G < t
    · rw [if_pos h, value_run b _ h, prod_first _ _ _ h]
      split_ifs <;> first | rfl | omega
    · rw [if_neg h, Lin.value_zero, if_neg (by omega), add_zero]

/-- The rows name values under `n + 1`, and give each its mass. -/
def Fill (R : ℕ → ℕ → ℕ) (n a t : ℕ) (ms : List ℕ) : Prop := (∀ G < t + 1, ∀ y < 2 ^ a, R G y < n + 1) ∧
  ∀ m < n + 1, ∑ G ∈ range (t + 1), ∑ y ∈ range (2 ^ a), (if R G y = m then weight t G else 0) = ms.getD m 0
instance (R n a t ms) : Decidable (Fill R n a t ms) := by unfold Fill; infer_instance
variable {R}
theorem mean_rows {ms : List ℕ} {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, μ j = ms.getD j 0) (total : ∑ j, μ j = 2 ^ (a + t)) (h : Fill R n a t ms)
    (g : ℕ → ℝ≥0∞) : mean (unif (Pick a t)) (fun ω => g (R (first t ω.2) (number ω.1))) = mean (byMass μ) fun m => g m.val := by
  rw [mean_unif, mean, tsum_fintype, Fintype.sum_prod_type]
  simp only [MoulinCores.CoinCheck.byMass_eq μ total (by positivity), hμ]
  have e : ∑ x : Fin a → Bit, ∑ G ∈ range (t + 1), (weight t G : ℝ≥0∞) * g (R G (number x)) =
      ∑ y ∈ range (2 ^ a), ∑ G ∈ range (t + 1), (weight t G : ℝ≥0∞) * g (R G y) :=
    ((numberEquiv a).sum_comp fun y => ∑ G ∈ range (t + 1), (weight t G : ℝ≥0∞) * g (R G y.val)).trans
      (Fin.sum_univ_eq_sum_range (fun y => ∑ G ∈ range (t + 1), (weight t G : ℝ≥0∞) * g (R G y)) _)
  rw [show (Fintype.card (Pick a t) : ℝ≥0∞) = (2 ^ (a + t) : ℕ) by simp [pow_add],
    sum_congr rfl fun (x : Fin a → Bit) _ => sum_first t fun G => g (R G (number x)), e, sum_comm]
  simp only [div_eq_mul_inv, mul_right_comm _ _ (g _), ← sum_mul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun m => (ms.getD m 0 : ℝ≥0∞) * g m)]
  refine Eq.symm ((sum_congr rfl fun m hm => by rw [← h.2 m (mem_range.1 hm)]).trans ?_)
  simp only [Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun G hG => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_ite_eq, if_pos (mem_range.2 (h.1 G (mem_range.1 hG) y (mem_range.1 hy)))]

theorem draws (hw : n + 1 = 2 ^ w) {ms : List ℕ} {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, μ j = ms.getD j 0) (total : ∑ j, μ j = 2 ^ (a + t))
    (h : Fill R n a t ms) : (place R w a t).Draws (Row.signed μ) := by
  refine ⟨layered, ext_mean fun g => ?_⟩
  let m (ω : Pick a t) := R (first t ω.2) (number ω.1)
  have v (b) : (place R w a t).value b = if (placeBits a t b).1 = 1 then -(m (placeBits a t b).2 : ℤ) else m (placeBits a t b).2 := by
    have e : (fun i => ((place R w a t).out i).value () ((place R w a t).gates.wires () b)) = fun i => bitAt (m (placeBits a t b).2) i.val + b none :=
      funext (value_out R b)
    rw [PlaceCircuit.value, e, Place.number_flip, number_bitAt (hw ▸ h.1 _ (Nat.lt_succ_of_le (first_le ..)) _ (number_lt _))]; rfl
  simp only [mean_map, v]
  refine (mean_unif_congr (placeBits a t) fun y => g (if y.1 = 1 then -(m y.2 : ℤ) else m y.2)).trans ?_
  rw [mean_unif_prod, mean_comm, mean_signed]
  exact mean_rows hμ total h fun k => mean (unif Bit) fun s => g (if s = 1 then -(k : ℤ) else k)
theorem counted (ha : 2 ^ a ≤ 64) (ht : t + 1 ≤ 64) : (place R w a t).Counted (a + t) (2 ^ a - a - 1 + (t - 1)) (max a t) := by
  have f (i) : (flip a t i).len ≤ 1 := by rw [flip, Lin.len_add, Lin.len_con, zero_add]; exact len_filled ..
  have r (k) : (run a t k).len ≤ 1 := by
    unfold run; split_ifs
    exacts [Nat.zero_le _, f _, len_filled ..]
  refine ⟨le_rfl, ⟨?_, le_rfl, ?_⟩, fun i => ⟨by simpa [out] using ht, fun x hx => ?_, (Lin.len_var _).trans_le (by norm_num)⟩⟩
  · refine (Fintype.card_congr (.refl (Big a ⊕ Fin (t - 1)))).trans_le ?_
    simp only [Fintype.card_sum, card_big, Fintype.card_fin, le_refl]
  · rintro (S | j)
    · have s := Names.small_prod (Pub := Unit) (N := names a t) S
      exact ⟨s.1.trans (by norm_num), fun x hx => ⟨(s.2.1 x hx).1.trans ha, (s.2.1 x hx).2.trans ha⟩, s.2.2.trans ha⟩
    · exact Quad.small_mul (by norm_num) ((r _).trans (by norm_num)) ((f _).trans (by norm_num)) (Nat.zero_le _)
  · obtain ⟨G, -, rfl⟩ := List.mem_map.1 hx
    refine ⟨Lin.small_iff.2 ?_, Lin.small_iff.2 ((Nat.le_succ _).trans ((Names.len_look _).trans ha))⟩
    have := r G; have := r (G + 1)
    rw [Lin.len_add]; split_ifs <;> simp only [Lin.len_zero] <;> omega

/-! ## The rows of the two tables in three rounds -/
def wideRows : List (List ℕ) := [[3, 2, 2, 2, 1, 1, 1, 1], [2, 1, 1, 1, 1, 0, 0, 0], [4, 3, 1, 0, 0, 0, 0, 0], [4, 3, 2, 1, 0, 0, 0, 0], [5, 3, 2, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [6, 5, 4, 3, 1, 0, 0, 0], [4, 2, 1, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0, 0],
    [6, 5, 2, 0, 0, 0, 0, 0], [7, 5, 4, 3, 1, 0, 0, 0], [7, 6, 3, 2, 0, 0, 0, 0], [5, 2, 0, 0, 0, 0, 0, 0], [7, 6, 5, 3, 1, 0, 0, 0],
    [8, 6, 5, 4, 2, 1, 0, 0], [8, 6, 4, 0, 0, 0, 0, 0], [6, 4, 3, 2, 0, 0, 0, 0], [7, 6, 5, 4, 3, 2, 0, 0], [9, 8, 7, 6, 5, 1, 0, 0],
    [5, 0, 0, 0, 0, 0, 0, 0], [7, 3, 2, 1, 0, 0, 0, 0], [8, 5, 2, 1, 0, 0, 0, 0], [7, 6, 3, 1, 0, 0, 0, 0], [9, 8, 5, 0, 0, 0, 0, 0],
    [10, 8, 7, 6, 5, 2, 0, 0], [10, 9, 8, 7, 3, 2, 1, 0], [10, 4, 3, 1, 0, 0, 0, 0], [10, 8, 7, 5, 3, 1, 0, 0], [8, 5, 4, 3, 2, 0, 0, 0],
    [11, 8, 7, 5, 3, 1, 0, 0], [9, 7, 6, 4, 1, 0, 0, 0], [10, 9, 8, 7, 3, 2, 0, 0], [11, 10, 5, 4, 3, 2, 0, 0], [7, 5, 1, 0, 0, 0, 0, 0],
    [11, 8, 7, 4, 2, 0, 0, 0], [12, 11, 9, 8, 6, 2, 0, 0], [10, 7, 5, 3, 2, 1, 0, 0], [11, 10, 5, 4, 0, 0, 0, 0], [8, 3, 0, 0, 0, 0, 0, 0],
    [11, 10, 9, 8, 7, 6, 5, 3], [11, 10, 3, 2, 2, 2, 0, 0], [10, 9, 8, 3, 0, 0, 0, 0], [13, 12, 11, 8, 1, 0, 0, 0], [8, 7, 6, 5, 4, 2, 0, 0],
    [10, 9, 8, 7, 4, 2, 1, 0], [13, 12, 11, 7, 4, 1, 0, 0], [13, 12, 10, 7, 6, 3, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0]]
def narrowRows : List (List ℕ) := [[5, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2], [6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 6, 5, 4, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [8, 7, 6, 5, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [9, 8, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [10, 9, 7, 5, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [9, 8, 6, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [11, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [9, 6, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [12, 10, 8, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [11, 10, 9, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [11, 10, 8, 7, 6, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [13, 12, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [13, 10, 7, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [14, 13, 11, 10, 8, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [13, 12, 11, 8, 7, 6, 5, 4, 3, 2, 0, 0, 0, 0, 0, 0], [14, 9, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [15, 14, 13, 11, 8, 7, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [15, 11, 9, 8, 6, 5, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0],
    [16, 15, 14, 8, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [13, 10, 7, 6, 5, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [15, 14, 13, 10, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [17, 15, 12, 8, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [16, 13, 9, 8, 6, 5, 4, 3, 2, 0, 0, 0, 0, 0, 0, 0], [14, 13, 11, 9, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [15, 11, 10, 9, 8, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [18, 17, 14, 13, 12, 6, 5, 4, 2, 0, 0, 0, 0, 0, 0, 0],
    [18, 14, 12, 10, 9, 8, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0], [18, 17, 16, 15, 13, 12, 11, 10, 7, 5, 4, 3, 0, 0, 0, 0],
    [19, 18, 15, 13, 11, 10, 9, 7, 6, 5, 4, 3, 2, 1, 0, 0], [19, 18, 17, 16, 14, 13, 12, 3, 2, 1, 0, 0, 0, 0, 0, 0],
    [16, 15, 13, 8, 6, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0], [20, 17, 15, 14, 11, 9, 8, 7, 6, 5, 4, 2, 1, 0, 0, 0],
    [15, 14, 13, 12, 11, 9, 6, 5, 4, 0, 0, 0, 0, 0, 0, 0], [19, 18, 17, 14, 12, 10, 9, 4, 3, 1, 0, 0, 0, 0, 0, 0],
    [18, 17, 16, 11, 10, 8, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0], [21, 20, 19, 18, 12, 10, 9, 8, 7, 5, 1, 0, 0, 0, 0, 0],
    [18, 17, 16, 15, 14, 13, 12, 10, 9, 8, 4, 3, 2, 1, 0, 0], [21, 15, 13, 12, 11, 10, 9, 8, 5, 4, 1, 0, 0, 0, 0, 0],
    [20, 19, 15, 9, 8, 6, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0], [22, 21, 20, 19, 16, 15, 13, 12, 10, 9, 4, 3, 0, 0, 0, 0],
    [20, 18, 10, 9, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [22, 21, 18, 14, 11, 10, 9, 8, 6, 5, 3, 1, 0, 0, 0, 0],
    [22, 20, 17, 14, 11, 10, 9, 8, 3, 0, 0, 0, 0, 0, 0, 0], [23, 22, 18, 16, 15, 12, 11, 10, 5, 0, 0, 0, 0, 0, 0, 0],
    [20, 19, 12, 11, 10, 9, 8, 6, 4, 2, 0, 0, 0, 0, 0, 0], [23, 20, 18, 17, 15, 14, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [23, 22, 21, 20, 19, 15, 14, 11, 10, 6, 5, 3, 0, 0, 0, 0], [24, 20, 19, 16, 15, 12, 11, 10, 9, 4, 0, 0, 0, 0, 0, 0],
    [19, 18, 15, 14, 13, 12, 7, 6, 2, 1, 0, 0, 0, 0, 0, 0], [22, 20, 16, 15, 13, 11, 10, 9, 8, 4, 3, 1, 0, 0, 0, 0],
    [24, 23, 21, 19, 15, 14, 11, 10, 9, 8, 7, 5, 4, 2, 0, 0], [23, 22, 17, 16, 15, 12, 10, 8, 5, 1, 0, 0, 0, 0, 0, 0],
    [25, 24, 23, 22, 21, 20, 18, 17, 16, 15, 13, 10, 8, 7, 6, 5], [25, 24, 23, 21, 20, 18, 16, 14, 13, 11, 10, 9, 6, 5, 4, 4],
    [25, 21, 20, 19, 18, 15, 13, 12, 11, 7, 5, 4, 4, 3, 3, 3], [24, 23, 20, 17, 16, 15, 12, 11, 10, 7, 6, 3, 3, 2, 2, 2],
    [26, 24, 23, 21, 19, 18, 15, 14, 12, 10, 9, 8, 7, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
theorem wide_fill : Fill (fun G y => (wideRows.getD G []).getD y 0) 15 3 48 Moment.wideA := by decide +kernel
theorem narrow_fill : Fill (fun G y => (narrowRows.getD G []).getD y 0) 31 4 59 Moment.narrowA := by decide +kernel

/-- The wide table on 48 fair bits and three index bits takes 51 gates beside its four outputs. -/
theorem wide_rows : ∃ c : PlaceCircuit 4, c.Draws (Row.signed Row.three.wideMasses) ∧ c.Counted 51 51 48 :=
  ⟨_, draws (a := 3) (t := 48) rfl (Moment.wide_eq .three) (totals .three).1 wide_fill, counted (a := 3) (t := 48) (by norm_num) (by norm_num)⟩
/-- The narrow table on 59 fair bits and four index bits takes 69 gates beside its five outputs. -/
theorem narrow_rows : ∃ c : PlaceCircuit 5, c.Draws (Row.signed Row.three.narrowMasses) ∧ c.Counted 63 69 59 :=
  ⟨_, draws (a := 4) (t := 59) rfl (Moment.narrow_eq .three) (totals .three).2.1 narrow_fill, counted (a := 4) (t := 59) (by norm_num) (by norm_num)⟩

end MoulinTables.Run.Rows
