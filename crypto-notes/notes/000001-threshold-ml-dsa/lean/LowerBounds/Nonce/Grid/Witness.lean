import LowerBounds.Nonce.Grid.Proof.Challenge
/-! # Witness and control

A window on the response is an exact test and meets the bound. At ML-DSA-65 it reaches the rates of the table with the least
number of joint bits that the bound allows. If the shifts do not generate all residues, a test can read a piece. -/
set_option maxRecDepth 100000
noncomputable section
namespace LowerBounds.Nonce.Grid.Witness
open Common Classical Finset Function
open scoped ENNReal
variable {Key : Type} {n T M u β r : ℕ} [NeZero M] [NeZero u]

/-- The values that each key and each choice of the other pieces can give, or the first `r` of them. -/
def strip (n T u β r : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Ico (((T - 1) * (u - 1) + β : ℕ) : ℤ) (((T - 1) * (u - 1) + β : ℕ) + r)
/-- The test passes if the response lies in the strip. -/
def window (shift : Key → Fin n → ℤ) (T M u β r : ℕ) : Attempt Key n T M u where
  shift := shift
  pass j y k := if (fun i => u * (j i).val + ∑ h, ((y h i).val : ℤ) + shift k i) ∈ strip n T u β r then 1 else 0
  pass_le _ _ _ := by split_ifs <;> simp

variable {shift : Key → Fin n → ℤ} (hs : ∀ k i, (shift k i).natAbs ≤ β) (hr : r ≤ M * u - (T - 1) * (u - 1) - 2 * β)
include hs hr
theorem onto (o : Fin T → Fin n → ZMod u) (h : Fin T) (k) {z} (hz : z ∈ strip n T u β r) :
    ∃ p : (Fin n → ZMod u) × (Fin n → Fin M), (window shift T M u β r).response p.2 (update o h p.1) k = z := by
  have : ∀ i, ∃ t : ℕ, t < M * u ∧ t + (∑ g ∈ univ.erase h, ((o g i).val : ℤ) + shift k i) = z i := fun i => by
    have a := mem_Ico.1 (Fintype.mem_piFinset.1 hz i)
    have b : ∑ g ∈ univ.erase h, (o g i).val ≤ (T - 1) * (u - 1) :=
      (sum_le_card_nsmul _ _ _ fun g _ => Nat.le_sub_one_of_lt (o g i).val_lt).trans_eq (by simp)
    have := hs k i
    rw [← Nat.cast_sum]
    generalize ∑ g ∈ univ.erase h, (o g i).val = s at b
    exact ⟨(z i - s - shift k i).toNat, by omega, by omega⟩
  choose t ht e using this
  refine ⟨(fun i => t i, fun i => ⟨t i / u, Nat.div_lt_of_lt_mul (mul_comm M u ▸ ht i)⟩), funext fun i => ?_⟩
  rw [response_update, ZMod.val_natCast, Nat.div_add_mod]; exact e i

theorem window_meets (hT : 0 < T) : (window shift T M u β r).Exact ∧ (window shift T M u β r).Within r ∧
    ∀ k, (window shift T M u β r).rate k = (r / (M * u : ℕ)) ^ n := by
  refine ⟨fun h k k' o z => ?_, ⟨_, fun j y k hp i => Fintype.mem_piFinset.1 (by_contra fun e => hp (if_neg e)) i⟩, fun k => ?_⟩
  · have : ∀ k, (window shift T M u β r).shown h k o z =
        (if z ∈ strip n T u β r then 1 else 0) / Fintype.card ((Fin n → ZMod u) × (Fin n → Fin M)) := fun k => by
      rw [Attempt.shown, ← mean_unif_prod fun p : (Fin n → ZMod u) × (Fin n → Fin M) =>
        if (window shift T M u β r).response p.2 (update o h p.1) k = z then
          (window shift T M u β r).pass p.2 (update o h p.1) k else 0, mean_unif]
      congr 1
      split_ifs with hz
      · obtain ⟨p, rfl⟩ := onto hs hr o h k hz
        rw [sum_eq_single p (fun p' _ e => if_neg fun c => e (response_inj _ o h k c)) (by simp), if_pos rfl]
        exact if_pos hz
      · exact sum_eq_zero fun p _ => ite_eq_right_iff.2 fun e => if_neg fun c => hz (e ▸ c)
    rw [this, this]
  · rw [Attempt.rate, mean_pieces ⟨0, hT⟩]
    refine (mean_congr _ fun o _ => ?_).trans (mean_const _ _)
    have : #{p : (Fin n → ZMod u) × (Fin n → Fin M) |
        (window shift T M u β r).response p.2 (update o ⟨0, hT⟩ p.1) k ∈ strip n T u β r} = r ^ n :=
      (card_nbij _ (fun p hp => (mem_filter.1 hp).2) (response_inj _ o _ k).injOn fun z hz => by
        obtain ⟨p, rfl⟩ := onto hs hr o ⟨0, hT⟩ k hz
        exact ⟨p, mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩).trans (by simp [strip])
    rw [mean_unif, card_pair, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, ← Nat.cast_pow, ← this, card_filter]
    push_cast; rfl
omit hs hr

theorem rows : ∀ r ∈ ([(2, 11, 33), (3, 12, 33), (5, 13, 33), (9, 14, 33), (17, 15, 33), (67, 17, 33),
    (2, 9, 5), (3, 10, 5), (5, 11, 5), (9, 12, 5), (17, 13, 5), (67, 15, 5)] : List (ℕ × ℕ × ℕ)),
      0 < r.1 ∧ 2 ^ r.2.1 * 2 ^ (20 - r.2.1) = 2 ^ 20 ∧
      r.2.2 * (2 ^ 20) ^ (5 * 256) ≤ (2 ^ 20 - (r.1 - 1) * (2 ^ (20 - r.2.1) - 1) - 2 * 196) ^ (5 * 256) * 100 := by
  decide +kernel

theorem power_ge {p a W N : ℕ} (hW : 0 < W) (h : p * W ^ N ≤ a ^ N * 100) : (p : ℝ≥0∞) / 100 ≤ (a / W) ^ N := by
  rw [div_eq_mul_inv (a : ℝ≥0∞), mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp)), mul_comm, ← mul_div_assoc,
    ENNReal.div_le_iff (by simp) (by simp), mul_comm]
  exact_mod_cast h

/-- In each row of the table, `m₀` joint bits suffice: a window on the response is exact and reaches the rate. -/
theorem rows_met : ∀ r ∈ ([(2, 11, 33), (3, 12, 33), (5, 13, 33), (9, 14, 33), (17, 15, 33), (67, 17, 33),
    (2, 9, 5), (3, 10, 5), (5, 11, 5), (9, 12, 5), (17, 13, 5), (67, 15, 5)] : List (ℕ × ℕ × ℕ)), ∀ c ∈ Ball,
      ∃ X : Attempt _ (5 * 256) r.1 (2 ^ r.2.1) (2 ^ (20 - r.2.1)), Stock c X ∧ X.Exact ∧ ∀ k, r.2.2 / 100 ≤ X.rate k :=
  fun r hr c hc => by
  obtain ⟨hT, e, h⟩ := rows r hr
  have one : ∑ k, (c k).natAbs = 49 := by
    rw [← (mem_filter.1 hc).2, card_filter]
    exact sum_congr rfl fun k _ => by rcases trit hc k with e | e | e <;> simp [e]
  have hs : ∀ (s : {s : Vec 5 ℤ // size s ≤ 4}) i, (scale c s.1 i).natAbs ≤ 196 := fun s i => by
    simp only [scale, ringMul, Int.cast_id]
    refine (Int.natAbs_sum_le _ _).trans ((sum_le_sum (g := fun l => (c (i.modNat - l)).natAbs * 4) fun l _ => ?_).trans_eq ?_)
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (by split_ifs <;> simp) ((natAbs_le_size _ _).trans s.2)
    · rw [← sum_mul, show ∑ l, (c (i.modNat - l)).natAbs = ∑ l, (c l).natAbs from
        (Equiv.subLeft i.modNat).sum_comp fun l => (c l).natAbs, one]; rfl
  obtain ⟨h1, -, h2⟩ := window_meets (M := 2 ^ r.2.1) (u := 2 ^ (20 - r.2.1)) hs le_rfl hT
  refine ⟨_, fun _ => rfl, h1, fun k => le_trans ?_ (h2 k).ge⟩
  rw [e]
  exact power_ge (by norm_num) h

/-- One key, two parties and pieces of one bit. The test reads the first piece. -/
def peek : Attempt Unit 1 2 1 2 := ⟨fun _ _ => 0, fun _ y _ => if y 0 0 = 0 then 1 else 0, fun _ _ _ => by split_ifs <;> simp⟩

/-- Control: the test is exact, and yet it is no function of the response. -/
theorem generates_needed : peek.Exact ∧ ¬ ∃ a : (Fin 1 → ℤ) → ℝ≥0∞, ∀ j y k, peek.pass j y k = a (peek.response j y k) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun ⟨a, h⟩ => ?_⟩
  have e : peek.response 0 ![0, 1] () = peek.response 0 ![1, 0] () := by
    funext i; simp [Attempt.response, Fin.sum_univ_two]
  have := (h 0 ![0, 1] ()).trans (e ▸ (h 0 ![1, 0] ()).symm)
  simp [peek] at this

end LowerBounds.Nonce.Grid.Witness
