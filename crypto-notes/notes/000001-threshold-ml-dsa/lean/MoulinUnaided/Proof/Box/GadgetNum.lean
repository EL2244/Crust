import MoulinUnaided.Proof.Box.Gadget
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open scoped ENNReal
variable {g n k : ℕ} {view : ℕ → Fp} {w : ℕ}

def bitAt (n i : ℕ) : Fp := (n.testBit i).toNat
def Num.of (g n : ℕ) : Num g Fp :=
  ⟨fun p => bitAt n (2 * p.1.val + p.2.val), fun i => bitAt n (2 * i.val + 1) * bitAt n (2 * i.val)⟩
theorem four_pow (g : ℕ) : 4 ^ g = 2 ^ (2 * g) := (pow_mul 2 2 g).symm
theorem bits_bijective (g : ℕ) :
    Bijective fun (n : Fin (4 ^ g)) (p : Fin g × Fin 2) => n.val.testBit (2 * p.1.val + p.2.val) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun n m h => Fin.ext (Nat.eq_of_testBit_eq fun i => ?_), ?_⟩
  · by_cases hi : i < 2 * g
    · have := congrFun h (⟨i / 2, by omega⟩, ⟨i % 2, by omega⟩)
      simpa only [Nat.div_add_mod] using this
    · have big (x : Fin (4 ^ g)) : x.val.testBit i = false := Nat.testBit_lt_two_pow <|
        (x.2.trans_eq (four_pow g)).trans_le (Nat.pow_le_pow_right two_pos (by omega))
      rw [big, big]
  · simp [four_pow, mul_comm]
theorem total_num (g : ℕ) (view : ℕ → Fp) (w : ℕ) : ∃ N w', ∀ F,
    (num g).total view w F = N * ∑' n : Fin (4 ^ g), F (.of g n) w' := by
  obtain ⟨N, w', h⟩ := total_bits (Fin g × Fin 2) view w
  refine ⟨N, w', fun F => ?_⟩
  simp only [num, total_bind, h, total_mul, total_pure]
  rw [← (Equiv.ofBijective _ (bits_bijective g)).tsum_eq]
  rfl
theorem digit_eq (n i : ℕ) : n / 4 ^ i % 4 = 2 * (n.testBit (2 * i + 1)).toNat + (n.testBit (2 * i)).toNat := by
  rw [Nat.toNat_testBit, Nat.toNat_testBit, pow_succ, ← four_pow, ← Nat.div_div_eq_div_mul]
  omega
theorem val_of (h : n < 4 ^ g) : (Num.of g n).val = n := by
  have key (g : ℕ) : ∑ i ∈ range g, ((2 : Fp) ^ (2 * i) * bitAt n (2 * i) + 2 ^ (2 * i + 1) * bitAt n (2 * i + 1)) =
      (n % 4 ^ g : ℕ) := by
    induction g with
    | zero => simp [Nat.mod_one]
    | succ g ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, digit_eq, four_pow]; simp only [bitAt]; push_cast; ring
  rw [← Nat.mod_eq_of_lt h, ← key, Nat.mod_eq_of_lt h, sum_range, Num.val, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => Fin.sum_univ_two _

def compared (n k i : ℕ) : Fp × Fp :=
  (if n / 4 ^ i % 4 < k / 4 ^ i % 4 then 1 else 0, if n / 4 ^ i % 4 = k / 4 ^ i % 4 then 1 else 0)
theorem segment_of (i : Fin g) : (Num.of g n).segment k i = compared n k i := by
  have is : let u := bitAt n (2 * i.val + 1); let v := bitAt n (2 * i.val)
      ![1 - u - v + u * v, v - u * v, u - u * v, u * v] = fun d : Fin 4 => if Fin.ofNat 4 (n / 4 ^ i.val) = d then 1 else 0 := by
    funext d
    simp only [Fin.ext_iff, Fin.val_ofNat, digit_eq, bitAt]
    cases n.testBit (2 * i.val + 1) <;> cases n.testBit (2 * i.val) <;> fin_cases d <;> simp
  refine (congrArg (fun is : Fin 4 → Fp => (∑ d with d < Fin.ofNat 4 (k / 4 ^ i.val), is d, is (Fin.ofNat 4 (k / 4 ^ i.val)))) is).trans ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.ext_iff, Fin.val_ofNat, compared]
def decided : List (Fp × Fp) → Fp
  | [] => 0
  | x :: l => x.1 + x.2 * decided l
theorem total_joined : ∀ l : List (Fp × Fp), ∃ l', decided l' = decided l ∧ l'.length = (l.length + 1) / 2 ∧
    ∀ w F, (joined l).total view w F = F l' w
  | [] => ⟨[], rfl, rfl, fun _ _ => rfl⟩
  | [x] => ⟨[x], rfl, by simp, fun _ _ => rfl⟩
  | x :: y :: l => by
    obtain ⟨l', h1, h2, h3⟩ := total_joined l
    refine ⟨(x.1 + x.2 * y.1, if l = [] then 0 else x.2 * y.2) :: l', ?_, by simp only [List.length_cons]; omega, fun w F => ?_⟩
    · simp only [decided, h1]
      split_ifs with e
      · rw [e, decided]; ring
      · ring
    · rw [joined]
      by_cases e : l = [] <;> simp only [e, if_true, if_false, total_bind, total_mulOne, total_pure, total_map]
      · subst e; rw [h3]
      · rw [h3]
theorem total_rounds : ∀ (r : ℕ) (l : List (Fp × Fp)), l.length ≤ 2 ^ r → ∀ F, (rounds r l).total view w F = F (decided l) w
  | 0, [], _, _ => rfl
  | 0, [x], _, F => congrArg (F · w) (by simp [decided])
  | 0, _ :: _ :: _, h, _ => absurd h (by simp)
  | r + 1, l, h, F => by
    obtain ⟨l', h1, h2, h3⟩ := total_joined (view := view) l
    rw [rounds, total_bind, h3, total_rounds r l' (by rw [pow_succ] at h; omega), h1]
theorem decided_compared (n k : ℕ) : ∀ g,
    decided ((List.range g).reverse.map (compared n k)) = if n % 4 ^ g < k % 4 ^ g then 1 else 0
  | 0 => by simp [decided, Nat.mod_one]
  | g + 1 => by
    have h1 := Nat.mod_lt n (pow_pos (by norm_num : 0 < 4) g)
    have h2 := Nat.mod_lt k (pow_pos (by norm_num : 0 < 4) g)
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, decided,
      decided_compared n k g, compared, Nat.mod_pow_succ, Nat.mod_pow_succ]
    have step {a b : ℕ} (h : a < b) : 4 ^ g * a + 4 ^ g ≤ 4 ^ g * b := Nat.mul_le_mul_left (4 ^ g) h
    rcases lt_trichotomy (n / 4 ^ g % 4) (k / 4 ^ g % 4) with h | h | h
    · rw [if_pos h, if_neg h.ne, zero_mul, add_zero, if_pos (by have := step h; omega)]
    · simp only [h, lt_self_iff_false, if_false, if_true, zero_add, one_mul, add_lt_add_iff_right]
    · rw [if_neg h.not_gt, if_neg h.ne', zero_mul, add_zero, if_neg (by have := step h; omega)]
theorem total_less (hg : g ≤ 32) (hn : n < 4 ^ g) (hk : k < 4 ^ g) (F : Fp → ℕ → ℝ≥0∞) :
    ((Num.of g n).less k).total view w F = F (if n < k then 1 else 0) w := by
  have e : (List.finRange g).reverse.map ((Num.of g n).segment k) = (List.range g).reverse.map (compared n k) := by
    rw [← List.map_coe_finRange_eq_range, ← List.map_reverse, List.map_map]
    exact List.map_congr_left fun i _ => segment_of i
  rw [Num.less, e, total_rounds _ _ (by simpa using hg), decided_compared, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk]

theorem P_lt : P < 4 ^ 22 := by norm_num
theorem val_lt (a : Fp) : a.val < 4 ^ 22 := (ZMod.val_lt a).trans P_lt
theorem val_of_val (a : Fp) : (Num.of 22 a.val).val = a := by rw [val_of (val_lt a), ZMod.natCast_zmod_val]
theorem total_candidate (view : ℕ → Fp) (w : ℕ) : ∃ (good : Bool) (N : ℝ≥0∞) (w' : ℕ), ∀ F, candidate.total view w F =
    N * ∑' gr : Fp, F (if good then some (.of 22 gr.val) else none) w' := by
  obtain ⟨N, w', h⟩ := total_num 22 view w
  have less (n : Fin (4 ^ 22)) := total_less (view := view) (w := w') (by norm_num) n.2 P_lt
  by_cases hv : view w' = 1
  · refine ⟨true, N, w' + 1, fun F => ?_⟩
    simp only [candidate, total_bind, h, less, total_tellOne, total_pure, hv, if_true]
    have inj : Injective fun a : Fp => (⟨a.val, val_lt a⟩ : Fin (4 ^ 22)) :=
      fun a b e => ZMod.val_injective _ (Fin.mk.inj e)
    rw [← inj.tsum_eq]
    · exact congrArg _ (tsum_congr fun a => by rw [if_pos (ZMod.val_lt a), if_pos rfl, if_pos rfl])
    · intro n hn
      have : n.val < P := by_contra fun e => hn (if_neg (by rw [if_neg e]; exact one_ne_zero))
      exact ⟨n.val, Fin.ext (ZMod.val_cast_of_lt this)⟩
  · obtain ⟨M, hM⟩ := tsum_void Fp
    refine ⟨false, N * (∑' n : Fin (4 ^ 22), if view w' = (if n.val < P then 1 else 0) then 1 else 0) * M, w' + 1,
      fun F => ?_⟩
    simp only [candidate, total_bind, h, less, total_tellOne, total_pure, Bool.false_eq_true, if_false]
    rw [mul_assoc, mul_assoc, ← hM, ← ENNReal.tsum_mul_right]
    refine congrArg _ (tsum_congr fun n => ?_)
    by_cases e : view w' = if n.val < P then 1 else 0
    · rw [if_pos e, if_pos e, if_neg (e ▸ hv), one_mul]
    · rw [if_neg e, if_neg e, zero_mul]
theorem val_add_cases (a b : Fp) : (a + b).val = a.val + b.val ∨ (a + b).val + P = a.val + b.val := by
  rcases lt_or_ge (a.val + b.val) P with h | h
  · exact .inl (ZMod.val_add_of_lt h)
  · exact .inr (by rw [ZMod.val_add_of_le h]; omega)
theorem total_atMost {cap : ℕ} (hc : cap < P) (gr v : Fp) (F : Fp → ℕ → ℝ≥0∞) :
    ((Num.of 22 gr.val).atMost v cap).total view w F =
      if view w = v + gr then F (if v.val ≤ cap then 1 else 0) (w + 1) else 0 := by
  have h1 := ZMod.val_lt (v + gr)
  have h2 := ZMod.val_lt (v + gr - (cap : Fp))
  have h3 := ZMod.val_lt gr
  have h4 := ZMod.val_lt v
  have h5 := val_add_cases v gr
  have h6 := val_add_cases (v + gr - (cap : Fp)) cap
  rw [sub_add_cancel, ZMod.val_cast_of_lt hc] at h6
  rw [Num.atMost, total_bind, total_tellOne, val_of_val, total_bind,
    total_less (by norm_num) (val_lt gr) (Nat.lt_of_le_of_lt h1 P_lt), total_bind,
    total_less (by norm_num) (val_lt gr) (val_lt _), total_pure]
  refine if_congr Iff.rfl (congrArg (F · _) ?_) rfl
  split_ifs <;> first | (exfalso; omega) | ring
end MoulinUnaided.Box
