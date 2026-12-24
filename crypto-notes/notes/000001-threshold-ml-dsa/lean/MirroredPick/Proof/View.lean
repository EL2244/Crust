import MirroredPick.Statement.View
import MirroredPick.Proof.Mirror
import Common.Ladder.Proof.Convolve
/-! # Masks, top parts and the simulator -/
noncomputable section
namespace MirroredPick
open Classical Finset Common
open scoped ENNReal

theorem mean_interval (n : ℕ) [NeZero n] (g : ℤ → ℝ≥0∞) :
    mean (interval 0 (n - 1)) g = mean (unif (Fin n)) fun v => g v.val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [interval, mean_map']
  simp only [zero_add]
  rfl

/-- A uniform digit over a uniform digit is a uniform number. -/
theorem mean_mix {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (g : ℤ → ℝ≥0∞) :
    (mean (interval 0 (a - 1)) fun x => mean (interval 0 (b - 1)) fun y => g (b * x + y)) =
      mean (interval 0 (a * b - 1)) g := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  simp only [mean_interval]
  rw [← mean_unif_congr finProdFinEquiv, mean_unif_prod]
  refine mean_congr _ fun x _ => mean_congr _ fun y _ => congrArg g ?_
  simp only [finProdFinEquiv_apply_val]
  push_cast
  ring

theorem mean_sign (σ' : ℤˣ) (g : ℤ → ℝ≥0∞) :
    (mean (unif ℤˣ) fun η => g ((1 + η * σ') / 2)) = mean (interval 0 (2 - 1)) g := by
  rw [mean_interval, mean_unif, mean_unif, UnitsInt.univ, sum_pair (by decide), Fin.sum_univ_two, Fintype.card_units_int,
    Fintype.card_fin]
  rcases Int.units_eq_one_or σ' with rfl | rfl
  · rw [add_comm]; rfl
  · rfl

namespace Row
variable {r : Row} (hr : r.Ok)
include hr

theorem low_cells : 2 ^ r.l * (r.U / 2 ^ r.l) = r.U := by
  refine Nat.mul_div_cancel' ?_
  have h : 2 ^ r.l * 2 ^ r.n ∣ r.U * 2 ^ r.n := by
    rw [cells hr, ← pow_add]
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by have := hr.2.1; have := hr.2.2.1; omega)) _
  exact Nat.dvd_of_mul_dvd_mul_right (by positivity) h

theorem low_pos : 0 < r.U / 2 ^ r.l := by
  have h1 := low_cells hr
  have h2 := U_ge hr
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [h] at h1
  omega

theorem fill_eq : r.fill = interval 0 (r.line - 1) := by
  have e : 2 ^ (r.n + r.l) / r.ϰ * (r.U / 2 ^ r.l) = r.line := by
    have h1 := cells hr
    have h2 := low_cells hr
    obtain ⟨m, hm⟩ : ∃ m, r.n = m + 3 := ⟨r.n - 3, by have := hr.1; omega⟩
    rw [hm] at h1 ⊢
    generalize r.U / 2 ^ r.l = W at *
    rw [← h2] at h1
    have h3 : 2 ^ (m + 3 + r.l) = 2 ^ m * 2 ^ r.l * 8 := by ring
    have h4 : 2 ^ m * 2 ^ r.l * W * 8 = 524243 * 2 ^ 53 := by rw [← h1]; ring
    rcases line_eq hr with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, h3]
    · rw [show 2 ^ m * 2 ^ r.l * 8 / 4 = 2 ^ m * 2 ^ r.l * 2 by omega, mul_right_comm]; omega
    · rw [Nat.mul_div_cancel _ (by norm_num)]; omega
  have p : 0 < 2 ^ (r.n + r.l) / r.ϰ := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h] at e
    rcases line_eq hr with ⟨-, e2⟩ | ⟨-, e2⟩ <;> omega
  refine ext_mean fun g => ?_
  rw [← e, ← mean_mix p (low_pos hr)]
  simp only [fill, mean_bind', mean_pure']

theorem mask_eq (σ' : ℤˣ) : r.mask σ' = (interval 0 (P - 2)).map fun ρ : ℤ =>
    (ρ, if ρ / r.U / 2 ^ (r.n - 1) = 1 then σ' else -σ', ρ / r.U % 2 ^ (r.n - 1)) := by
  have U0 : 0 < r.U := by have := U_ge hr; omega
  have lc := low_cells hr
  have e : P - 2 = 2 * 2 ^ (r.n - 1) * (2 ^ r.l * (r.U / 2 ^ r.l)) - 1 := by
    rw [lc, ← pow_succ', show r.n - 1 + 1 = r.n by have := hr.1; omega, mul_comm, cells hr, P_eq]
    rfl
  refine ext_mean fun g => ?_
  rw [mean_map, e, ← mean_mix (by positivity) (by rw [lc]; exact U0), ← mean_mix (a := 2) (by norm_num) (by positivity),
    ← mean_sign σ']
  simp only [mask, mean_bind', mean_pure']
  refine mean_congr _ fun η _ => mean_congr _ fun b hb => ?_
  rw [← mean_mix (by positivity) (low_pos hr)]
  refine mean_congr _ fun low hl => mean_congr _ fun first hf => congrArg g ?_
  rw [lc]
  have hb := mem_interval.1 hb
  have hl := mem_interval.1 hl
  have hf := mem_interval.1 hf
  have W0 := low_pos hr
  have H0 : 0 < 2 ^ (r.n - 1) := by positivity
  have L0 : 0 < 2 ^ r.l := by positivity
  have cast : ((2 ^ (r.n - 1) : ℕ) : ℤ) = 2 ^ (r.n - 1) := by push_cast; rfl
  have lcz : ((2 ^ r.l : ℕ) : ℤ) * (r.U / 2 ^ r.l : ℕ) = r.U := by exact_mod_cast lc
  rw [← cast]
  generalize 2 ^ (r.n - 1) = H, 2 ^ r.l = L, r.U / 2 ^ r.l = W at *
  have lo : 0 ≤ (W : ℤ) * low + first ∧ (W : ℤ) * low + first < r.U := by
    have : (W : ℤ) * low ≤ W * (L - 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have : 0 ≤ (W : ℤ) * low := mul_nonneg (by omega) hl.1
    constructor
    · omega
    · have : first < W := by omega
      nlinarith
  have d (x : ℤ) : (r.U * x + (W * low + first)) / r.U = x := by
    rw [add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt lo.1 lo.2, zero_add]
  have d2 (x : ℤ) : (H * x + b) / H = x := by
    rw [add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hb.1 (by omega), zero_add]
  have m2 (x : ℤ) : (H * x + b) % H = b := by
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb.1 (by omega)]
  rw [d, d2, m2, add_assoc]
  rcases Int.units_eq_one_or η with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl <;> rfl

theorem top_lt {z : ZMod P} (hz : z ≠ -1) : z.val / r.U < 2 ^ r.n := by
  have h1 := z.val_lt
  have h2 : z.val ≠ P - 1 := fun e => hz (by
    rw [← ZMod.natCast_zmod_val z, e, Nat.cast_sub (by rw [P_eq]; omega), ZMod.natCast_self]; simp)
  have h3 := P_eq
  rw [Nat.div_lt_iff_lt_mul (by have := U_ge hr; omega), mul_comm, cells hr]
  omega

end Row

theorem masks_hold : Masks := fun _ hr => ⟨Row.mask_eq hr, Row.fill_eq hr⟩

theorem topParts : TopParts := fun _ _ hr hv _ _ ha => ⟨Row.top_lt hr hv, Row.top_lt hr (Kit.second_passes ha)⟩

variable {above : ℕ → Bool} {lo part w : ℕ} {next : ℕ → Run} {x : ℕ × Bool}

theorem level_path (hx : x ∈ (level above lo part w next).2) :
    (∃ i ≤ w, x = (lo + i * part, above (lo + i * part))) ∨ ∃ j ≤ w, x ∈ (next j).2 := by
  unfold level at hx
  simp only [List.mem_append, List.mem_map, List.mem_range'_1] at hx
  rcases hx with ⟨i, hi, rfl⟩ | hx
  · exact .inl ⟨i, by omega, rfl⟩
  · split_ifs at hx
    · exact .inr ⟨_, (card_filter_le _ _).trans (by simp), hx⟩
    · cases hx

theorem later_path : ∀ {bs : List ℕ} {lo : ℕ}, (∀ b ∈ bs, 2 ≤ b) → x ∈ (later above bs lo).2 →
    x.2 = above x.1 ∧ x.1 ≤ lo + bs.prod
  | [], _, _, hx => by cases hx
  | b :: bs, lo, hb, hx => by
    have b2 := hb b (by simp)
    have m (j : ℕ) (hj : j ≤ b - 1) : j * bs.prod + bs.prod ≤ b * bs.prod := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    rw [List.prod_cons]
    rcases level_path hx with ⟨i, hi, rfl⟩ | ⟨j, hj, h⟩
    · exact ⟨rfl, by have := m i hi; simp only; omega⟩
    · obtain ⟨h1, h2⟩ := later_path (fun x hx => hb x (by simp [hx])) h
      exact ⟨h1, by have := m j hj; omega⟩

theorem search_path {b₁ : ℕ} {bs : List ℕ} (hb : ∀ b ∈ bs, 2 ≤ b) (hx : x ∈ (search b₁ bs above).2) :
    x.2 = above x.1 ∧ x.1 ≤ b₁ * bs.prod := by
  rcases level_path hx with ⟨i, hi, rfl⟩ | ⟨j, hj, h⟩
  · exact ⟨rfl, by have := Nat.mul_le_mul_right bs.prod hi; simp only; omega⟩
  · split_ifs at h with c
    · cases h
    obtain ⟨h1, h2⟩ := later_path hb h
    refine ⟨h1, h2.trans ?_⟩
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)

theorem above_self {n v : ℕ} : Above n v v 1 := by
  simp only [Above, TopZero, sub_self, Int.zero_emod, iff_true]; positivity

theorem not_above_flip {n v : ℕ} (hn : 1 ≤ n) (hv : v < 2 ^ n) : ¬ Above n v ((v + 2 ^ (n - 1)) % 2 ^ n) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Above, TopZero, iff_true, Nat.add_sub_cancel, not_lt]
  have e : ((v : ℤ) - ((v + 2 ^ m) % 2 ^ (m + 1) : ℕ)) % 2 ^ (m + 1) = 2 ^ m % 2 ^ (m + 1) := by
    push_cast
    rw [Int.sub_emod, Int.emod_emod_of_dvd _ dvd_rfl, ← Int.sub_emod, ← Int.add_emod_right]
    congr 1; ring
  have p : (0 : ℤ) < 2 ^ m := by positivity
  rw [e, Int.emod_eq_of_lt p.le (by rw [pow_succ]; omega)]

theorem simulated_of (hs : Shown) : Simulated := fun ν hν hv => by
  have hr := hν.1
  refine ext_mean fun g => ?_
  rw [mean_bind, Nonce.game, mean_bind]
  simp only [Nonce.whole, mean_bind', mean_pure', Nonce.mean_under, mean_map]
  refine mean_congr _ fun σ _ => mean_congr _ fun y _ => ?_
  simp only [Nonce.verdicts, Kit.verdict]
  rw [Ladder.each_map, mean_map]
  refine mean_congr _ fun a ha => ?_
  set ρ : ℕ → ℕ := fun i => ((ν.kit i).v - (ν.kit i).masked ν.toRow (σ * (ν.point σ y - ν.S i)) - a (Fin.ofNat _ i)).val / ν.U
  have run : search ν.b₁ ν.bs (ν.look fun i => decide ((ν.kit i).Zero ν.toRow (σ * (ν.point σ y - ν.S i)) (a i) ↔ σ = 1)) =
      search ν.b₁ ν.bs fun i => decide (Above ν.n (ν.top i) (ρ i) σ) :=
    search_congr hν.2.2.1 fun i hi => by
      simp only [Nonce.look, Nonce.val_ofNat (mem_Icc.1 hi).2, Kit.Zero, if_neg (hv i)]
      exact decide_eq_decide.2 Iff.rfl
  rw [run]
  generalize hp : (search ν.b₁ ν.bs fun i => decide (Above ν.n (ν.top i) (ρ i) σ)) = z
  have entry {x : ℕ × Bool} (hx : x ∈ z.2) : x.2 = decide (Above ν.n (ν.top x.1) (ρ x.1) σ) ∧ x.1 ≤ ν.K :=
    search_path hν.2.2.1 (hp ▸ hx)
  have good {x : ℕ × Bool} (hx : x ∈ z.2) : (ν.top x.1 < 2 ^ ν.n ∧ ρ x.1 < 2 ^ ν.n ∧
      (if (x.1, true) ∈ z.2 then ν.top x.1 else (ν.top x.1 + 2 ^ (ν.n - 1)) % 2 ^ ν.n) < 2 ^ ν.n) ∧
      (Above ν.n (ν.top x.1) (ρ x.1) σ ↔
        Above ν.n (ν.top x.1) (if (x.1, true) ∈ z.2 then ν.top x.1 else (ν.top x.1 + 2 ^ (ν.n - 1)) % 2 ^ ν.n) 1) := by
    have t : ν.top x.1 < 2 ^ ν.n := Row.top_lt hr (hv _)
    have s := each_support ha (Fin.ofNat _ x.1)
    simp only [Nonce.val_ofNat (entry hx).2] at s
    refine ⟨⟨t, Row.top_lt hr (Kit.second_passes s), ?_⟩, ?_⟩
    · split_ifs
      exacts [t, Nat.mod_lt _ (by positivity)]
    · split_ifs with c
      · exact iff_of_true (of_decide_eq_true (entry c).1.symm) above_self
      · refine iff_of_false (fun h => c ?_) (not_above_flip (by have := hr.1; omega) t)
        have e : x = (x.1, true) := Prod.ext rfl ((entry hx).1.trans (decide_eq_true h))
        exact e ▸ hx
  have same : ν.view z.2 ρ σ = ν.simulate z.2 := by
    simp only [Nonce.simulate, Nonce.view]
    refine congrArg _ ((hs ν.n hr.1 hr.2.1 _ _ _ _ _ σ 1 fun i => ?_).1 fun i => ?_) <;> rcases i with i | i
    · exact (good (List.mem_of_mem_take (List.get_mem _ i))).1
    · exact (good (List.mem_of_mem_drop (List.get_mem _ i))).1
    · exact (good (List.mem_of_mem_take (List.get_mem _ i))).2
    · exact (good (List.mem_of_mem_drop (List.get_mem _ i))).2
  rw [same]

end MirroredPick
