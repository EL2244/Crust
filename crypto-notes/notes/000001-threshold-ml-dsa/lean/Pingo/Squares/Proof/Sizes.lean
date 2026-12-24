import Pingo.Squares.Proof.Meets

/-! # Honest entries meet the bounds of the table -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation
open scoped RealInnerProductSpace

/-- `2⁻²⁴ Õ v`. -/
def turn (M : Fin 257 → Fin 257 → ℤ) (v : Glaze.Vec 257) : Glaze.Vec 257 :=
  WithLp.toLp 2 fun i => ∑ t, (M i t : ℝ) / 2 ^ 24 * v t
/-- `2⁻²⁴ Õᵀ k`. -/
def back (M : Fin 257 → Fin 257 → ℤ) (k : Glaze.Vec 257) : Glaze.Vec 257 :=
  WithLp.toLp 2 fun t => ∑ i, (M i t : ℝ) / 2 ^ 24 * k i

theorem inner_eq {n : ℕ} (u v : Glaze.Vec n) : ⟪u, v⟫ = ∑ i, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

theorem inner_turn (M : Fin 257 → Fin 257 → ℤ) (k v : Glaze.Vec 257) : ⟪k, turn M v⟫ = ⟪back M k, v⟫ := by
  simp only [inner_eq, turn, back, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring

variable {M : Fin 257 → Fin 257 → ℤ} {O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257} {ε : ℝ}

theorem norm_turn (h : Near ε M O) (v : Glaze.Vec 257) : ‖turn M v‖ ≤ (1 + ε) * ‖v‖ := by
  have h1 : ‖turn M v - O v‖ ≤ ε * ‖v‖ := h v
  have h2 := norm_add_le (turn M v - O v) (O v)
  rw [sub_add_cancel, O.norm_map] at h2
  linarith

theorem norm_back (h : Near ε M O) (hε : 0 ≤ ε) (k : Glaze.Vec 257) : ‖back M k‖ ≤ (1 + ε) * ‖k‖ := by
  have h1 := real_inner_le_norm k (turn M (back M k))
  rw [inner_turn, real_inner_self_eq_norm_sq] at h1
  have h2 := mul_le_mul_of_nonneg_left (norm_turn h (back M k)) (norm_nonneg k)
  rcases (norm_nonneg (back M k)).eq_or_lt with h3 | h3
  · rw [← h3]; positivity
  · exact le_of_mul_le_mul_right (by nlinarith) h3

theorem norm_real_le {n : ℕ} {v : Fin n → ℤ} {b : ℤ} (hb : 0 ≤ b) (h : ∑ i, v i ^ 2 ≤ b ^ 2) : ‖real v‖ ≤ b := by
  refine abs_le_of_sq_le_sq' ?_ (by exact_mod_cast hb) |>.2
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [real]
  exact_mod_cast h

theorem theta_le {r : Row} (h : Tuned r) : 10000 * (r.theta : ℤ) ≤ 24227 * 2 ^ 63 := by
  have hd := Scores.Proof.delta_mem
  have h0 : 0 < delta := by linarith [hd.1]
  have h1 : ((r.theta : ℤ) : ℝ) ≤ 2 ^ 63 / delta * (delta + 0.0226 * dev r + 1 / 10 ^ 5) := h.theta ▸ Int.floor_le _
  have h2 : 2 ^ 63 / delta * (delta + 0.0226 * dev r + 1 / 10 ^ 5) ≤ 2 ^ 63 * 2.4227 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h0, mul_assoc]
    have := h.deviation
    gcongr; linarith [hd.1]
  have : (10000 * (r.theta : ℤ) : ℝ) ≤ 24227 * 2 ^ 63 := by linarith
  exact_mod_cast this

theorem dev_eq (r : Row) : dev r = r.Bt * delta / 2 ^ 14 := by unfold dev varpi; field_simp

theorem half_near {r : Row} (h : Tuned r) : |(r.half : ℝ) - 2 ^ 34 * r.Bt ^ 2 * delta| ≤ 1 / 2 := by
  have h0 := Scores.Proof.delta_pos
  have e : 2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta) = 2 ^ 34 * r.Bt ^ 2 * delta := by unfold varpi; field_simp
  have := abs_sub_round (2 ^ 34 * r.Bt ^ 2 * delta : ℝ)
  rwa [← e, ← h.half, e, abs_sub_comm] at this

theorem half_le {r : Row} (h : Tuned r) : (r.half : ℤ) ≤ 6 * 2 ^ 63 := by
  have h1 := (abs_le.1 (half_near h)).2
  have h2 := h.deviation
  rw [dev_eq] at h2
  have h3 : (r.Bt : ℝ) ≤ 1028700 := by exact_mod_cast bt_le h.deviation
  have h4 : (0 : ℝ) ≤ r.Bt := Nat.cast_nonneg _
  have h5 : (r.Bt : ℝ) * (r.Bt * delta) ≤ 1028700 * (0.17 * 2 ^ 14) :=
    mul_le_mul h3 (by linarith) (mul_nonneg h4 Scores.Proof.delta_pos.le) (by norm_num)
  have : (r.half : ℝ) ≤ 6 * 2 ^ 63 := by nlinarith
  exact_mod_cast this

theorem sum_entry (f : Entry → ℝ) : ∑ e, f e = ∑ t, f (.inl (.dir t)) + f (.inl .u) + (f (.inr .wrap) + f (.inr .radius) +
    f (.inr .pad) + f (.inr .product) + f (.inr .gap) + f (.inr .carry) + f (.inr .y1) + f (.inr .y2) + f (.inr .z) +
    ∑ l, f (.inr (.shell l)) + ∑ l, f (.inr (.half l)) + ∑ j, f (.inr (.root1 j)) + f (.inr (.root3 0)) +
    ∑ j : Fin 3, f (.inr (.root3 j.succ)) + ∑ j, f (.inr (.root4 j)) + ∑ j, f (.inr (.root5 j)) + ∑ j, f (.inr (.root6 j))) := by
  have b1 : Function.Bijective fun o : Option (Fin 257) => o.elim Leaf.u Leaf.dir :=
    ⟨by rintro (_ | a) (_ | b) h <;> simp_all, by rintro (t | _); exacts [⟨some t, rfl⟩, ⟨none, rfl⟩]⟩
  have b2 : Function.Bijective (Sum.elim ![Later.wrap, .radius, .pad, .product, .gap, .carry, .y1, .y2, .z] <|
      Sum.elim Later.shell <| Sum.elim Later.half <| Sum.elim Later.root1 <| Sum.elim Later.root3 <| Sum.elim Later.root4 <|
      Sum.elim Later.root5 Later.root6) := by decide +kernel
  rw [Fintype.sum_sum_type, ← b1.sum_comp, ← b2.sum_comp, Fintype.sum_option]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Option.elim]
  rw [Fin.sum_univ_succ (n := 3)]
  simp only [Fin.sum_univ_succ (n := 8), Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem sq_le_sum {k : ℕ} (x : Fin k → ℤ) (j : Fin k) : x j ^ 2 ≤ ∑ i, x i ^ 2 :=
  single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)

theorem one_le {D : ℤ} {m a b : ℕ} (hb : 0 < b) (h : b * D ^ 2 ≤ a * 4 ^ m) : (D : ℝ) ^ 2 / 4 ^ m ≤ a / b := by
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hb), mul_comm]
  exact_mod_cast h

theorem many_le {k : ℕ} {D : Fin k → ℤ} {m a b : ℕ} (hb : 0 < b) (h : b * ∑ j, D j ^ 2 ≤ a * 4 ^ m) :
    ∑ j, (D j : ℝ) ^ 2 / 4 ^ m ≤ (a : ℝ) / b := by
  rw [← sum_div, div_le_div_iff₀ (by positivity) (by exact_mod_cast hb), mul_comm]
  exact_mod_cast h

namespace Secrets
variable {x : Secrets} {r : Row} {P : Public}

theorem norm_key (h : x.Honest r P) : ‖real (x.key r P)‖ ≤ r.Bt := by
  have := norm_real_le (v := x.key r P) (Int.natCast_nonneg r.Bt) (by
    have := (pad_mem h).2.2.1
    rw [key_sq]; unfold room at this; linarith)
  exact_mod_cast this

theorem product_eq : (x.product r P : ℝ) = 2 ^ 24 * ⟪real (x.key r P), turn P.matrix (real x.a)⟫ := by
  simp only [product, inner_eq, turn, real, mul_sum]
  push_cast
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring

theorem product_le (hr : dev r ≤ 0.17) (hn : Near close P.matrix O) (h : x.Honest r P) (hp : 0 ≤ x.slack) :
    |x.product r P| ≤ 2 ^ 24 * 8435520000 := by
  have h1 := abs_real_inner_le_norm (real (x.key r P)) (turn P.matrix (real x.a))
  have h2 : ‖real (x.key r P)‖ ≤ 1028700 := (norm_key h).trans (by exact_mod_cast bt_le hr)
  have h3 : ‖real x.a‖ ≤ (8200 : ℤ) := norm_real_le (by norm_num) (by unfold slack at hp; linarith)
  have h4 : ‖turn P.matrix (real x.a)‖ ≤ (1 + close) * 8200 :=
    (norm_turn hn _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h3) (by unfold close; norm_num))
  have h5 := h1.trans (mul_le_mul h2 h4 (norm_nonneg _) (by norm_num))
  have : |(x.product r P : ℝ)| ≤ 2 ^ 24 * 8435520000 := by
    rw [product_eq, abs_mul, abs_of_pos (by positivity)]
    gcongr
    exact h5.trans (by unfold close; norm_num)
  exact_mod_cast this

theorem radius_mem (h : x.Honest r P) : 2 ^ 15 ≤ x.radius ∧ x.radius ≤ 98377 ∧
    4 * x.radius * (Scores.ends (x.shell P) - x.radius) + 1 ≤ 4725500000 := by
  have fig : ∀ l < 16, 2 ^ 15 ≤ least l ∧ Scores.ends l ≤ 98377 ∧ Scores.ends l ≤ 2 * least l ∧
      4 * (least l : ℤ) * (Scores.ends l - least l) + 1 ≤ 4725500000 := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := fig _ (x.shell_mem P).1
  obtain ⟨h5, h6⟩ := h.radius
  have h7 : (Scores.ends (x.shell P) : ℤ) ≤ 2 * least (x.shell P) := by exact_mod_cast h3
  refine ⟨by omega, by omega, le_trans ?_ h4⟩
  nlinarith [mul_nonneg (sub_nonneg.2 h5) (show 0 ≤ x.radius + least (x.shell P) - Scores.ends (x.shell P) by omega)]

theorem mask_mem (x : Secrets) : 0 ≤ x.mask ∧ x.mask < 2 ^ 13 := by
  refine ⟨sum_nonneg fun l _ => mul_nonneg (by positivity) (by omega), ?_⟩
  have : x.mask ≤ ∑ l : Fin 13, (2 : ℤ) ^ l.val := sum_le_sum fun l _ => mul_le_of_le_one_right (by positivity) (by omega)
  exact this.trans_lt (by decide +kernel)

theorem score_lt (hr : Tuned r) (hn : Near close P.matrix O) (h : x.Honest r P) (hp : x.Passes r P) : |x.n| < 1520 := by
  have h1 := theta_le hr
  have h2 := half_le hr
  have h3 := product_le hr.deviation hn h hp.1
  obtain ⟨h4, h5, -⟩ := radius_mem h
  have h6 : |x.radius * x.product r P| ≤ 98377 * (2 ^ 24 * 8435520000) := by
    rw [abs_mul, abs_of_nonneg (by omega)]; gcongr
  have h7 := hp.2.2
  unfold gap at h7
  rw [abs_le] at h6 h7
  rw [abs_lt]
  omega
end Secrets

theorem table_of {known : Fin 13 → ℤ} {s : Shared ℤ} {θ : ℤ} (hθ : 10000 * θ ≤ 24227 * 2 ^ 63)
    (ha : ∀ t, |s.leaf (.dir t)| ≤ 2 ^ 13) (ha' : ∑ t, s.leaf (.dir t) ^ 2 ≤ 8200 ^ 2)
    (u : 0 ≤ s.leaf .u ∧ s.leaf .u < 2 ^ 32) (wrap : 0 ≤ s.later .wrap ∧ s.later .wrap ≤ 1)
    (shell : ∑ l, s.later (.shell l) ^ 2 ≤ 1) (ρ : 2 ^ 15 ≤ s.later .radius ∧ s.later .radius ≤ 98377)
    (pad : 0 ≤ s.later .pad ∧ s.later .pad ≤ 1028700) (hψ : |s.later .product| ≤ 2 ^ 24 * 8435520000)
    (hη : |s.later .gap| ≤ θ)
    (half : ∀ l, 0 ≤ s.later (.half l) - known l / 2 ∧ s.later (.half l) - known l / 2 ≤ 1)
    (carry : 0 ≤ s.later .carry ∧ s.later .carry ≤ 2) (r1 : ∑ j, s.later (.root1 j) ^ 2 ≤ 2 ^ 20)
    (r3 : ∑ j, s.later (.root3 j) ^ 2 ≤ 3 * 2 ^ 62) (three : ∑ j : Fin 3, s.later (.root3 j.succ) ^ 2 ≤ 14880000000)
    (r4 : ∑ j, s.later (.root4 j) ^ 2 ≤ 4725500000)
    (r56 : ∑ j, s.later (.root5 j) ^ 2 + ∑ j, s.later (.root6 j) ^ 2 ≤ 8229602)
    (y1 : s.later .gap ^ 2 + s.later .y1 ^ 2 ≤ θ ^ 2) (y1' : 0 ≤ s.later .y1 ∧ s.later .y1 ≤ θ)
    (y2 : s.later .y2 ^ 2 ≤ 2 * θ) (z : s.later .z ^ 2 ≤ 8 * θ) : Table known s := by
  have θ2 : 100 * θ ^ 2 ≤ 588 * 4 ^ 63 := by
    have : (10000 * θ) ^ 2 ≤ (24227 * 2 ^ 63) ^ 2 := pow_le_pow_left₀ (by omega) hθ 2
    rw [mul_pow] at this; omega
  have small : ∀ {D : ℤ} {k : ℕ} {b : ℤ}, D ^ 2 ≤ b → b < (2 ^ k) ^ 2 → |D - 0| < 2 ^ k := fun h1 h2 => by
    rw [sub_zero]; exact abs_lt_of_sq_lt_sq (h1.trans_lt h2) (by positivity)
  have others : ∀ e, (∀ t, e ≠ .inl (.dir t)) → |distance known s e| < 2 ^ (e.size + 2) := by
    rintro ((t | _) | (_ | l | _ | _ | _ | _ | l | _ | j | j | j | j | j | _ | _ | _)) he
    · exact absurd rfl (he t)
    · show |s.leaf .u - 2 ^ 31| < 2 ^ 33; rw [abs_lt]; omega
    · show |s.later .wrap - 0| < 2 ^ 2; rw [abs_lt]; omega
    · exact small (k := 2) ((sq_le_sum (fun l => s.later (.shell l)) l).trans shell) (by norm_num)
    · show |s.later .radius - 2 ^ 16| < 2 ^ 17; rw [abs_lt]; omega
    · show |s.later .pad - 2 ^ 19| < 2 ^ 21; rw [abs_lt]; omega
    · show |s.later .product - 0| < 2 ^ 59; rw [sub_zero]; omega
    · show |s.later .gap - 0| < 2 ^ 65; rw [sub_zero]; omega
    · show |s.later (.half l) - known l / 2| < 2 ^ 2; have := half l; rw [abs_lt]; omega
    · show |s.later .carry - 1| < 2 ^ 2; rw [abs_lt]; omega
    · exact small (k := 11) ((sq_le_sum (fun j => s.later (.root1 j)) j).trans r1) (by omega)
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact small (k := 33) ((sq_le_sum (fun j => s.later (.root3 j)) 0).trans r3) (by omega)
      · exact small (k := 18) ((sq_le_sum (fun j : Fin 3 => s.later (.root3 j.succ)) j).trans three) (by norm_num)
    · exact small (k := 17) ((sq_le_sum (fun j => s.later (.root4 j)) j).trans r4) (by omega)
    · exact small (k := 13) ((sq_le_sum (fun j => s.later (.root5 j)) j).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) |>.trans r56) (by omega)
    · exact small (k := 13) ((sq_le_sum (fun j => s.later (.root6 j)) j).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)) |>.trans r56) (by omega)
    · show |s.later .y1 - 0| < 2 ^ 65; rw [abs_lt]; omega
    · exact small (k := 34) y2 (by omega)
    · exact small (k := 35) z (by omega)
  have sq : ∀ {D lo hi c : ℤ}, lo ≤ D → D ≤ hi → -c ≤ lo → hi ≤ c → D ^ 2 ≤ c ^ 2 := fun h1 h2 h3 h4 =>
    sq_le_sq' (h3.trans h1) (h2.trans h4)
  have t1 : ∑ t, share known s (.inl (.dir t)) ≤ (25651 : ℕ) / (100 : ℕ) :=
    many_le (D := fun t => s.leaf (.dir t) - 0) (m := 9) (by norm_num) (by simp only [sub_zero]; omega)
  have t2 : share known s (.inl .u) ≤ (1 : ℕ) / (1 : ℕ) :=
    one_le (D := s.leaf .u - 2 ^ 31) (m := 31) one_pos (by
      have := sq (D := s.leaf .u - 2 ^ 31) (c := 2 ^ 31) le_rfl le_rfl (by omega) (by omega); omega)
  have t3 : share known s (.inr .wrap) ≤ (1 : ℕ) / (1 : ℕ) :=
    one_le (D := s.later .wrap - 0) (m := 0) one_pos (by
      have := sq (D := s.later .wrap - 0) (c := 1) le_rfl le_rfl (by omega) (by omega); omega)
  have t4 : ∑ l, share known s (.inr (.shell l)) ≤ (1 : ℕ) / (1 : ℕ) :=
    many_le (D := fun l => s.later (.shell l) - 0) (m := 0) one_pos (by simp only [sub_zero]; omega)
  have t5 : share known s (.inr .radius) ≤ (101 : ℕ) / (100 : ℕ) :=
    one_le (D := s.later .radius - 2 ^ 16) (m := 15) (by norm_num) (by
      have := sq (D := s.later .radius - 2 ^ 16) (c := 32841) le_rfl le_rfl (by omega) (by omega); omega)
  have t6 : share known s (.inr .pad) ≤ (1 : ℕ) / (1 : ℕ) :=
    one_le (D := s.later .pad - 2 ^ 19) (m := 19) one_pos (by
      have := sq (D := s.later .pad - 2 ^ 19) (c := 2 ^ 19) le_rfl le_rfl (by omega) (by omega); omega)
  have t7 : share known s (.inr .product) ≤ (97 : ℕ) / (100 : ℕ) :=
    one_le (D := s.later .product - 0) (m := 57) (by norm_num) (by
      rw [abs_le] at hψ
      have := sq (D := s.later .product - 0) (c := 2 ^ 24 * 8435520000) le_rfl le_rfl (by omega) (by omega); omega)
  have t8 : share known s (.inr .gap) + share known s (.inr .y1) ≤ (588 : ℕ) / (100 : ℕ) := by
    have := many_le (D := ![s.later .gap - 0, s.later .y1 - 0]) (m := 63) (a := 588) (b := 100) (by norm_num)
      (by simp only [Fin.sum_univ_two, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
    rwa [Fin.sum_univ_two] at this
  have t9 : ∑ l, share known s (.inr (.half l)) ≤ (13 : ℕ) / (1 : ℕ) :=
    many_le (D := fun l => s.later (.half l) - known l / 2) (m := 0) one_pos (by
      have := sum_le_card_nsmul univ (fun l => (s.later (.half l) - known l / 2) ^ 2) (1 ^ 2) fun l _ =>
        sq (half l).1 (half l).2 (by norm_num) le_rfl
      simpa using this)
  have t10 : share known s (.inr .carry) ≤ (1 : ℕ) / (1 : ℕ) :=
    one_le (D := s.later .carry - 1) (m := 0) one_pos (by
      have := sq (D := s.later .carry - 1) (c := 1) le_rfl le_rfl (by omega) (by omega); omega)
  have t11 : ∑ j, share known s (.inr (.root1 j)) ≤ (4 : ℕ) / (1 : ℕ) :=
    many_le (D := fun j => s.later (.root1 j) - 0) (m := 9) one_pos (by simp only [sub_zero]; omega)
  have t12 : share known s (.inr (.root3 0)) ≤ (3 : ℕ) / (1 : ℕ) :=
    one_le (D := s.later (.root3 0) - 0) (m := 31) one_pos (by
      have := sq_le_sum (fun j => s.later (.root3 j)) 0; simp only [sub_zero]; omega)
  have t13 : ∑ j : Fin 3, share known s (.inr (.root3 j.succ)) ≤ (347 : ℕ) / (100 : ℕ) :=
    many_le (D := fun j : Fin 3 => s.later (.root3 j.succ) - 0) (m := 16) (by norm_num) (by simp only [sub_zero]; omega)
  have t14 : ∑ j, share known s (.inr (.root4 j)) ≤ (441 : ℕ) / (100 : ℕ) :=
    many_le (D := fun j => s.later (.root4 j) - 0) (m := 15) (by norm_num) (by simp only [sub_zero]; omega)
  have t15 : ∑ j, share known s (.inr (.root5 j)) + ∑ j, share known s (.inr (.root6 j)) ≤
      (197 : ℕ) / (100 : ℕ) := by
    have := many_le (D := Fin.append (fun j => s.later (.root5 j) - 0) fun j => s.later (.root6 j) - 0) (m := 11)
      (a := 197) (b := 100) (by norm_num) (by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, sub_zero]; omega)
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at this
    exact this
  have t16 : share known s (.inr .y2) ≤ (243 : ℕ) / (100 : ℕ) :=
    one_le (D := s.later .y2 - 0) (m := 32) (by norm_num) (by simp only [sub_zero]; omega)
  have t17 : share known s (.inr .z) ≤ (243 : ℕ) / (100 : ℕ) :=
    one_le (D := s.later .z - 0) (m := 33) (by norm_num) (by simp only [sub_zero]; omega)
  push_cast at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  refine ⟨fun e => ?_, others, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith,
    by linarith, by rw [sum_entry]; linarith⟩
  by_cases he : ∃ t, e = .inl (.dir t)
  · obtain ⟨t, rfl⟩ := he
    show |s.leaf (.dir t) - 0| ≤ 2 ^ 13
    rw [sub_zero]; exact ha t
  · exact (others e fun t e' => he ⟨t, e'⟩).le.trans (pow_le_pow_right₀ one_le_two (by omega))


open Secrets in
theorem sizes_proof : Sizes := by
  intro r P x O known hr hn h ha hk hp
  have hs := score_lt hr hn h hp
  refine ⟨?_, hs⟩
  have hb := bt_le hr.deviation
  have hθ := theta_le hr
  have hψ := product_le hr.deviation hn h hp.1
  obtain ⟨ρ1, ρ2, ρ3⟩ := radius_mem h
  obtain ⟨p1, p2, p3, p4⟩ := pad_mem h
  obtain ⟨n1, n2⟩ := x.rank_number P
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := restSmall_proof _ (gap_room hp)
  have r1 := (roots1 hp).1
  obtain ⟨⟨r3, -⟩, r3'⟩ := x.roots3 r P
  have r4 := (roots4 h).1
  have r5 := (roots5 hr.deviation h).1
  have r6 := (roots6 hr.deviation h).1
  have hx := hp.2.1
  have hη := hp.2.2
  have three : ∑ j : Fin 3, x.later r P (.root3 j.succ) ^ 2 ≤ 14880000000 := by
    have : √((4 * x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) + 1 : ℤ) : ℝ) ≤ 3719600000 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, le_trans (by exact_mod_cast n2 : _ ≤ (3 * 2 ^ 62 : ℝ)) (by norm_num)⟩
    have : ((∑ j : Fin 3, x.later r P (.root3 j.succ) ^ 2 : ℤ) : ℝ) ≤ 14880000000 := by linarith
    exact_mod_cast this
  have wrap : 0 ≤ x.later r P .wrap ∧ x.later r P .wrap ≤ 1 := by
    have := h.u; have := h.shift; simp only [later]; omega
  have carry : 0 ≤ x.later r P .carry ∧ x.later r P .carry ≤ 2 := by
    have := carry_exact h.sent; have := x.mask_mem; have := ZMod.val_lt P.sent; rw [abs_lt] at hs; simp only [later]; omega
  have half : ∀ l, 0 ≤ x.later r P (.half l) - known l / 2 ∧ x.later r P (.half l) - known l / 2 ≤ 1 := fun l => by
    have := hk l; simp only [later]; omega
  have y1 : x.gap r P ^ 2 + x.later r P .y1 ^ 2 ≤ r.theta ^ 2 := by
    have := sq_nonneg (rest (r.theta ^ 2 - x.gap r P ^ 2)).2.1
    simp only [later]; linarith
  have y1' : x.later r P .y1 ≤ r.theta :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (x.gap r P)]) (Int.natCast_nonneg _)).2
  have y2 : x.later r P .y2 ^ 2 ≤ 2 * r.theta := g4.trans (by simp only [later] at y1'; linarith)
  have z : x.later r P .z ^ 2 ≤ 8 * r.theta := by
    have : x.later r P .z ^ 2 ≤ (2 * x.later r P .y2) ^ 2 := pow_le_pow_left₀ g5 g6 2
    linarith
  have shell : ∑ l, x.later r P (.shell l) ^ 2 ≤ 1 := by
    show ∑ l : Fin 15, (if x.shell P = l + 1 then (1 : ℤ) else 0) ^ 2 ≤ 1
    have := (x.shell_mem P).1
    generalize x.shell P = k at *
    interval_cases k <;> decide
  beta_reduce at r1 r3 r4 r5 r6
  exact table_of hθ ha (by have := hp.1; unfold slack at this; show ∑ t, x.a t ^ 2 ≤ _; omega) h.u wrap shell ⟨ρ1, ρ2⟩
    ⟨p1, p2.trans (by omega)⟩ hψ hη half carry (r1.le.trans (by omega)) (r3.le.trans n2) three (r4.le.trans ρ3)
    ((add_le_add r5.le r6.le).trans (by omega)) y1 ⟨g2, y1'⟩ y2 z

end Pingo.Squares
