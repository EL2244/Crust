import Pingo.Sizes.Proof.Ramp
import Pingo.Ramp.Proof.Columns
/-! The numbers of the table, in exact fractions. -/
noncomputable section
namespace Pingo.Sizes.Proof
open Finset Common Common.Gauss Pingo.Ramp.Proof

variable (r : Row) (h : ℚ)
/-- The numbers of a row as fractions, with the noises scaled by `a` and the pieces by `b`. -/
def listedQ : Finset ℕ := if r.centre.isSome then insert 0 (r.sizes.map (·.1)).toFinset else (r.sizes.map (·.1)).toFinset
def varQ (s : ℕ) : ℚ :=
  if s = 0 then r.X * (r.centre.map fun w => (⌈w * h⌉ : ℚ)).getD 0 else ⌈(r.sizes.lookup s).getD 0 * h⌉
def spreadQ (a b : ℚ) : ℚ :=
  (1 / (r.X.choose r.g * (b * ⌈r.v * h⌉)) + ∑ s ∈ listedQ r, (r.g.choose s : ℚ) ^ 2 / (r.X.choose s * (a * varQ r h s)))⁻¹
def leastQ : ℚ := (1 / (⌈r.v * h⌉ : ℚ) + ∑ s ∈ listedQ r, (r.g.choose s : ℚ) / varQ r h s)⁻¹

theorem listed_eq : (r.key h).listed = listedQ r := by simp [Key.listed, Row.key, listedQ]
theorem var_eq (s : ℕ) : (r.key h).var s = varQ r h s := by
  unfold Key.var varQ Row.key
  cases r.centre <;> split_ifs <;> simp
theorem spread_eq : (r.key h).spread = spreadQ r h 1 1 := by
  simp only [Key.spread, spreadQ, listed_eq, var_eq, Key.pieces]; simp [Row.key]
theorem least_eq : (r.key h).least = leastQ r h := by
  simp only [Key.least, leastQ, listed_eq, var_eq]; simp [Row.key]

/-- The checks on one part. -/
def Part : Prop := (1 ≤ r.g ∧ r.g ≤ r.X) ∧
  (∀ s ∈ r.sizes.map (·.1), 1 ≤ s ∧ s < r.g ∧ 0 < ⌈(r.sizes.lookup s).getD 0 * h⌉) ∧ 0 < ⌈r.v * h⌉ ∧ 175000 ≤ leastQ r h ∧
  (∀ w ∈ r.centre, 175000 ≤ ⌈w * h⌉) ∧ 1 ≤ spreadQ r h 1 1 / h ∧ spreadQ r h 1 1 / h ≤ 1.0005
instance : Decidable (Part r h) := by unfold Part; infer_instance

theorem checks : ∀ r ∈ rows, Part r hard.1 ∧ Part r hard.2 ∧ r.X.choose r.g = r.hidden ∧
    ∑ s ∈ (r.sizes.map (·.1)).toFinset, r.X.choose s = r.groups ∧ Near (leastQ r hard.2) r.least ∧ r.draws ≤ 130 ∧
    r.hidden + 2 * r.X ≤ 24990 ∧ leastQ r hard.2 ≤ leastQ r hard.1 ∧ ∀ w ∈ r.centre, ⌈w * hard.2⌉ ≤ ⌈w * hard.1⌉ := by
  decide +kernel

theorem theta_anti {x y : ℝ} (h : 0 < x) (l : x ≤ y) : theta y ≤ theta x := delta_antitone (Real.sqrt_pos.2 h) (Real.sqrt_le_sqrt l)
theorem theta_small {x : ℝ} (h : 18 ≤ x) : theta (x / 2) ≤ 2⁻¹ ^ 255 := by
  refine (delta_antitone (by norm_num) (Real.le_sqrt_of_sq_le (by linarith))).trans (delta_three_le.trans ?_)
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

theorem theta_tiny {x : ℝ} (h : 175000 ≤ x) : theta (x / 2) ≤ 2 ^ (-2000100 : ℝ) := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have s : √(x / 2) ^ 2 = x / 2 := Real.sq_sqrt (by linarith)
  refine delta_le_rpow (Real.sqrt_pos.2 (by linarith)) ?_ ?_ <;> rw [s] <;> nlinarith

variable {r h}
theorem Part.least (p : Part r h) : 175000 ≤ (r.key h).least := by rw [least_eq]; exact_mod_cast p.2.2.2.1
theorem Part.centre (p : Part r h) : ∀ w₀ ∈ (r.key h).centre, 175000 ≤ w₀ := fun w₀ e => by
  obtain ⟨w, a, rfl⟩ := Option.mem_map.1 e
  exact_mod_cast p.2.2.2.2.1 w a
theorem Part.ok (p : Part r h) : (r.key h).Ok :=
  ⟨p.1, fun s hs => by
      obtain ⟨a, b, c⟩ := p.2.1 s (List.mem_toFinset.1 hs)
      exact ⟨a, b, Int.cast_pos.2 c⟩, Int.cast_pos.2 p.2.2.1, (theta_small (p.least.trans' (by norm_num))).trans (by norm_num),
    fun w₀ e => ⟨by linarith [p.centre w₀ e], (theta_small ((p.centre w₀ e).trans' (by norm_num))).trans (by norm_num)⟩⟩
theorem Part.kept (p : Part r h) : (r.key h).spread / h ∈ Set.Icc (1 : ℝ) 1.0005 := by
  rw [spread_eq]; exact ⟨by exact_mod_cast p.2.2.2.2.2.1, by
    have := (Rat.cast_le (K := ℝ)).2 p.2.2.2.2.2.2
    push_cast at this; exact this⟩

theorem within_both {β γ : Type} {x x' : ℝ} {p q : PMF β} {p' q' : PMF γ} (h : Within x p q) (h' : Within x' p' q') :
    Within (1280 * x + 1536 * x') (both p p') (both q q') := by
  have a := within_indep (κ := Fin 1280) (x := fun _ => x) fun _ => h
  have b := within_indep (κ := Fin 1536) (x := fun _ => x') fun _ => h'
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at a b
  exact (a.bind _).trans (Within.bind_right _ fun _ => b.bind _)

theorem rowsClaim : Rows := fun r hr => by
  obtain ⟨p1, p2, c1, c2, near, dr, few, l1, l2⟩ := checks r hr
  have pc : ∀ h, (r.key h).pieces = r.hidden := fun _ => c1
  have t0 : ∀ x, 0 ≤ theta x := fun _ => delta_nonneg _
  have X0 : (0 : ℝ) ≤ r.X := Nat.cast_nonneg _
  have H0 : (0 : ℝ) ≤ r.hidden := Nat.cast_nonneg _
  have few : (r.hidden : ℝ) + 2 * r.X ≤ 24990 := by exact_mod_cast few
  have a := theta_tiny p2.least
  have mem : (r.key hard.2).loss ∈ Set.Icc (0 : ℝ) (3 * 24990 * 2 ^ (-2000100 : ℝ)) ∧ (r.key hard.1).loss ≤ (r.key hard.2).loss := by
    have b : theta ((r.key hard.1).least / 2) ≤ theta ((r.key hard.2).least / 2) :=
      theta_anti (by linarith [p2.least]) (by rw [least_eq, least_eq]; gcongr)
    have a0 := t0 ((r.key hard.2).least / 2)
    have c := p2.centre
    simp only [Key.loss, pc]
    generalize theta ((r.key hard.2).least / 2) = x at *
    generalize theta ((r.key hard.1).least / 2) = y at *
    cases e : r.centre with
    | none =>
      simp only [Row.key, e, Option.map_none, Option.getD_none]
      generalize (2 : ℝ) ^ (-2000100 : ℝ) = z at *
      exact ⟨⟨by positivity, by nlinarith⟩, by nlinarith⟩
    | some w =>
      simp only [Row.key, e, Option.map_some, Option.getD_some] at c ⊢
      have l : (⌈w * hard.2⌉ : ℝ) ≤ ⌈w * hard.1⌉ := Int.cast_le.2 (l2 w e)
      have d : theta (⌈w * hard.1⌉ / 2) ≤ theta (⌈w * hard.2⌉ / 2) := theta_anti (by linarith [c _ rfl]) (by linarith)
      have d1 := theta_tiny (c _ rfl)
      have d0 := t0 (⌈w * hard.2⌉ / 2)
      generalize (2 : ℝ) ^ (-2000100 : ℝ) = z at *
      exact ⟨⟨by positivity, by nlinarith⟩, by nlinarith⟩
  have z1 : (2 : ℝ) ^ (-2000100 : ℝ) ≤ 2⁻¹ ^ 255 := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have z2 : (2 : ℝ) ^ (-2000000 : ℝ) = 2 ^ 100 * 2 ^ (-2000100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
  have z3 : (0 : ℝ) < 2 ^ (-2000100 : ℝ) := by positivity
  refine ⟨p1.ok, p2.ok, p1.kept, p2.kept, pc _, c2, by rw [least_eq]; exact near.round, dr, ?_, ?_, ?_⟩
  · have := emb_mem (n := 24990) (δ := (r.key hard.2).loss / (3 * 24990)) le_rfl (by linarith [mem.1.1])
      (by rw [div_le_iff₀ (by norm_num)]; linarith [mem.1.2])
    convert this using 1
    rw [Row.emb, Row.loss]; push_cast; ring
  · rw [Row.loss, z2]; linarith [mem.1.2]
  · exact (within_both (hiddenSum _ p1.ok) (hiddenSum _ p2.ok)).mono (by rw [Row.loss]; linarith [mem.2])

end Pingo.Sizes.Proof
