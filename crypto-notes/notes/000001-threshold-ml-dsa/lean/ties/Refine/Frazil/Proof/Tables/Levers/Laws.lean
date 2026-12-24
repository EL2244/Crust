import Refine.Frazil.Proof.Tables.Levers.Masses
/-! # From the masses of the deeper tables to their laws -/
noncomputable section
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Finset
open Common hiding weight
open frazil.tables.levers (Deeper)
open _root_.MoulinCores.Circuits (Bit Pick numberEquiv)
open _root_.MoulinTables.Run.Rows (weight sum_first)
open scoped ENNReal

theorem mean_pick (a t : ℕ) (F : ℕ → ℕ → ℝ≥0∞) : mean (unif (Pick a t)) (fun ω => F (first (List.ofFn ω.2)) (number (List.ofFn ω.1))) =
    (∑ G ∈ range (t + 1), ∑ y ∈ range (2 ^ a), weight t G * F G y) * 2⁻¹ ^ (a + t) := by
  simp only [first_ofFn, number_ofFn]
  rw [mean_unif, Fintype.sum_prod_type, show (Fintype.card (Pick a t) : ℝ≥0∞) = 2 ^ (a + t) by simp [pow_add],
    sum_congr rfl fun (x : Fin a → Bit) _ => sum_first t fun G => F G (MoulinCores.Circuits.number x), div_eq_mul_inv,
    ENNReal.inv_pow, sum_comm (s := range (t + 1))]
  congr 1
  exact ((numberEquiv a).sum_comp fun y => ∑ G ∈ range (t + 1), (weight t G : ℝ≥0∞) * F G y.val).trans
    (Fin.sum_univ_eq_sum_range (fun y => ∑ G ∈ range (t + 1), (weight t G : ℝ≥0∞) * F G y) _)
theorem mean_law {n k : ℕ} (f : ℕ → ℕ) (total : ∑ j : Fin (n + 1), f j = 2 ^ k) (g : ℕ → ℝ≥0∞) :
    mean (law fun j : Fin (n + 1) => f j) g = (∑ m ∈ range (n + 1), f m * g m) * 2⁻¹ ^ k := by
  rw [law, mean_map, mean, tsum_fintype, ← Fin.sum_univ_eq_sum_range (fun m => (f m : ℝ≥0∞) * g m), sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [MoulinCores.CoinCheck.byMass_eq _ total (by positivity), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow,
    mul_right_comm]
/-- A sum over rows and cells, sorted by the value. -/
theorem sum_values {k n Y : ℕ} (R : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (h : ∀ G < k, ∀ y < Y, R G y < n) (g : ℕ → ℝ≥0∞) :
    ∑ G ∈ range k, ∑ y ∈ range Y, (c G : ℝ≥0∞) * g (R G y) =
      ∑ m ∈ range n, (∑ G ∈ range k, ∑ y ∈ range Y, if R G y = m then c G else 0 : ℕ) * g m := by
  simp only [Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul]
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun G hG => ?_
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_ite_eq, if_pos (mem_range.2 (h G (mem_range.1 hG) y (mem_range.1 hy)))]

theorem getD_range (f : ℕ → ℕ) {n m : ℕ} (h : m < n) : ((List.range n).map f).getD m 0 = f m := by simp [h]
theorem placed_ofFn (T : Deeper) {a : ℕ} (ω : Pick a 17) (β : Bit) (v : ℕ) : placed T (a + 2) (.ofFn ω.1 ++ .ofFn ω.2 ++ [β]) v =
    if first (.ofFn ω.2) = 17 then v else halfAt (nats T.own.val) (nats T.halves.val) a (β = 1) (first (.ofFn ω.2)) (number (.ofFn ω.1)) := by
  have e1 : fairOf (a + 2) (.ofFn ω.1 ++ .ofFn ω.2 ++ [β]) = .ofFn ω.2 := by
    rw [fairOf, List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
  have e2 : (List.ofFn ω.1 ++ .ofFn ω.2 ++ [β]).take a = .ofFn ω.1 := by rw [List.append_assoc, List.take_left' (by simp)]
  have e3 : (List.ofFn ω.1 ++ .ofFn ω.2 ++ [β]).drop (a + 2 + 15) = [β] := List.drop_left' (by simp)
  simp only [placed, e1, e2, e3, halfAt, ownAt, Nat.add_sub_cancel, List.cons.injEq, and_true, decide_eq_true_eq]

theorem row_mass {l : List U8} {n a s : ℕ} (h : l.length = 2 ^ a * (s + 1)) (hl : ∀ x ∈ l, x.val < n + 1)
    (total : ∑ j : Fin (n + 1), rowMass (nats l) a s j = 2 ^ (a + s)) : rowLaw l a s = law fun j : Fin (n + 1) => rowMass (nats l) a s j :=
  row_law (ms := (List.range (n + 1)).map (rowMass (nats l) a s)) (fun j => (getD_range _ j.2).symm) total
    ⟨by simpa using h, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hl y hy, fun m hm => (getD_range (rowMass (nats l) a s) hm).symm⟩
theorem cell_mass {T : tables.Table} {n a : ℕ} (hn : n + 1 = 2 ^ a) (h : T.cells.val.length = 2 ^ a)
    (hl : ∀ y ∈ T.cells.val, y.1.val < 2 ^ T.bits.val ∧ y.2.val < 2 ^ a)
    (total : ∑ j : Fin (n + 1), cellMass (pairs T.cells.val) T.bits.val j = 2 ^ (a + T.bits.val)) :
    cellLaw T a = law fun j : Fin (n + 1) => cellMass (pairs T.cells.val) T.bits.val j :=
  cell_law (ms := (List.range (n + 1)).map (cellMass (pairs T.cells.val) T.bits.val)) (fun j => (getD_range _ j.2).symm) total
    ⟨by simpa [pairs] using h, hn.le, fun x hx => by
      obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hx)
      have := List.snd_lt_of_mem_zipIdx hx
      simp only [pairs, List.length_map] at this
      rw [← e, hn]
      exact ⟨(hl y hy).1, (hl y hy).2, .inl (by omega)⟩, fun m hm => (getD_range (cellMass (pairs T.cells.val) T.bits.val) hm).symm⟩
theorem mean_bit (f : Bool → ℝ≥0∞) : mean (unif Bit) (fun β => f (β = 1)) = (f false + f true) * 2⁻¹ := by
  rw [mean_unif, div_eq_mul_inv]
  exact congrArg₂ _ (Fin.sum_univ_two _) (by simp)
/-- The own rows in two halves and the deep rows, in units of the cells. -/
theorem mix (a s : ℕ) (H : Bool → ℕ → ℕ → ℝ≥0∞) (D : ℝ≥0∞) :
    (∑ G ∈ range (17 + 1), ∑ y ∈ range (2 ^ a), weight 17 G * if G = 17 then D * 2⁻¹ ^ (a + 1 + s) else (H false G y + H true G y) * 2⁻¹) *
      2⁻¹ ^ (a + 17) = (D + 2 ^ s * (∑ G ∈ range 17, ∑ y ∈ range (2 ^ a), weight 17 G * H false G y +
        ∑ G ∈ range 17, ∑ y ∈ range (2 ^ a), weight 17 G * H true G y)) * 2⁻¹ ^ (a + 2 + (s + 16)) := by
  have e : ∑ G ∈ range 17, ∑ y ∈ range (2 ^ a), (weight 17 G : ℝ≥0∞) * (if G = 17 then D * 2⁻¹ ^ (a + 1 + s) else
      (H false G y + H true G y) * 2⁻¹) = (∑ G ∈ range 17, ∑ y ∈ range (2 ^ a), (weight 17 G : ℝ≥0∞) * H false G y +
      ∑ G ∈ range 17, ∑ y ∈ range (2 ^ a), (weight 17 G : ℝ≥0∞) * H true G y) * 2⁻¹ := by
    simp only [← sum_add_distrib, sum_mul]
    exact sum_congr rfl fun G hG => sum_congr rfl fun y _ => by rw [if_neg (mem_range.1 hG).ne]; ring
  have u (k : ℕ) : (2 : ℝ≥0∞) ^ k * 2⁻¹ ^ k = 1 := by rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
  rw [sum_range_succ, e]
  simp only [if_true]
  rw [show weight 17 17 = 1 from rfl, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  generalize (∑ G ∈ range 17, ∑ y ∈ range (2 ^ a), (weight 17 G : ℝ≥0∞) * H false G y +
      ∑ G ∈ range 17, ∑ y ∈ range (2 ^ a), (weight 17 G : ℝ≥0∞) * H true G y) = A
  have ua := u a
  have us := u s
  generalize (2⁻¹ : ℝ≥0∞) = h at *
  calc _ = (2 ^ a * h ^ a) * (D * h ^ (a + 2 + (s + 16))) + 1 * (A * h ^ (a + 18)) := by push_cast; ring
    _ = 1 * (D * h ^ (a + 2 + (s + 16))) + (2 ^ s * h ^ s) * (A * h ^ (a + 18)) := by rw [ua, us]
    _ = _ := by ring

theorem deep_law {T : Deeper} {a s : ℕ} (h : ShapeOk (a + 2) (s + 17) (listing T)) (h' : MassOk a s (listing T)) :
    deepLaw T (a + 2) (s + 17) = cellLaw T.cells (a + 2) := by
  obtain ⟨h1, -, -, h4, h5, -, h7, h8⟩ := h
  obtain ⟨m1, m2, m3, m4⟩ := h'
  dsimp only [listing] at h1 h4 h5 h7 h8 m1 m2 m3 m4
  have hn : 2 ^ (a + 2) - 1 + 1 = 2 ^ (a + 2) := Nat.sub_add_cancel Nat.one_le_two_pow
  generalize 2 ^ (a + 2) - 1 = n at *
  have b : T.cells.bits.val = s + 16 := by omega
  rw [← Fin.sum_univ_eq_sum_range] at m1 m2
  have r := row_mass (l := T.deep.val) (a := a + 1) (s := s) h4 (fun x hx => by rw [hn]; exact h8 x (by simp [hx])) m1
  have c := cell_mass (T := T.cells) hn h5 (by rw [b]; exact h7) (by rw [b]; exact m2)
  refine ext_mean fun g => ?_
  have e : deepLaw T (a + 2) (s + 17) = unif (Pick a 17) >>= fun ω => unif Bit >>= fun β => rowLaw T.deep.val (a + 1) s >>= fun v =>
      pure (placed T (a + 2) (.ofFn ω.1 ++ .ofFn ω.2 ++ [β]) v) := rfl
  rw [c, b, mean_law _ m2, e, r]
  simp only [mean_bind', mean_pure']
  generalize nats T.deep.val = deep at *
  have own (β : Bool) := sum_values (halfAt (nats T.own.val) (nats T.halves.val) a β) (weight 17) (m3 β) g
  let H (β : Bool) (G y : ℕ) := g (halfAt (nats T.own.val) (nats T.halves.val) a β G y)
  let D := ∑ m ∈ range (n + 1), rowMass deep (a + 1) s m * g m
  refine Eq.trans (mean_congr _ fun ω _ => ?_) ((mean_pick a 17 fun G y =>
    if G = 17 then D * 2⁻¹ ^ (a + 1 + s) else (H false G y + H true G y) * 2⁻¹).trans ((mix a s H D).trans ?_))
  · simp only [placed_ofFn]
    split
    · rw [mean_const, mean_law _ m1]
    · simp only [mean_const]
      exact mean_bit fun β => g (halfAt _ _ a β _ _)
  · rw [own, own, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine congrArg (· * _) (sum_congr rfl fun m hm => ?_)
    rw [m4 m (mem_range.1 hm), ownMass, ownMass, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_mul, mul_assoc, add_mul]

theorem deeper_laws : DeeperLaws := fun row half => by
  obtain ⟨D, e, h⟩ := spec_imp_exists (deeper_shaped row half)
  have h' := deeper_all (P := fun a x => ShapeOk (4 + a) (52 + 12 * a) x ∧ MassOk (2 + a) (35 + 12 * a) x)
    (fun l hl x hx => ⟨shapes_ok l hl x hx, masses_ok l hl x hx⟩) row half
  rw [e, spec_ok] at h' ⊢
  intro a ha T hT
  obtain ⟨h1, h2, h3, h4⟩ := h a ha T hT
  refine ⟨h1, h2, h3, h4, ?_⟩
  have := h' a T hT
  rw [show 4 + a = 2 + a + 2 by omega, show 52 + 12 * a = 35 + 12 * a + 17 by omega] at this ⊢
  exact deep_law this.1 this.2

end Refine.Frazil.Tables.Proof
