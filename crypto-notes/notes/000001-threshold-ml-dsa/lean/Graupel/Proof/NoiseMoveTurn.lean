import Graupel.Proof.NoiseLawFar
import Graupel.Proof.NoiseMoveApply
import Graupel.Proof.NoiseMovePath
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Function Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)
open Graupel.Proof.Noise.Law (cauchy cauchy_le)

abbrev x5 : Name := .dealt 5
abbrev turn : Auto := auto (5, 0, 0, 0)
abbrev P5 : ℕ := (specials 5).prod
variable {G : Ground} {h : Hidden}

def Parted (S : RingSk) (E : Fin x5.rows.length → RingSk) (ρ κ : Emb → ℝ) (N : RingSk) : Prop :=
  ∃ (D : Fin x5.rows.length → RingSk) (r : RingSk × RingSk), ∑ g, D g * E g - (r.1 + r.2 * S) = P5 * N ∧ Rounded r.1 P5 ∧
    ∀ σ : Emb, ‖σ Rows.tp‖ * ‖σ r.2‖ / P5 ≤ ρ σ ∧ ‖σ Rows.tp‖ * keyTerm x5 D σ / P5 ≤ κ σ
theorem rotates_phase {c c' : RingSk × RingSk} {ρ κ : Emb → ℝ} {E : Fin x5.rows.length → RingSk} (row : ∀ g : Fin x5.rows.length,
    ∀ p ∈ x5.rows[g].primes, (p : RingSk) ∣ h.phase x5.sub (G.key x5 g) - (x5.payload h.S * x5.rows[g].gadget p + E g))
    (a : Rotates G c c' ρ κ) : ∃ N, Parted h.S E ρ κ N ∧ Cong (primes 29 0) (h.phase false c') (turn (h.phase false c) + N) := by
  obtain ⟨D, r, cuts, r1, near, div, small⟩ := a
  have ph := gathered_rows cuts le_rfl row (x5.map c.1, 0)
  rw [show x5.sub = false from rfl, phase_left] at ph
  have nd := List.nodup_append.1 (primes_nodup (l := 29) le_rfl 5)
  have moved : x5.map c.1 + x5.map c.2 * x5.payload h.S = turn (h.phase false c) := by
    rw [phase_eq, map_add, map_mul]; rfl
  rw [moved] at ph
  obtain ⟨N, hN⟩ : ((P5 : ℕ) : RingSk) ∣ ∑ g, D g * E (g.castLE le_rfl) - h.phase false r :=
    (Rows.prod_dvd_iff _ _ nd.2.1 fun p hp => primes_prime (l := 29) (List.mem_append_right _ hp)).2 fun p hp => by
      convert dvd_sub (dvd_sub (phase_cong h false near p hp) (ph p (List.mem_append_right _ hp)))
        ((special_dvd hp).mul_right (turn (h.phase false c))) using 1
      ring
  refine ⟨N, ⟨D, r, hN, r1, small⟩, fun p hp => ?_⟩
  have low : p ∈ chainPrimes.take 29 := primes_zero 29 ▸ hp
  refine (coprime_apart (low_mem low) (fun q hq => List.mem_append_right _ hq) (nd.2.2 p low)).dvd_of_dvd_mul_left ?_
  have a := phase_cong h false div p hp
  rw [phase_nsmul, phase_sub] at a
  convert dvd_add a (ph p (low_mem low)) using 1
  linear_combination hN

theorem fixed_pow {μ : Auto} {x : RingSk} (e : μ x = x) (j : ℕ) : (μ ^ j) x = x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', RingAut.mul_apply, ih, e]
theorem turn_tp (autos : Autos) (j : ℕ) : (turn ^ j) Rows.tp = Rows.tp := fixed_pow ((autos _ (by decide)).2.2.2.2.2 (by decide)) j
theorem odd_turn (autos : Autos) (σ : Emb) (j : ℕ) : odd (after σ (turn ^ j)) = odd σ := by
  obtain ⟨-, -, a, b, c, -⟩ := autos (5, 0, 0, 0) (by decide)
  simp only [pow_zero, pow_one] at a b c
  exact Prod.ext (congrArg σ (fixed_pow a j)) (Prod.ext (congrArg σ (fixed_pow b j)) (congrArg σ (fixed_pow c j)))
theorem reversed_le {m : ℕ} (hm : m ≤ 128) (f : ℕ → ℝ) (pos : ∀ j, 0 ≤ f j) :
    ∑ k ∈ range m, f (m - 1 - k) ≤ ∑ j : Fin 128, f j := by
  rw [sum_range_reflect, Fin.sum_univ_eq_sum_range]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm) fun j _ _ => pos j
theorem energy_le (autos : Autos) (orbit : Orbit) {S : RingSk} (inside : Inside S) {m : ℕ} (hm : m ≤ 128) (σ : Emb) :
    ∑ k ∈ range m, ‖σ ((turn ^ (m - 1 - k)) S)‖ ^ 2 ≤ min (m * smax ^ 2) ex := by
  refine le_min ((sum_le_card_nsmul _ _ (smax ^ 2) fun k _ => pow_le_pow_left₀ (norm_nonneg _)
    (inside.1 (after σ (turn ^ (m - 1 - k)))) 2).trans_eq (by simp)) ?_
  refine (reversed_le hm (fun j => ‖σ ((turn ^ j) S)‖ ^ 2) fun _ => sq_nonneg _).trans (le_trans ?_ (inside.2.1 σ))
  have inj : Injective fun j : Fin 128 => after σ (turn ^ j.val) := fun j k e =>
    (orbit σ).2 (congrArg (fun τ : Emb => τ (RingSk.ofOk X)) e)
  rw [show ∑ j : Fin 128, ‖σ ((turn ^ j.val) S)‖ ^ 2 = ∑ τ ∈ univ.image fun j : Fin 128 => after σ (turn ^ j.val), ‖τ S‖ ^ 2 from
    (sum_image (f := fun τ : Emb => ‖τ S‖ ^ 2) fun _ _ _ _ e => inj e).symm]
  refine sum_le_sum_of_subset_of_nonneg (fun τ hτ => ?_) fun _ _ _ => sq_nonneg _
  obtain ⟨j, -, rfl⟩ := mem_image.1 hτ
  exact mem_filter.2 ⟨mem_univ _, odd_turn autos σ j⟩
theorem rounded_worst (spread : Spread) {x : RingSk} {q : ℕ} (r : Rounded x q) (σ : Emb) :
    ‖σ x‖ ≤ one * √61440 * (1 / 2 + 1 / 2 ^ 30) * q := by
  obtain ⟨v, rfl, b⟩ := r
  have z := size_le (by positivity) b
  have := spread.1
  calc _ ≤ one * (√61440 * ((1 / 2 + 1 / 2 ^ 30) * q)) := (spread.2 σ _).trans (mul_le_mul this z (Real.sqrt_nonneg _) (by norm_num [one]))
    _ = _ := by ring

def gathered' (N : ℕ → RingSk) (m : ℕ) : RingSk := ∑ k ∈ range m, (turn ^ (m - 1 - k)) (N k)
theorem gathered_succ (N : ℕ → RingSk) (m : ℕ) : gathered' N (m + 1) = turn (gathered' N m) + N m := by
  rw [gathered', sum_range_succ, gathered', map_sum]
  refine congrArg₂ _ (sum_congr rfl fun k hk => ?_) (by simp)
  rw [show m + 1 - 1 - k = m - 1 - k + 1 by have := mem_range.1 hk; omega, pow_succ', RingAut.mul_apply]
theorem chain_le (autos : Autos) (spread : Spread) (orbit : Orbit) {S : RingSk} (inside : Inside S)
    {E : Fin x5.rows.length → Parts} (small : ∀ g, size (E g) ≤ 42200) {ρ κ : ℕ → Emb → ℝ} {N : ℕ → RingSk} {m : ℕ} (hm : m ≤ 128)
    (parts : ∀ k < m, Parted S (fun g => RingSk.element (E g)) (ρ k) (κ k) (N k)) (σ : Emb) :
    ‖σ (Rows.tp * gathered' N m)‖ ≤ chained ρ κ m σ := by
  choose! D r eq r1 bound using parts
  have P0 : (0 : ℝ) < P5 := Nat.cast_pos.2 (specials_pos 5)
  let τ (k : ℕ) : Emb := after σ (turn ^ (m - 1 - k))
  have same (k : ℕ) : τ k Rows.tp = σ Rows.tp := congrArg σ (turn_tp autos _)
  have split : σ (Rows.tp * gathered' N m) =
      ∑ x ∈ range m ×ˢ univ, σ Rows.tp * τ x.1 (D x.1 x.2) / P5 * τ x.1 (RingSk.element (E x.2)) -
        (∑ k ∈ range m, σ Rows.tp * τ k (r k).1 / P5 + ∑ k ∈ range m, σ Rows.tp * τ k (r k).2 / P5 * τ k S) := by
    rw [gathered', map_mul, map_sum, mul_sum, sum_product, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have e := congrArg (τ k) (eq k (mem_range.1 hk))
    simp only [map_sub, map_add, map_mul, map_sum, map_natCast] at e
    have ne : ((P5 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (specials_pos 5).ne'
    have n : σ ((turn ^ (m - 1 - k)) (N k)) = (∑ g, τ k (D k g) * τ k (RingSk.element (E g)) - (τ k (r k).1 + τ k (r k).2 * τ k S)) / P5 := by
      rw [e, mul_div_cancel_left₀ _ ne]; rfl
    rw [n, show ∑ g, σ Rows.tp * τ k (D k g) / P5 * τ k (RingSk.element (E g)) = σ Rows.tp * (∑ g, τ k (D k g) * τ k (RingSk.element (E g))) / P5 by
      rw [mul_sum, sum_div]; exact sum_congr rfl fun g _ => by ring]
    ring
  have first : ‖∑ k ∈ range m, σ Rows.tp * τ k (r k).1 / P5‖ ≤ m * ‖σ Rows.tp‖ * (one * √61440 * (1 / 2 + 1 / 2 ^ 30)) := by
    refine (norm_sum_le_of_le (n := fun _ => ‖σ Rows.tp‖ * (one * √61440 * (1 / 2 + 1 / 2 ^ 30))) _ fun k hk => ?_).trans_eq
      (by rw [sum_const, card_range, nsmul_eq_mul]; ring)
    rw [norm_div, norm_mul, Complex.norm_natCast, div_le_iff₀ P0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rounded_worst spread (r1 k (mem_range.1 hk)) _) (norm_nonneg _)
  have coef (k : ℕ) (hk : k ∈ range m) : ‖σ Rows.tp * τ k (r k).2 / P5‖ ≤ ρ k (τ k) := by
    rw [norm_div, norm_mul, Complex.norm_natCast, ← same k]; exact (bound k (mem_range.1 hk) (τ k)).1
  have second : ‖∑ k ∈ range m, σ Rows.tp * τ k (r k).2 / P5 * τ k S‖ ≤
      min (smax * ∑ k ∈ range m, ρ k (τ k)) √(min (m * smax ^ 2) ex * ∑ k ∈ range m, ρ k (τ k) ^ 2) := by
    refine le_min ?_ ?_
    · rw [mul_sum]
      refine norm_sum_le_of_le _ fun k hk => ?_
      rw [norm_mul, mul_comm smax]
      exact mul_le_mul (coef k hk) (inside.1 _) (norm_nonneg _) ((norm_nonneg _).trans (coef k hk))
    · rw [mul_comm]
      exact cauchy_le _ _ _ (sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (coef k hk) 2)
        (energy_le autos orbit inside hm σ)
  have third : ‖∑ x ∈ range m ×ˢ univ, σ Rows.tp * τ x.1 (D x.1 x.2) / P5 * τ x.1 (RingSk.element (E x.2))‖ ≤
      √(∑ k ∈ range m, κ k (τ k) ^ 2) := by
    have errs : ∑ x ∈ range m ×ˢ univ, ‖τ x.1 (RingSk.element (E x.2))‖ ^ 2 ≤ (one * 42200) ^ 2 * x5.rows.length := by
      rw [sum_product_right]
      refine (sum_le_card_nsmul _ _ ((one * 42200) ^ 2) fun g _ => ?_).trans_eq (by simp [mul_comm])
      refine (reversed_le hm (fun j => ‖σ ((turn ^ j) (RingSk.element (E g)))‖ ^ 2) fun _ => sq_nonneg _).trans (((orbit σ).1 _).trans ?_)
      rw [mul_pow]
      exact mul_le_mul (by norm_num [one]) (pow_le_pow_left₀ (Real.sqrt_nonneg _) (small g) 2) (sq_nonneg _) (sq_nonneg _)
    refine (cauchy_le _ _ _ le_rfl errs).trans (Real.sqrt_le_sqrt ?_)
    rw [sum_product, sum_mul]
    refine sum_le_sum fun k hk => ?_
    have b := (bound k (mem_range.1 hk) (τ k)).2
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (div_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (err_pos x5) (Real.sqrt_nonneg _)))) P0.le) b 2)
    simp only [keyTerm, same, norm_div, norm_mul, Complex.norm_natCast, div_pow, mul_pow, ← sum_div, ← mul_sum]
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), show x5.err = 42200 from rfl]
    ring
  rw [split]
  refine (norm_sub_le ..).trans ((add_le_add third ((norm_add_le ..).trans (add_le_add first second))).trans_eq ?_)
  rw [add_comm]; rfl
theorem chain_cong (autos : Autos) {c : ℕ → RingSk × RingSk} {N : ℕ → RingSk} {v : RingSk} {m : ℕ}
    (start : Cong (primes 29 0) (Rows.tp * h.phase false (c 0)) v)
    (steps : ∀ k < m, Cong (primes 29 0) (h.phase false (c (k + 1))) (turn (h.phase false (c k)) + N k)) :
    Cong (primes 29 0) (Rows.tp * h.phase false (c m)) ((turn ^ m) v + Rows.tp * gathered' N m) := by
  induction m with
  | zero => simpa [gathered'] using start
  | succ m ih =>
    have t : turn Rows.tp = Rows.tp := by simpa using turn_tp autos 1
    have a := cong_add (cong_map turn (ih fun k hk => steps k (by omega))) (cong_refl _ (Rows.tp * N m))
    refine cong_trans (cong_left Rows.tp (steps m (by omega))) ?_
    rw [map_mul, map_add, map_mul, t] at a
    rw [gathered_succ, pow_succ', RingAut.mul_apply, mul_add, mul_add, ← add_assoc]
    exact a

theorem root_add {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    √(∑ i, ‖x i + y i‖ ^ 2) ≤ √(∑ i, ‖x i‖ ^ 2) + √(∑ i, ‖y i‖ ^ 2) := by
  simpa only [EuclideanSpace.norm_eq, PiLp.add_apply] using
    norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y)
theorem reach_add (u v : Seeds) (σ : Emb) : reach (u + v) σ ≤ reach u σ + reach v σ := by
  simp only [reach, ← Fintype.sum_prod_type', Pi.add_apply, map_add]
  exact root_add ..
theorem gen_pow (autos : Autos) (g : ℕ) : auto (449, 0, 0, 0) ^ g = turn ^ (16 * g) := by
  rw [pow_mul]
  refine congrArg (· ^ g) (RingEquiv.ext fun y => ?_)
  rw [← auto_power autos (a := (5, 0, 0, 0)) (m := 16) (by decide) (by decide) (by decide) y]
  exact congrFun (RingAut.coe_pow turn 16).symm y
theorem reach_rotated (autos : Autos) (spread : Spread) (orbit : Orbit) {w : Fin 3 → Parts} (short : ∀ b, size (w b) ≤ prf)
    (σ : Emb) : reach (rotated w) σ ≤ one * prf * √3 := by
  have p0 : 0 ≤ prf := by norm_num [prf]
  let e (p : Fin 8 × Fin 48) : Fin 3 × Fin 128 := (⟨p.2 / 16, by omega⟩, ⟨16 * p.1 + p.2 % 16, by omega⟩)
  have bij : Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨fun p q k => by
    have a := congrArg (·.1.val) k
    have b := congrArg (·.2.val) k
    simp only [e] at a b
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)), by simp⟩
  have eq : ∑ p : Fin 8 × Fin 48, ‖σ ((auto (449, 0, 0, 0) ^ p.1.val) (rotated w p.2))‖ ^ 2 =
      ∑ q : Fin 3 × Fin 128, ‖σ ((turn ^ q.2.val) (RingSk.element (w q.1)))‖ ^ 2 :=
    Fintype.sum_bijective e bij _ _ fun p => by rw [gen_pow autos, rotated, ← RingAut.mul_apply, ← pow_add]
  rw [reach, ← Fintype.sum_prod_type', eq, Fintype.sum_prod_type]
  refine (Real.sqrt_le_sqrt (sum_le_card_nsmul _ _ (30720 * prf ^ 2) fun b _ => ((orbit σ).1 (w b)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (short b) 2) (by norm_num)))).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq p0]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right spread.1 p0) (Real.sqrt_nonneg _)
theorem turned_rows (autos : Autos) (spread : Spread) (orbit : Orbit) (B : Dealt G h) (T : Turned G) : ∃ rows : Seeds,
    (∀ r, Cong (primes 29 0) (Rows.tp * h.phase false (G.turned r)) (rows r) ∧ Rows.tp ∣ rows r - rotated h.w r) ∧
      ∀ σ, reach rows σ ≤ G.far σ := by
  obtain ⟨c, ρ, κ, steps, rows, added⟩ := T
  choose E small row using B.source
  have each (b : Fin 3) (k : ℕ) (hk : k < 15) := rotates_phase row ((steps b).2 k hk)
  choose! N parts cong using each
  refine ⟨rotated h.w + fun r : Fin 48 => Rows.tp * gathered' (N ⟨r / 16, by omega⟩) (r % 16), fun r => ⟨?_, by simp⟩, fun σ => ?_⟩
  · rw [rows]
    exact chain_cong autos ((steps _).1 ▸ B.seed _) fun k hk => cong _ k (by omega)
  · refine (reach_add ..).trans (add_le_add (reach_rotated autos spread orbit B.seeds σ) (le_trans ?_ (added σ)))
    exact Real.sqrt_le_sqrt (sum_le_sum fun g _ => sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _)
      (chain_le autos spread orbit B.inside small (by omega) (fun k hk => parts _ k (by omega))
        (after σ (auto (449, 0, 0, 0) ^ g.val))) 2)
end Graupel.Proof.Noise.Moves
