import QuantumRewinding.CountedFill
import QuantumRewinding.OracleCells
/-! The main theorem with its parameters and counts, and a game that a collision wins. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical

variable {E F G H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem GRuns.more {P Str Dg : Type} {𝒲 : Gates P E} {m n : ℕ} {g : P → Game F G Str Dg} (h : GRuns 𝒲 m g) (k : m ≤ n) :
    GRuns 𝒲 n g := by
  obtain ⟨β, p, d, B, T, a, b, e, r⟩ := h
  exact ⟨β, p, d, B, T, a, b, e.trans k, r⟩
theorem Prog.pr_mono {α : Type} (p : Prog E F α) {A B : α → Prop} (h : ∀ a, A a → B a) (ψ : E) : p.pr A ψ ≤ p.pr B ψ :=
  Prog.ex_mono _ _ fun i => by
    have := h (p.out i)
    split_ifs <;> first | positivity | rfl | tauto
theorem main_core {Key : Type} [Fintype Key] (w : Key → ℝ) (w0 : ∀ κ, 0 ≤ w κ) (w1 : ∑ κ, w κ = 1)
    (A : Key → Arg E) (h : ∀ κ, (A κ).Hyp) {r t k : ℕ} {ℓ : ℕ → ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hl : ∀ i < r, 1 ≤ ℓ i)
    (same : ∀ κ, (A κ).r = r ∧ (A κ).t = t ∧ (A κ).k = k ∧ ∀ i, ((A κ).pl i).card = ℓ i)
    {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) {J : ℕ} (hJ : J = ⌈Real.logb (5 / 4) (2 * r * t / ζ)⌉₊) :
    ∃ (C : ℕ) (n : ℕ → ℕ), (∀ κ, ∀ i < (A κ).r, GPar 0 (ζ / (A κ).r) ((A κ).pl i).card
        (min (A κ).t ((A κ).pl i).card) J (n i) C) ∧
      (∀ κ (U : (A κ).Unitaries),
        PRuns U.gates ⌊1 + 320 * J ^ 2 * r * (∑ i ∈ range r, (ℓ i : ℝ)) / ζ⌋₊ (fun u => u.pre ζ J C n r) ∧
        ∀ i < r, ∀ j < J, ∀ l, GRuns U.gates ⌊420 * J ^ 2 * r * (∑ i ∈ range r, (ℓ i : ℝ)) / ζ⌋₊
          fun u => u.game ζ J C n i j l) ∧
      (∀ κ ψ, (Arg.pre (h κ) ζ J C n r).wt ψ ≤ ‖ψ‖ ^ 2) ∧
      (∀ κ, ∀ i < r, ∀ j l, Game.Valid (A κ).h (Arg.cgame (h κ) ζ J C n i j l)) ∧
      ∀ ψ, ‖ψ‖ = 1 → ∀ Clp : ℝ, 0 ≤ Clp →
        (∀ i < r, ∀ j < J, ∀ l < k, ∑ κ, w κ * Game.diff (Arg.cgame (h κ) ζ J C n i j l) ψ ≤ Clp) →
        ∀ 𝒢 : ∀ κ, (A κ).Ms → Prop,
          ∑ κ, w κ * (A κ).real (𝒢 κ) ψ - ζ - 1 / 2 * J * r * k * Clp
              - ∑ κ, w κ * (Arg.pre (h κ) ζ J C n r).pr Arg.coll ψ
            ≤ ∑ κ, w κ * (Arg.pre (h κ) ζ J C n r).pr (fun s => (Arg.iop s ∧ Arg.acc s.1 s.2.2) ∧ 𝒢 κ s.1) ψ := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C, hC⟩ := gPar_calls (ν := 0) (ζ := ζ / r) (t := t) (J := J) le_rfl (by positivity)
    ((div_le_one (by linarith)).2 (by linarith)) (by exact_mod_cast ht) (by rw [hJ]; congr 2; field_simp)
  choose! e he using fun i hi => hC (ℓ i) (min t (ℓ i))
    (le_min (by exact_mod_cast ht) (Nat.one_le_cast.2 (hl i hi))) (min_le_left _ _) (min_le_right _ _)
  have par : ∀ κ, ∀ i < (A κ).r, GPar 0 (ζ / (A κ).r) ((A κ).pl i).card (min (A κ).t ((A κ).pl i).card) J (2 ^ e i) C :=
    fun κ => by simpa only [(same κ).1, (same κ).2.1, (same κ).2.2.2] using fun i hi => (he i hi).1
  have J4 := (he 0 hr).1.four
  have C1 : (1 : ℝ) ≤ C := by
    have := (he 0 hr).1.turns
    have z := (he 0 hr).1.ζ1
    rcases C with _ | C
    · rw [pow_zero, le_div_iff₀ (by linarith)] at this; linarith
    · push_cast; linarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]
  have tot : ∀ m ≤ r, ((∑ a ∈ range m, (J * (2 * 2 ^ e a + 2 * C) + 1) : ℕ) : ℝ)
      ≤ 320 * J ^ 2 * r * (∑ i ∈ range r, (ℓ i : ℝ)) / ζ := fun m hm => by
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine (sum_le_sum_of_subset_of_nonneg (range_mono hm) fun _ _ _ => Nat.cast_nonneg _).trans
      (Finset.sum_le_sum fun i hi => ?_)
    have := (he i (mem_range.1 hi)).2
    rw [show 320 * J ^ 2 * r * (ℓ i : ℝ) / ζ = 2 * ((160 + 132 * 0) * J ^ 2 * ℓ i / (ζ / r)) by field_simp; ring]
    push_cast at this ⊢
    nlinarith [mul_le_mul J4 C1 zero_le_one (by linarith)]
  refine ⟨C, fun i => 2 ^ e i, par, fun κ U => ⟨?_, fun i hi j hj l => ?_⟩, fun κ => Arg.pre_wt (h κ) (par κ) _ (same κ).1.ge,
    fun κ i hi j l => (Arg.cgame_spec (h κ) (par κ) (hi.trans_eq (same κ).1.symm) j l).1, fun ψ n Clp c0 c 𝒢 => ?_⟩
  · exact (Arg.pre_runs (h κ) U (par κ) r (same κ).1.ge).more (Nat.le_floor (by
      rw [Nat.cast_add, Nat.cast_one]; linarith [tot r le_rfl]))
  · refine (Arg.game_runs' (h κ) U (par κ) (hi.trans_eq (same κ).1.symm) hj l).more (Nat.le_floor ?_)
    have l1 : (1 : ℝ) ≤ ℓ i := Nat.one_le_cast.2 (hl i hi)
    have a := game_runs J4 r1 ζ0 ζ1 l1
      (Finset.single_le_sum (f := fun i => (ℓ i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_range.2 hi))
    have b := (tpar_calls (τ := (ζ / r / (3 * J * ℓ i) / 7 / (0 + 3 / 2)) ^ 2) (by positivity)).trans_eq
      (show _ = 1 + 63 * (3 / 2) * J * ℓ i / (ζ / r) by rw [Real.sqrt_sq (by positivity)]; field_simp; ring)
    rw [(same κ).1, (same κ).2.2.2, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    have p : (0 : ℝ) ≤ 63 * (3 / 2) * J * ℓ i / (ζ / r) := by positivity
    generalize (tpar _).2 = N at b
    have : ((N - 1 : ℕ) : ℝ) ≤ 1 + 63 * (3 / 2) * J * ℓ i / (ζ / r) := by
      rcases N with _ | N
      · simpa using by linarith
      · simpa using b
    have := tot (i + 1) hi
    push_cast at *
    linarith
  · have a := Finset.sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left
      (Arg.main_signed_bound (h κ) (par κ) (hr.trans_eq (same κ).1.symm) (𝒢 κ) n) (w0 κ)
    have b := signed_sum c0 _ fun i hi j hj l hl => le_of_eq_of_le (sum_congr rfl fun κ _ => by
      rw [(Arg.cgame_spec (h κ) (par κ) (hi.trans_eq (same κ).1.symm) j l).2]) (c i hi j hj l hl)
    have e1 : ∀ κ, Arg.pre (h κ) ζ J C (fun i => 2 ^ e i) (A κ).r = Arg.pre (h κ) ζ J C (fun i => 2 ^ e i) r :=
      fun κ => congrArg _ (same κ).1
    have e2 : ∀ κ, range (A κ).r = range r := fun κ => congrArg _ (same κ).1
    simp only [e1, e2, fun κ => (same κ).2.2.1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w1,
      mul_left_comm (w _), ← Finset.mul_sum] at a
    simp only [Finset.sum_comm (t := (univ : Finset Key)), ← Finset.mul_sum] at b
    linarith

/-- Prepare (|a⟩ + |b⟩)/√2, and test for it. -/
def pairGame {Str Dg : Type} [Fintype Str] (d : Dg) (a b : Str) : Game ℂ (Reg Str ℂ) Str Dg :=
  Prog.one ⟨d, fun m => pj (· = m), (1 / 2 : ℂ) • (Arg.ket a + Arg.ket b) ∘ₗ (Arg.ket a + Arg.ket b)†⟩
    ((((√2)⁻¹ : ℝ) : ℂ) • (Arg.ket a + Arg.ket b))
theorem pairGame_wins {Str Dg : Type} [Fintype Str] {h : Str → Dg} {a b : Str} (ne : a ≠ b) (e : h a = h b) :
    Game.Valid h (pairGame (h a) a b) ∧ Game.diff (pairGame (h a) a b) 1 = 1 / 2 := by
  set K : ℂ →ₗ[ℂ] Reg Str ℂ := Arg.ket a + Arg.ket b with hK
  have s : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
  have ap : ∀ x m, K x m = if m = a ∨ m = b then x else 0 := fun x m => by
    by_cases p : m = a <;> by_cases q : m = b <;> simp_all [Arg.ket]
  have ad : ∀ y, K† y = y a + y b := fun y => by
    simp [hK, Arg.ket, adj_col, row_ap, apply_ite, adj_one, ite_apply]
  have T : ∀ y, ev ((1 / 2 : ℂ) • K ∘ₗ K†) y = 1 / 2 * ‖y a + y b‖ ^ 2 := fun y => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ev_smul, ev_gram, ad]
  have two : ∀ f : Str → ℝ, (∀ m, m ≠ a → m ≠ b → f m = 0) → ∑ m, f m = f a + f b := fun f z => by
    rw [← sum_pair ne]; exact (sum_subset (subset_univ _) fun m _ k => z m (fun e => k (by simp [e])) fun e => k (by simp [e])).symm
  refine ⟨⟨fun ψ => ?_, fun _ ψ => ⟨pj_orth fun _ _ _ x y => x.symm.trans y, ?_, ?_, fun y => ?_⟩⟩, ?_⟩
  · rw [Prog.wt, pairGame, Prog.ex_one, ← hK, LinearMap.smul_apply, nsmul, s, reg_norm, two _ fun m p q => by simp [ap, p, q]]
    simp [ap]; linarith
  · show ∑ m ∈ univ.filter fun m => h m = h a, pj (· = m) ((((√2)⁻¹ : ℝ) : ℂ) • K ψ) = (((√2)⁻¹ : ℝ) : ℂ) • K ψ
    ext m
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [pj_ap, sum_ite_eq, mem_filter, mem_univ, true_and, PiLp.smul_apply, ap]
    split_ifs with p q
    · rfl
    · rfl
    · rcases ‹m = a ∨ m = b› with rfl | rfl <;> simp_all
    · simp
  · show Pos ((1 / 2 : ℂ) • K ∘ₗ K†)
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]; exact (Pos.gram K).smul (by norm_num)
  · show ev ((1 / 2 : ℂ) • K ∘ₗ K†) y ≤ _
    rw [T, ev_one, reg_norm y, nadd]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {a, b}) fun _ _ _ => sq_nonneg _)
    rw [sum_pair ne]; linarith [two_re (y a) (y b) one_pos]
  · simp only [Game.diff, pairGame, Prog.ex_one, ← hK, LinearMap.smul_apply, map_smul, ev_vsmul, s]
    simp only [T, pj_ap, ap]
    rw [two _ fun m p q => by simp [Ne.symm p, Ne.symm q]]
    simp [ne, ne.symm]; norm_num

end QuantumRewinding
