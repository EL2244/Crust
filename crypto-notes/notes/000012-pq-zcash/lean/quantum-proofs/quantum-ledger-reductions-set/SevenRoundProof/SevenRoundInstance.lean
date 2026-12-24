import SevenRoundProof.ZeroKnowledge
import FlatLedger.ParameterSet
/-! The set: all hypotheses of the seven-round theorem hold for any rows on at most 2^15 − 22 polynomials with cells; errors in numbers. -/
open Finset BigOperators Classical Polynomial
set_option exponentiation.threshold 60000
namespace FlatLedger.PaymentProof
open TapeTheorems
abbrev G32 := GaloisField 2 32
noncomputable instance : Fintype G32 := Fintype.ofFinite _
theorem cd32 : Fintype.card G32 = 2 ^ 32 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 32 (by norm_num)
noncomputable instance : Algebra GB G32 := (FiniteField.nonempty_algHom_of_finrank_dvd (F := F2) (K := GB) (L := G32) (by
  rw [rkB, GaloisField.finrank 2 (n := 32) (by norm_num)]; norm_num)).some.toRingHom.toAlgebra
theorem rk32 : Module.finrank GB G32 = 2 := by
  have := Module.card_eq_pow_finrank (K := GB) (V := G32)
  rw [cdB, cd32, ← pow_mul] at this
  have := Nat.pow_right_injective (le_refl 2) this
  omega

theorem first_num : 38 ^ 1680 * Nat.choose 63488 16671 * (2 ^ 119 * 100) ≤ 73 * ((2 ^ 32) ^ 1680 * Nat.choose 16686 14991) := by
  rw [Nat.choose_eq_descFactorial_div_factorial, ← Nat.choose_symm (by norm_num : 14991 ≤ 16686),
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num
theorem first_real {x y n a b c d : ℕ} (e : n = 1680 ∧ a = 63488 ∧ b = 16671 ∧ c = 16686 ∧ d = 14991) (hx : x = 37)
    (hy : y = 2 ^ 32) : ((x + 1 : ℝ) / y) ^ n * a.choose b / c.choose d ≤ 73 / 100 / 2 ^ 119 := by
  have h := first_num
  rw [← e.1, ← e.2.1, ← e.2.2.1, ← e.2.2.2.1, ← e.2.2.2.2, ← hy] at h
  have p : (0 : ℝ) < c.choose d := by exact_mod_cast Nat.choose_pos (by omega)
  have q : (0 : ℝ) < y := by rw [hy]; positivity
  rw [hx, show ((37 : ℕ) + 1 : ℝ) = (38 : ℕ) by norm_num, div_pow, div_mul_eq_mul_div, div_div, div_div, mul_comm (100 : ℝ),
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h
theorem Sev.ε_zero {Inst : Type} {P : Par F2 GB GK G32 Inst} (S : Sev P) : S.ε 0 = ((S.dd + 1) / Fintype.card G32) ^ (S.m + 1) *
    P.ℓ.choose (P.kk + 2 * S.m + 1) / (P.A - (S.m + 1)).choose (P.kk + S.m) := rfl
/-- A monomial of its own for each polynomial, in nw variables and of degree at most 37. -/
structure Mons (I : Type) where
  nw : ℕ
  mon : I → (Fin nw →₀ ℕ)
  inj : Function.Injective mon
  deg : ∀ i, ((mon i).sum fun _ e => e) ≤ 37
/-- Exponents at most a v in variable v serve ∏ (a v + 1) polynomials. -/
theorem Mons.box {I : Type} [Fintype I] {n : ℕ} (a : Fin n → ℕ) (d : ∑ v, a v ≤ 37) (h : Fintype.card I ≤ ∏ v, (a v + 1)) :
    ∃ e : Mons I, e.nw = n := by
  obtain ⟨e⟩ : Nonempty (I ↪ ∀ v, Fin (a v + 1)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨n, fun i => Finsupp.equivFunOnFinite.symm fun v => e i v, fun i i' h => e.injective (funext fun v =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) v)), fun i => ?_⟩, rfl⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  exact (sum_le_sum fun v _ => Nat.le_of_lt_succ (e i v).2).trans d
namespace Rows
variable {Inst : Type} (R : Rows Inst)
/-- 62 strata of 1,024 points, A = 18,366, F = GF(2^32). -/
@[reducible] noncomputable def par7 : Par F2 GB GK G32 Inst where
  I := R.Ic ⊕ Option (Fin 20)
  C := Fin 16 × Fin 8
  S := Fin 2
  Z := Fin pK.dim
  Sy := R.Sy
  Nc := R.Nc
  Eq := R.Eq
  μ := 8
  dB := _
  k0 := 1664
  A := 18366
  Δ := 94 + (#(R.D 2) - 1)
  nv := R.nv
  dl := 8
  t := 62
  n := 1024
  R := R.rd_ex.choose
  xb := R.xb
  ζ := pK.basis
  κ := Module.finBasisOfFinrankEq GB G32 rk32
  D := R.D
  D3 i := (R.card_le i).1
  Doff i := (exists_mem_notMem_of_card_lt_card (s := R.D i) (t := univ) ((R.card_le i).2.trans_lt (by
    rw [card_univ, cdK]; norm_num))).imp fun _ h => h.2
  ν := R.ν
  hν := R.hν
  o := R.o
  ho := R.ho
  rg i d := ⟨min (![0, 63, 94] i + d) 1663, by omega⟩
  sym := R.sym
  sym_deg := R.sym_deg
  c := R.c
  Γ := R.Γ
  y := R.y
  mon := R.mon
  mon_inj := R.mon_inj
  mon_ne := R.mon_ne
  mon_deg := R.mon_deg
  loc := R.loc
  x p := strata_exist.choose (⟨p / 512 % 128, by omega⟩, ⟨p % 512, by omega⟩)
  x_inj p hp p' hp' e := by
    have := strata_exist.choose_spec.1 e
    simp only [Prod.mk.injEq, Fin.mk.injEq, coe_range, Set.mem_Iio] at this hp hp'
    omega
  pt q j := 1024 * q + j
  pt_lt q j := by omega
  pt_inj z z' e := by
    have e : 1024 * (z.1 : ℕ) + z.2 = 1024 * (z'.1 : ℕ) + z'.2 := e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  t0 := by norm_num
  n0 := by norm_num
  big := by rw [rkK]; norm_num
  prim := ⟨pK.gen, pK.natDegree_minpoly.trans pK.finrank.symm⟩
  keep G := ((G.sort (· ≤ ·)).take (8 * 1664)).toFinset
  keep_spec G := by
    refine ⟨fun a h => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h)), fun h => ?_⟩
    rw [List.toFinset_card_of_nodup ((sort_nodup G _).sublist (List.take_sublist _ _)), List.length_take, length_sort]
    exact le_min le_rfl h

noncomputable def hid7 : R.par7.Hid where
  ax j := if (j : ℕ) < 63 then 0 else if (j : ℕ) < 94 then 1 else 2
  ix j := if (j : ℕ) < 63 then j else if (j : ℕ) < 94 then j - 63 else j - 94
  into i d h := by
    have := R.c0; have := R.c1; have := R.c2; have := R.c2'
    have key : ∀ j : ℕ, j = min (![0, 63, 94] i + d) 1663 → j < 94 + (#(R.D 2) - 1) ∧
        (if j < 63 then 0 else if j < 94 then 1 else 2 : Fin 3) = i ∧
        (if j < 63 then j else if j < 94 then j - 63 else j - 94) = d := by
      intro j hj
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at h hj ⊢ <;>
        refine ⟨by omega, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega
    exact key _ rfl
  onto j h := by
    have : (j : ℕ) < 1664 := j.2
    refine Fin.ext ?_
    split_ifs <;> simp only [Matrix.cons_val] <;> omega
  t' := 16
  t'_le := by norm_num
  ht' := by norm_num
  ht := by rw [rkK]; norm_num
  blind s v v' c h := by
    refine MvPolynomial.eval₂Hom_congr' rfl ?_ rfl
    rintro (j | j) hj _
    exacts [h j (not_lt.1 fun z => R.blind s j z hj), rfl]
  dq i := by
    have := R.card_le i
    have : 5 * (#(R.D i) - 1) < 2 ^ 128 := lt_of_le_of_lt (by omega : _ ≤ 8000) (by norm_num)
    rwa [cdK]
  zb := pK.basis
  hζ _ := rfl
  kb := Module.finBasisOfFinrankEq GB G32 rk32
  hκ _ := rfl
  small := by rw [rkB, rkK]; norm_num
  ph0 c := c.2 = 0
  ph0_spec := R.rd_ex.choose_spec.2.2.2.1
  wd i := i.isRight
  loc_inj := R.hid.loc_inj
  loc_cell a ic h := by
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp
  loc_wide := by
    rintro ((a | b) | e) h
    · exact absurd rfl (h a)
    · simp only [loc]
      split_ifs
      exacts [⟨_, rfl, rfl, (by decide : ¬ (7 : Fin 8) = 0)⟩, ⟨_, rfl, rfl, Fin.succ_ne_zero _⟩]
    · exact ⟨_, rfl, rfl, Fin.succ_ne_zero _⟩
  i' := .inr none
  b0 := z0
  c0 := (0, 7)
  e0 := (R.rd_ex.choose_spec.2.2.2.2 0).choose
  loc0 := by simp [loc]
  only := by
    rintro ((a | b) | e) c h <;> simp only [loc, Option.map_eq_some_iff] at h
    · obtain ⟨z, -, e⟩ := h; simp at e
    · split_ifs at h
      · simpa using h.symm
      · simp [wp] at h
    · simp [wp] at h
  ζ0 := by simp [z0]
  du0 := (R.rd_ex.choose_spec.2.2.2.2 0).choose_spec.2
  e0_ne := (R.rd_ex.choose_spec.2.2.2.2 0).choose_spec.1
  apart q q' j j' e := by
    rw [R.rd_ex.choose_spec.1, aeval_X] at e
    have := strata_exist.choose_spec.2 _ _ e
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)

/-- m = 1,679; any monomials of degree at most 37; any basis by degree over B; any J. -/
noncomputable def sev (e : Mons (Option R.par7.I)) (Xb : Polynomial.Sequence GB) (J : Finset R.par7.I) : Sev R.par7 where
  m := 1679
  nw := e.nw
  dd := 37
  mon := e.mon
  mon_inj := e.inj
  mon_deg := e.deg
  Xb j := (Xb j).map (algebraMap GB G32)
  basis := ⟨(Polynomial.Sequence.linearIndependent ⟨fun j => (Xb j).map (algebraMap GB G32), fun j => by
    rw [degree_map]; exact Xb.degree_eq j⟩).comp _ Fin.val_injective, fun j => by
    rw [degree_map, Xb.degree_eq]; exact_mod_cast j.2⟩
  wide := Or.inr (by norm_num [Par.kk])
  two := by norm_num [Par.kk]
  big := by rw [rkK]; norm_num [Par.kk]
  J := J
/-- Three variables with exponents below 16, 16, 8; four with exponents below 8, 8, 8, 16; five with exponents below 8. -/
theorem mon_exist : (Fintype.card R.Ic ≤ 2 ^ 11 - 22 → ∃ e : Mons (Option R.par7.I), e.nw = 3) ∧
    (Fintype.card R.Ic ≤ 2 ^ 13 - 22 → ∃ e : Mons (Option R.par7.I), e.nw = 4) ∧
    (Fintype.card R.Ic ≤ 2 ^ 15 - 22 → ∃ e : Mons (Option R.par7.I), e.nw = 5) := by
  have c : Fintype.card (Option R.par7.I) = Fintype.card R.Ic + 22 := by simp
  exact ⟨fun h => Mons.box ![15, 15, 7] (by decide) (by rw [c]; simp [Fin.prod_univ_succ]; omega),
    fun h => Mons.box ![7, 7, 7, 15] (by decide) (by rw [c]; simp [Fin.prod_univ_succ]; omega),
    fun h => Mons.box ![7, 7, 7, 7, 7] (by decide) (by rw [c]; simp [Fin.prod_univ_succ]; omega)⟩
theorem errors7 (e Xb J) : (R.sev e Xb J).ε 0 ≤ 73 / 100 / 2 ^ 119 ∧ (R.sev e Xb J).ε 1 = 8 / 2 ^ 128 ∧
    (R.sev e Xb J).ε 2 = 315 / (2 ^ 128 - 64) ∧ (R.sev e Xb J).ε 3 = 155 / (2 ^ 128 - 32) ∧
    ((#(R.D 2) ≤ 128 → (R.sev e Xb J).ε 4 ≤ 635 / (2 ^ 128 - 128)) ∧ (R.sev e Xb J).ε 4 ≤ 7850 / (2 ^ 128 - 1571)) ∧
    (R.sev e Xb J).ε 5 ≤ 28527 / (2 ^ 128 - 2 ^ 64) + 1 / 2 ^ 128 ∧ (R.sev e Xb J).ε 6 ≤ 52 / 100 / 2 ^ 110 := by
  refine ⟨?_, ?_, R.errors.2.1, R.errors.2.2.1, ⟨R.errors.2.2.2.1, R.error_third⟩, ?_, ?_⟩
  · exact (Sev.ε_zero _).trans_le (first_real (by norm_num [sev, Par.ℓ, Par.kk]) rfl cd32)
  · simp only [Sev.ε, cdK]; norm_num
  · simp only [Sev.ε, cdK, sev, Fintype.card_fin]
    have := card_full (k := F2) (K := GK) (g := 64) (by norm_num) fun d h n => by
      rw [rkK] at h n
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 7)).1 h
      exact pow_dvd_pow 2 (show i ≤ 6 from Nat.le_of_lt_succ (lt_of_le_of_ne hi fun e => n (by rw [e]; rfl)))
    rw [cdK, ZMod.card] at this
    have := (Nat.cast_le (α := ℝ)).2 this
    refine add_le_add (div_le_div₀ (by norm_num) (by norm_num) (by norm_num) ?_) (by norm_num)
    push_cast at this; linarith
  · show (((18366 - 1 : ℕ) : ℝ) / (62 * 1024 : ℕ)) ^ 62 ≤ _
    norm_num
end Rows
end FlatLedger.PaymentProof
