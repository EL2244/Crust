import SevenRoundProof.SevenRoundProof
/-! Column knowledge of the proof with seven rounds. -/
open Finset BigOperators Classical Polynomial
namespace FlatLedger.PaymentProof
open TapeTheorems
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] [Fintype B] {P : Par k B K F Inst}

theorem div_congr {a a' b b' : k[X]} (h : b ≠ 0) (h' : b' ≠ 0) (e : b' * a = b * a') : a / b = a' / b' := by
  rw [← sub_eq_zero]
  by_contra n
  have q : b * b' * (a / b - a' / b') = b * (a' % b') - b' * (a % b) := by
    rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div]; linear_combination e
  refine absurd (degree_le_mul_left (b * b') n) (not_le.2 (q ▸ (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)))
  · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_left (degree_ne_bot.2 h) (degree_mod_lt _ h')
  · rw [degree_mul, degree_mul, add_comm b.degree]; exact WithBot.add_lt_add_left (degree_ne_bot.2 h') (degree_mod_lt _ h)
namespace Sev
variable {S : Sev P} {u : ℕ → Option P.I → B} {T : Finset ℕ} {s s' : Sol P}
theorem sol_rep (h : ∃ s, S.Rep u T s) : S.Rep u T (S.sol u T) := by rw [sol, dif_pos h]; exact h.choose_spec
theorem Rep.mono (h : S.Rep u T s) {u' T'} (a : T' ⊆ T) (e : ∀ p ∈ T', u' p = u p) : S.Rep u' T' s :=
  { h with fit := fun i p hp => e p hp ▸ h.fit i p (a hp) }
theorem Rep.same (h : S.Rep u T s) (h' : S.Rep u T s') (a : T ⊆ range P.ℓ) (c : P.A ≤ #T) :
    (∀ i, s'.D * s.N i = s.D * s'.N i) ∧ s.tab = s'.tab := by
  have e : ∀ i, s'.D * s.N i = s.D * s'.N i := fun i => poly_eq P.x_inj a (S.two.trans c)
    (PolyMultLevels.deg_mul_lt h'.dD (h.dN i) (by omega)) (PolyMultLevels.deg_mul_lt h.dD (h'.dN i) (by omega)) fun p hp => by
      rw [eval_mul, eval_mul, ← h.fit i p hp, ← h'.fit i p hp]; ring
  refine ⟨e, funext fun row => congrArg P.co (div_congr (a := s.row row) (a' := s'.row row) h.χ0 h'.χ0 ?_)⟩
  unfold Sol.row
  rcases P.loc row with _ | ic
  · simp
  · simp only [Option.elim, ← Par.comp_io]
    refine congrArg _ (mul_left_cancel₀ (mul_ne_zero h.D0 h'.D0) ?_)
    linear_combination (s'.D * P.R.io s'.χ) * h.eq (some ic.1) - (s.D * P.R.io s.χ) * h'.eq (some ic.1)
      + P.R.io s.χ * P.R.io s'.χ * e (some ic.1)
theorem Rep.dψ (h : S.Rep u T s) (i) : (s.ψ i).degree < (P.μ * (P.k0 + P.dB * S.m) : ℕ) := by
  refine (PolyMultLevels.deg_lt_iff _ _).2 ((eq_or_ne _ 0).imp_right fun n => ?_)
  have n' : s.N i ≠ 0 := fun z => mul_ne_zero h.D0 n (by rw [h.eq, z, mul_zero])
  have e := congrArg natDegree (h.eq i)
  rw [natDegree_mul h.D0 n, natDegree_mul (P.R.io_ne _ h.χ0) n', P.R.io_deg] at e
  have a := ((PolyMultLevels.deg_lt_iff _ _).1 (h.dN i)).resolve_left n'
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.dD
  have b := Nat.mul_le_mul_left P.μ h.dχ
  have c : d ≤ P.μ * (P.dB * d) := (Nat.le_mul_of_pos_left _ P.R.dpos).trans (Nat.le_mul_of_pos_left _ P.R.pos)
  rw [hd] at a ⊢
  simp only [mul_add, Par.kk] at a ⊢
  omega
theorem Rep.derr (h : S.Rep u T s) (v cf) : (s.err v cf).natDegree ≤ P.k0 + P.dB * S.m - 1 := by
  have k0 := (P.rg 0 0).pos
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_sum_le_of_forall_le _ _ fun row _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)))
  · refine (add_le_add (natDegree_map_le.trans (h.dχ.trans (Nat.mul_le_mul_left _ h.dD))) (natDegree_sum_le_of_forall_le _ _
      (n := P.k0 - 1) fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (by
        rw [P.xb.natDegree_eq]; have := j.2; omega)))).trans (by omega)
  · unfold Sol.row
    rcases P.loc row with _ | ic
    · simp
    · rcases (PolyMultLevels.deg_lt_iff _ _).1 (P.R.comp_deg ic.2 _ _ (h.dψ (some ic.1))) with z | z
      · simp [z]
      · exact Nat.le_sub_one_of_lt z
/-- pp fixes v. -/
theorem Sol.pp (χ0 : s.χ ≠ 0) {v cf} (e : s.err v cf = 0) (j) : v j = ∑ row, cf row * algebraMap k K (s.tab row j) := by
  have q : ∑ j, C (v j) * (P.xb j).map (algebraMap k K) = ∑ row, C (cf row) * (s.row row / s.χ).map (algebraMap k K) := by
    rw [← sub_eq_zero]
    by_contra n
    have a : s.χ.map (algebraMap k K) * (∑ j, C (v j) * (P.xb j).map (algebraMap k K) - ∑ row, C (cf row) *
        (s.row row / s.χ).map (algebraMap k K)) = ∑ row, C (cf row) * (s.row row % s.χ).map (algebraMap k K) := by
      rw [mul_sub, sub_eq_zero.1 e, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun row _ => by
        rw [EuclideanDomain.mod_eq_sub_mul_div, Polynomial.map_sub, Polynomial.map_mul]; ring
    have b := PolyMultLevels.deg_sum_lt (n := s.χ.natDegree) univ (P := fun row => C (cf row) * (s.row row % s.χ).map (algebraMap k K))
      fun row _ => PolyMultLevels.deg_mul_lt (d := 0) (n := s.χ.natDegree) (by simp) (by
        rw [degree_map, ← degree_eq_natDegree χ0]; exact degree_mod_lt _ χ0) le_rfl
    rw [← a, ← degree_eq_natDegree χ0, ← degree_map s.χ (algebraMap k K)] at b
    exact absurd b (not_lt.2 (degree_le_mul_left _ n))
  let Q : Polynomial.Sequence K := ⟨fun j => (P.xb j).map (algebraMap k K), fun j => by rw [degree_map]; exact P.xb.degree_eq j⟩
  have hc : ∀ i, IsUnit (P.xb i).leadingCoeff := fun i => (leadingCoeff_ne_zero.2 (P.xb.ne_zero i)).isUnit
  have hq : ∀ i, IsUnit (Q i).leadingCoeff := fun i => (leadingCoeff_ne_zero.2 (Q.ne_zero i)).isUnit
  have r : ∀ i, (Q.basis hq).repr ((P.xb i).map (algebraMap k K)) = Finsupp.single i 1 := fun i =>
    (congrArg _ (Q.basis_eq_self hq i).symm).trans (Module.Basis.repr_self _ _)
  have c : ∀ p : k[X], (Q.basis hq).repr (p.map (algebraMap k K)) j = algebraMap k K (P.co p j) := LinearMap.congr_fun
    ((P.xb.basis hc).ext (f₁ := ((Q.basis hq).coord j).restrictScalars k ∘ₗ (mapAlgHom (Algebra.ofId k K)).toLinearMap)
      (f₂ := Algebra.linearMap k K ∘ₗ (P.xb.basis hc).coord j) fun i => by
        show (Q.basis hq).repr ((P.xb.basis hc i).map (algebraMap k K)) j = algebraMap k K ((P.xb.basis hc).repr (P.xb.basis hc i) j)
        rw [Module.Basis.repr_self, P.xb.basis_eq_self, r]; simp [Finsupp.single_apply])
  have := congrArg (fun p => (Q.basis hq).repr p j) q
  simp only [← smul_eq_C_mul, map_sum, map_smul, r, Finsupp.finset_sum_apply, Finsupp.smul_apply, c, smul_eq_mul] at this
  simpa [Finsupp.single_apply, Fin.val_inj, Sol.tab] using this
theorem coef_lin (r : Pt K) (ξ : K) (row) : P.coef r ξ row = P.coef r 0 row + ξ * (P.coef r 1 - P.coef r 0) row := by
  rcases row with (a | b) | ⟨_ | e, b⟩ <;> simp [Par.coef]
section star
variable {θ : K} (hθ : (minpoly k θ).natDegree = Module.finrank k K) (r : Pt K) (ξ : K) (a : P.I → B) {z : B[X]}
include hθ
/-- D z is the formula at the numerators. -/
theorem Rep.star (h : S.Rep u T s) (t : T ⊆ range P.ℓ) (c : P.A ≤ #T) (d : z.degree < (P.kk + Module.finrank k K * P.μ : ℕ))
    (e : ∀ p ∈ T, z.eval (P.x p) = ∑ i, (S.mult r θ ξ a i).eval (P.x p) * u p i) : s.D * z = ∑ i, S.mult r θ ξ a i * s.N i :=
  poly_eq P.x_inj t (S.big.trans c) (PolyMultLevels.deg_mul_lt h.dD d le_rfl) (PolyMultLevels.deg_sum_lt _ fun i _ => PolyMultLevels.deg_mul_lt
    ((natDegree_add_le _ _).trans (max_le (P.mult_deg hθ r ξ i) ((natDegree_mul_C_le _ _).trans (P.mult_deg hθ r ξ none))))
    (h.dN i) (by omega)) fun p hp => by
      rw [eval_mul, e p hp, eval_finset_sum, mul_sum]
      exact sum_congr rfl fun i _ => by rw [eval_mul, ← h.fit i p hp]; ring
theorem Rep.read (h : S.Rep u T s) (e : s.D * z = ∑ i, S.mult r θ ξ a i * s.N i) {v v0 : Fin P.k0 → K}
    (c4 : aeval θ (P.R.rd z) = P.valAt θ fun j => v j + ξ * v0 j) :
    (s.err v (P.coef r 0)).eval θ + ξ * (s.err v0 (P.coef r 1 - P.coef r 0)).eval θ = 0 := by
  have e1 : P.R.io s.χ * z = ∑ i, S.mult r θ ξ a i * s.ψ i := mul_left_cancel₀ h.D0 (by
    rw [mul_left_comm, e, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_left_comm s.D, h.eq]; ring)
  have e2 := congrArg (fun p => aeval θ (P.R.rd p)) e1
  have e3 : ∀ i c, aeval θ (P.R.rd (P.R.du c * P.R.io (br k θ (P.γ r ξ (i, c))) * s.ψ (some i))) =
      P.γ r ξ (i, c) * aeval θ (P.R.comp c (s.ψ (some i))) := fun i c => by
    rw [mul_comm (P.R.du c), mul_assoc, P.R.rd_io, P.R.rd_du, map_mul, (br_spec hθ _).2]
  simp only [mult, Fintype.sum_option, Par.mult, add_mul, map_add, mul_assoc (P.R.io (minpoly k θ)), P.R.rd_io, map_mul,
    minpoly.aeval, zero_mul, zero_add, add_zero, sum_mul, map_sum, e3, c4] at e2
  have e4 : ∑ i, ∑ c, P.γ r ξ (i, c) * aeval θ (P.R.comp c (s.ψ (some i))) = ∑ row, P.coef r ξ row * aeval θ (s.row row) := by
    rw [← Fintype.sum_prod_type']
    simp only [Par.γ, sum_filter, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun row _ => ?_
    unfold Sol.row
    cases P.loc row with
    | none => simp
    | some ic => simp [ite_mul]
  rw [e4, sum_congr rfl fun row _ => by rw [coef_lin]] at e2
  simp only [Sol.err, eval_sub, eval_mul, eval_finset_sum, eval_C, eval_map_algebraMap]
  simp only [Par.valAt, add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at e2
  linear_combination e2
end star
variable (S)
theorem prob_snd_snd (E : P.Chal → Prop) : (Law.uniform S.Chal).P (fun ρ => E ρ.2.2) = (Law.uniform _).P E :=
  (P_snd fun z : _ × _ => E z.2).trans (P_snd E)
theorem ε0 (i) : 0 ≤ S.ε i := by unfold ε; split <;> first | positivity | exact P.ε0 _
theorem val_le {v : K[X]} (h : v ≠ 0) {n : ℕ} (d : v.natDegree ≤ n) :
    (Law.uniform P.Th).P (fun θ => v.eval (θ : K) = 0) ≤ n / Fintype.card P.Th := P_le_card _ (by
  convert (roots_sub _ h).trans d)
theorem theta_le {v v0 : K[X]} {n : ℕ} (d : v.natDegree ≤ n) (d0 : v0.natDegree ≤ n) (h : ¬ (v = 0 ∧ v0 = 0)) :
    (Law.uniform (P.Th × K)).P (fun z => v.eval (z.1 : K) + z.2 * v0.eval (z.1 : K) = 0) ≤ n / Fintype.card P.Th + 1 / Fintype.card K := by
  have q0 : (0 : ℝ) ≤ 1 / Fintype.card K := by positivity
  by_cases h0 : v0 = 0
  · subst h0
    simp only [eval_zero, mul_zero, add_zero]
    exact ((P_fst fun θ : P.Th => v.eval (θ : K) = 0).trans_le (val_le (fun z => h ⟨z, rfl⟩) d)).trans (le_add_of_nonneg_right q0)
  · refine le_trans ?_ (add_le_add (val_le h0 d0) le_rfl)
    rw [Law.P, E_uprod, Law.P, ← Law.E_const (Law.uniform P.Th) (1 / _), ← Law.E_add]
    refine Law.E_mono _ fun θ => ?_
    by_cases z : v0.eval (θ : K) = 0
    · rw [ind_pos z]; exact (Law.P_le_one _ _).trans (le_add_of_nonneg_right q0)
    · rw [ind_neg z, zero_add, ← Law.P_uniform_eq (-v.eval (θ : K) / v0.eval (θ : K))]
      exact Law.P_mono _ fun ξ e => by rw [eq_div_iff z]; linear_combination e

theorem mon_le (a : Option P.I → F) (h : ¬ ∀ i, a i = 0) :
    PolyMultLevels.Pr (fun w : Fin S.nw → F => ∑ i, a i * (S.mon i).prod (fun v e => w v ^ e) = 0) ≤ S.dd / Fintype.card F := by
  obtain ⟨ι, hι⟩ := not_forall.1 h
  let p : MvPolynomial (Fin S.nw) F := ∑ ι, MvPolynomial.monomial (S.mon ι) (a ι)
  have ne : p ≠ 0 := fun z => hι (by
    have := congrArg (fun q : MvPolynomial (Fin S.nw) F => q.coeff (S.mon ι)) z
    simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, S.mon_inj.eq_iff, sum_ite_eq', mem_univ, if_true] at this
    exact this)
  have dg : p.totalDegree ≤ S.dd :=
    MvPolynomial.totalDegree_finsetSum_le fun ι _ => (MvPolynomial.totalDegree_monomial_le _ _).trans (S.mon_deg ι)
  have sz := (NNRat.cast_le (K := ℝ)).2 (MvPolynomial.schwartz_zippel_totalDegree ne univ)
  push_cast at sz
  refine le_trans (le_of_eq ?_) (sz.trans (div_le_div_of_nonneg_right (by exact_mod_cast dg) (Nat.cast_nonneg _)))
  simp [PolyMultLevels.Pr, p, MvPolynomial.eval_monomial]
/-- The first bad set has chance at most S.ε 0. -/
theorem first_bad_bound (X f) : (Law.uniform S.Chal).P (S.Bset X f []) ≤ S.ε 0 := by
  have ex : ∀ d : (range P.ℓ).image P.x, ∃ p ∈ range P.ℓ, P.x p = d := fun d => mem_image.1 d.2
  choose ix i1 i2 using ex
  have xi : Set.InjOn P.x (range P.ℓ) := P.x_inj
  have a := PolyMultLevels.direct_gen (AlgebraicClosure F) (fun (w : Fin S.nw → F) i => (S.mon i).prod fun v e => w v ^ e) (by positivity)
    S.mon_le S.basis S.two (fun d => ∑ s, P.κ s * algebraMap B F ((f (ix d)).2 s)) fun i d => (f (ix d)).1 i
  rw [card_image_of_injOn xi, card_range, ← add_div, add_comm (1 : ℝ), PolyMultLevels.Pr, ← P_uniform, ← P_fst (β := (P.I → B) × P.Chal)] at a
  refine le_trans (Law.P_mono _ ?_) a
  rintro ρ ⟨g, dg, T, t, c, e, n⟩ b
  have j : ∀ p (h : p ∈ T), ix ⟨P.x p, mem_image_of_mem _ (t h)⟩ = p := fun p h => xi (i1 _) (t h) (i2 _)
  obtain ⟨D, N, fr, -⟩ := (b g dg {d | ix d ∈ T} (c.trans (card_le_card_of_surjOn ix fun p h =>
    ⟨_, mem_coe.2 (mem_filter.2 ⟨mem_univ _, (j p h).symm ▸ h⟩), j p h⟩)) fun d hd => by
      have := e _ (mem_filter.1 hd).2
      rwa [FitG, i2] at this).2 S.wide
  obtain ⟨χ, χ0, dχ, q, hq⟩ := P.R.norm D fr.ne
  refine n ⟨⟨D, N, χ, fun i => q * N i⟩, fr.ne, fr.degD, fr.degP, fun i p h => ?_, χ0, dχ, fun i => by rw [hq, mul_assoc]⟩
  have := fr.eq i ⟨P.x p, mem_image_of_mem _ (t h)⟩ (mem_filter.2 ⟨mem_univ _, (j p h).symm ▸ h⟩)
  rwa [j p h] at this
theorem B_small (X f c) (h : List.length c < 6) : (Law.uniform S.Chal).P (S.Bset X f c) ≤ S.ε c.length := by
  rcases c with _ | ⟨e, _ | ⟨e', _ | ⟨e'', _ | ⟨e3, _ | ⟨e4, _ | _⟩⟩⟩⟩⟩
  · exact S.first_bad_bound X f
  · by_cases ex : ∃ ι, P.lhs X (S.φ f e).wit ι - P.y X ι ≠ 0
    · refine le_trans (Law.P_mono _ fun ρ ⟨_, h⟩ => ?_) (((S.prob_snd_snd _).trans (P.Pu _)).trans_le (P.batch_le _ ex (P.pad (S.φ f e).tab)))
      rw [P.total] at h
      simp only [mul_sub, sum_sub_distrib]
      exact (by linear_combination h : ∑ ι, P.lam ρ.2.2.u ι * P.lhs X (fun a => (S.φ f e).tab (.inl (.inl a))) ι -
        ∑ ι, P.lam ρ.2.2.u ι * P.y X ι + P.pad (S.φ f e).tab = 0)
    · push Not at ex
      exact (Law.P_mono _ fun ρ b => b.1.2 ⟨fun a ha => by simp [Sol.wit, Sol.tab, Sol.row, ha, Par.co_zero],
        fun ι => sub_eq_zero.1 (ex ι)⟩).trans ((Law.P_false _).trans_le (S.ε0 1))
  · exact (Law.P_mono _ fun ρ b => b.2).trans (((S.prob_snd_snd _).trans (P.Pr0 (Par.Hit _ _ _))).trans_le (P.hit_le 0 _ (P.T0_pd _ _ _)))
  · exact (Law.P_mono _ fun ρ b => b.2).trans (((S.prob_snd_snd _).trans (P.Pr1 (Par.Hit _ _ _))).trans_le (P.hit_le 1 _ (P.T1_pd _ _ _ _)))
  · exact (Law.P_mono _ fun ρ b => b.2).trans (((S.prob_snd_snd _).trans (P.Pr2 (Par.Hit _ _ _))).trans_le
      (P.hit_le 2 _ (P.T2_pd _ _ _ _ _)))
  · by_cases h : ∃ ρ, S.Bset X f [e, e', e'', e3, e4] ρ
    · obtain ⟨_, l, n, -⟩ := h
      exact (Law.P_mono _ fun ρ b => b.2.2).trans (((S.prob_snd_snd _).trans (P.Pθ fun θ ξ => eval θ _ + ξ * eval θ _ = 0)).trans_le
        (theta_le (l.1.derr _ _) (l.1.derr _ _) n))
    · exact (Law.P_mono _ fun ρ b => h ⟨ρ, b⟩).trans ((Law.P_false _).trans_le (S.ε0 5))
  · simp at h; omega
/-- On a good transcript: a witness, and the numerator formula of Rep.star at the fractions fixed by columns, alpha and g. -/
theorem good (X f e1 e2 e3 e4 e5 e6) (hg : Good (S.Bset X f) [e6, e5, e4, e3, e2, e1]) (G0 : Finset ℕ) (hA : G0 ⊆ range P.ℓ)
    (h : P.ε 5 < (Law.uniform S.Chal).P fun ρ => P.pos ρ.2.2 ⊆ G0 ∧ S.V X [e6, e5, e4, e3, e2, e1] ρ f) :
    P.Rel X (S.φ f e1).wit ∧ S.Dec [e6, e5, e4, e3, e2, e1] (fun p => if p ∈ G0 then some (f p) else none) = (S.φ f e1).wit ∧
      S.Rep (fun p => (f p).1) (S.all f e1) (S.φ f e1) ∧ (S.φ f e1).D * e6.2.z
        = ∑ i, S.mult (rr e3 e4 e5) e6.1.2.2.θ e6.1.2.2.ξ e6.1.2.1 i * (S.φ f e1).N i := by
  obtain ⟨n6, n5, n4, n3, n2, n1, -⟩ := hg
  obtain ⟨ρ, -, ⟨dg, ck⟩, -⟩ : ∃ ρ : S.Chal, P.pos ρ.2.2 ⊆ G0 ∧ S.V X [e6, e5, e4, e3, e2, e1] ρ f := by
    by_contra hn
    exact absurd ((Law.P_mono _ fun ρ h => hn ⟨ρ, h⟩).trans ((Law.P_false _).trans_le (P.ε0 5))) (not_le.mpr h)
  simp only [Dec]
  generalize hG : S.known e1 e3 e4 e5 e6 (fun p => if p ∈ G0 then some (f p) else none) = G
  have mem : ∀ p, p ∈ G ↔ p ∈ G0 ∧ S.Fit e1 e3 e4 e5 e6 p (f p) := fun p => by
    rw [← hG, known, mem_filter]
    by_cases hp : p ∈ G0
    · simp [hp, mem_range.mp (hA hp)]
    · simp [hp]
  have sub : G ⊆ range P.ℓ := fun p hp => hA ((mem p).mp hp).1
  have big : P.A ≤ #G := by
    by_contra hs
    refine absurd ((Law.P_mono _ ?_).trans (((S.prob_snd_snd _).trans ((P_snd _).trans ((P_snd _).trans (P_snd _)))).trans_le
      (P.cov_le (not_le.mp hs)))) (not_le.mpr h)
    exact fun ρ v q => have hp := mem_image_of_mem _ (mem_univ q); (mem _).mpr ⟨v.1 hp, v.2.2 _ hp⟩
  have ag : G ⊆ S.all f e1 := fun p hp => mem_filter.2 ⟨sub hp, ((mem p).mp hp).2.1⟩
  have rp : S.Rep (fun p => (f p).1) (S.all f e1) (S.φ f e1) := sol_rep (by_contra fun n =>
    n1 ⟨_, dg, _, filter_subset _ _, big.trans (card_le_card ag), fun p hp => (mem_filter.1 hp).2, n⟩)
  have hθ : (minpoly k e6.1.2.2.θ).natDegree = Module.finrank k K := e6.1.2.2.2.2.1.1.2
  have st := (rp.mono ag fun _ _ => rfl).star hθ _ _ _ sub big ck.dz fun p hp => ((mem p).mp hp).2.2
  have rp' := rp.mono (u' := fun p => (if p ∈ G0 then some (f p) else none).elim 0 (·.1)) ag fun p hp => by
    simp [((mem p).mp hp).1]
  refine ⟨by_contra fun hn => ?_, (if_pos big).trans (funext fun a => congrFun ((sol_rep ⟨_, rp'⟩).same rp' sub big).2 _), rp, st⟩
  have lie : S.Lie X f e1 := ⟨rp, hn⟩
  obtain ⟨a, b⟩ := not_not.1 fun n => n6 ⟨lie, n, rp.read hθ _ _ _ st ck.c4⟩
  have v : e5.2.v = P.w (S.φ f e1).tab (rr e3 e4 e5) := funext fun j => by rw [Sol.pp rp.χ0 a, P.coef_sum]; ring
  have v0 : e5.2.v0 = P.w0 (S.φ f e1).tab (rr e3 e4 e5) := funext fun j => by
    simp only [Sol.pp rp.χ0 b, Pi.sub_apply, sub_mul, sum_sub_distrib, P.coef_sum]; ring
  have t2 := Par.not_hit (fun b => n5 ⟨lie, b⟩) (ck.dp 2) (ck.c3.trans (by rw [v, v0]; rfl))
  have t1 := Par.not_hit (fun b => n4 ⟨lie, b⟩) (ck.dp 1) (ck.c2'.symm.trans (sum_congr rfl fun a _ => t2 a))
  have t0 := Par.not_hit (fun b => n3 ⟨lie, b⟩) (ck.dp 0) (ck.c2.symm.trans (sum_congr rfl fun a _ => t1 a))
  exact n2 ⟨lie, (sum_congr rfl fun a _ => (t0 a).symm).trans ck.c1⟩
/-- An IOP with column knowledge, seven rounds, errors S.ε. -/
noncomputable def iop : IOP Inst P.Msg P.Col S.Chal P.Wit where
  last := 6
  ℓ := P.ℓ
  law _ := Law.uniform S.Chal
  pos ρ := P.pos ρ.2.2
  pos_ne _ := univ_nonempty.image _
  pos_sub ρ p hp := by obtain ⟨q, -, rfl⟩ := mem_image.1 hp; exact mem_range.2 (P.pt_lt _ _)
  V := S.V
  V_local X c ρ f f' h := by
    rcases c with _ | ⟨e6, _ | ⟨e5, _ | ⟨e4, _ | ⟨e3, _ | ⟨e2, _ | ⟨e1, _ | _⟩⟩⟩⟩⟩⟩
    any_goals exact id
    exact fun v => ⟨v.1, fun p hp => h p hp ▸ v.2 p hp⟩
  R := P.Rel
  ε := S.ε
  ε0 := S.ε0
  B := S.Bset
  B_small := S.B_small
  Dec _ := S.Dec
  CK X f c hl hg G hG h := by
    rcases c with _ | ⟨e6, _ | ⟨e5, _ | ⟨e4, _ | ⟨e3, _ | ⟨e2, _ | ⟨e1, _ | _⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil] at hl
    any_goals omega
    obtain ⟨a, b, -⟩ := S.good X f _ _ _ _ _ _ hg G hG h
    exact b ▸ a
end Sev
end FlatLedger.PaymentProof
