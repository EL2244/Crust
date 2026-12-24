import EscrowLeaves.MaskedHonestView
open Polynomial Finset Classical
set_option linter.unusedSectionVars false
namespace BinaryTwoChallenge
variable {B K F E σ α Λ δ : Type} [Field B] [Field K] [Field F] [Field E] [Algebra B K]
  [Algebra B F] [Algebra K F] [IsScalarTower B K F] [Algebra K E]
  [Fintype σ] [Fintype Λ] [Fintype δ]

/-- rows: lanes, mask rows (i,u), quotient rows, disclosed rows -/
abbrev Row (Λ σ δ : Type) (c nQ : ℕ) := Λ ⊕ (Fin c × σ) ⊕ Fin nQ ⊕ δ

/-- the concrete IOP -/
noncomputable def inst (β : Module.Basis σ B K) (ε : Module.Basis α B F) (c nQ k0 k P Ng : ℕ)
    (h : Λ → K) (Φ : Fin k0 → MvPolynomial ((Fin k0 × σ) ⊕ ℕ) K) (Gm : ℕ → Row Λ σ δ c nQ → ℕ → K)
    (xr : ℕ → K) (Qb : Fin nQ → K[X]) (vv : Λ → ℕ → K) : IOP B K F σ α (Row Λ σ δ c nQ) Λ where
  β := β
  ε := ε
  k0 := k0
  k := k
  P := P
  Ng := Ng
  lane := Sum.inl
  h := h
  Z := Lagrange.nodal univ h
  Lam := Sum.elim (Lagrange.basis univ h)
    (Sum.elim (fun j => Lagrange.nodal univ h * (C (β j.2) * X ^ (j.1 : ℕ))) 0)
  Qc := Sum.elim 0 (Sum.elim 0 (Sum.elim Qb 0))
  Φ := Φ
  Gm := Gm
  xr := xr
  disc := fun i => ∃ d, i = Sum.inr (Sum.inr (Sum.inr d))
  pw := fun j => Lagrange.interpolate univ h fun l => vv l j

variable (β : Module.Basis σ B K) (ε : Module.Basis α B F) (c nQ k0 k P Ng : ℕ)
    (h : Λ → K) (Φ : Fin k0 → MvPolynomial ((Fin k0 × σ) ⊕ ℕ) K) (Gm : ℕ → Row Λ σ δ c nQ → ℕ → K)
    (xr : ℕ → K) (Qb : Fin nQ → K[X]) (vv : Λ → ℕ → K)

theorem shape (hh : Function.Injective h) (hk : k0 ≤ k) (hP : 0 < P) (hΦ : ∀ p, (Φ p).totalDegree ≤ 2)
    (hQd : ∀ i, (Qb i).natDegree ≤ nQ - 1) :
    (inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).Shape (Fintype.card Λ + c - 1) (nQ - 1) (Fintype.card Λ) where
  hk := hk
  hP := hP
  hZ l := Lagrange.eval_nodal_at_node (mem_univ l)
  hone l := Lagrange.eval_basis_self hh.injOn (mem_univ l)
  hzero l i hi := by
    rcases i with l' | j | j
    · exact Lagrange.eval_basis_of_ne (fun e => hi (congrArg Sum.inl e)) (mem_univ l)
    · simp [inst, Lagrange.eval_nodal_at_node]
    · simp [inst]
  dZ := by simp [inst]
  dLam i := by
    rcases i with l' | j | j
    · have := Lagrange.natDegree_basis (s := univ) hh.injOn (mem_univ l')
      simp only [inst, Sum.elim_inl, this, card_univ]; omega
    · refine natDegree_mul_le.trans ?_
      have := natDegree_C_mul_X_pow_le (β j.2) j.1
      have := j.1.2
      rw [Lagrange.natDegree_nodal, card_univ]; omega
    · simp [inst]
  dQc i := by
    rcases i with l' | j | j | j
    · simp [inst]
    · simp [inst]
    · exact hQd j
    · simp [inst]
  dΦ := hΦ
  dPw p := by
    have := natDegree_le_of_degree_le (Lagrange.degree_interpolate_le (s := univ) (fun l => vv l p) hh.injOn)
    rw [card_univ] at this
    exact this.trans (by omega)

theorem pw_eval (hh : Function.Injective h) (l : Λ) (j : ℕ) :
    ((inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).pw j).eval (h l) = vv l j :=
  Lagrange.eval_interpolate_at_node (fun l => vv l j) hh.injOn (mem_univ l)

/-- The values that lane l reads: its wires and its public values. -/
noncomputable def reads (s : ℕ → K) (v : ℕ → K) : (Fin k0 × σ) ⊕ ℕ → K :=
  Sum.elim (fun z => algebraMap B K (β.repr (s z.1) z.2)) v

theorem gates_iff (hh : Function.Injective h) (s : Row Λ σ δ c nQ → ℕ → K) :
    (inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).Gates s ↔
      ∀ l p, MvPolynomial.aeval (reads β k0 (s (Sum.inl l)) (vv l)) (Φ p) = 0 := by
  refine forall_congr' fun l => forall_congr' fun p => Eq.congr_left ?_
  exact congrArg (fun f => MvPolynomial.aeval (Sum.elim _ f) (Φ p))
    (funext (pw_eval β ε c nQ k0 k P Ng h Φ Gm xr Qb vv hh l))

/-- The gates of Section B. The public values j < k0 of lane l are v[l,j], and the others are its constants. -/
noncomputable def switched (Ψ : Fin k0 → MvPolynomial ((Fin k0 × σ) ⊕ ℕ) K) (e : MvPolynomial ((Fin k0 × σ) ⊕ ℕ) K)
    (p : Fin k0) : MvPolynomial ((Fin k0 × σ) ⊕ ℕ) K := Ψ p - e * MvPolynomial.X (Sum.inr (p : ℕ))

theorem switched_deg (e : MvPolynomial ((Fin k0 × σ) ⊕ ℕ) K) (hΦ : ∀ p, (Φ p).totalDegree ≤ 2)
    (he : e.totalDegree ≤ 1) (p : Fin k0) : (switched k0 Φ e p).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le (hΦ p) ((MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_X]; omega)))

/-- These gates say Φ_p = e v[l,p] in every lane, for a switch e. -/
theorem switched_gates (e : MvPolynomial ((Fin k0 × σ) ⊕ ℕ) K) (hh : Function.Injective h)
    (s : Row Λ σ δ c nQ → ℕ → K) :
    (inst β ε c nQ k0 k P Ng h (switched k0 Φ e) Gm xr Qb vv).Gates s ↔
      ∀ l p, MvPolynomial.aeval (reads β k0 (s (Sum.inl l)) (vv l)) (Φ p)
        = MvPolynomial.aeval (reads β k0 (s (Sum.inl l)) (vv l)) e * vv l p := by
  rw [gates_iff β ε c nQ k0 k P Ng h _ Gm xr Qb vv hh]
  simp only [switched, map_sub, map_mul, MvPolynomial.aeval_X, sub_eq_zero]
  rfl

/-- the monomial quotient basis spans -/
theorem mono_span (q : K[X]) (hq : q.degree < nQ) :
    ∃ a : Fin nQ → K, ∑ i, C (a i) * X ^ (i : ℕ) = q :=
  ⟨fun i => q.coeff i, by rw [sum_fin (fun i a => C a * X ^ i) (by simp) hq, sum_C_mul_X_pow_eq]⟩

theorem nodal_dvd (hh : Function.Injective h) (s : Finset Λ) (f : K[X]) (hf : ∀ l ∈ s, f.eval (h l) = 0) :
    Lagrange.nodal s h ∣ f :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hij => pairwise_coprime_X_sub_C hh hij)
    fun l hl => dvd_iff_isRoot.2 (hf l hl)

/-- quotient with degree bound -/
theorem quot (hh : Function.Injective h) (s : Finset Λ) (f : K[X]) (hf : ∀ l ∈ s, f.eval (h l) = 0)
    (n : ℕ) (hn : f.natDegree < s.card + n) :
    ∃ q : K[X], f = Lagrange.nodal s h * q ∧ q.degree < n := by
  obtain ⟨q, rfl⟩ := nodal_dvd h hh s f hf
  refine ⟨q, rfl, ?_⟩
  by_cases h0 : q = 0
  · simp [h0]
  · rw [natDegree_mul Lagrange.nodal_ne_zero h0, Lagrange.natDegree_nodal] at hn
    rw [degree_eq_natDegree h0]; exact_mod_cast (by omega : q.natDegree < n)

/-- points of degree >= 2 avoid every product of (X - h_l) -/
theorem nodal_ne (s : Finset Λ) (r : F) (hr : 2 ≤ (minpoly K r).natDegree) :
    aeval r (Lagrange.nodal s h) ≠ 0 := by
  rw [Lagrange.nodal, map_prod, prod_ne_zero_iff]
  intro l _ h0
  have := minpoly.min K r (monic_X_sub_C (h l)) h0
  have := natDegree_le_natDegree this
  rw [natDegree_X_sub_C] at this; omega

/-- {Z(r) r^i beta_u} is a basis of F over the bit field when r has full degree c -/
theorem mask_basis [FiniteDimensional K F] (r : F) (hc : Module.finrank K F = c)
    (hr : (minpoly K r).natDegree = c) (hZ : aeval r (Lagrange.nodal univ h) ≠ 0) :
    ∃ b : Module.Basis (Fin c × σ) B F, ∀ j,
      b j = aeval r ((inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).Lam (Sum.inr (Sum.inl j))) := by
  subst hr
  have hpos : 0 < (minpoly K r).natDegree := hc ▸ Module.finrank_pos
  have : Nonempty (Fin (minpoly K r).natDegree) := ⟨⟨0, hpos⟩⟩
  let b0 := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pow (K := K) r) (by simp [hc])
  let e : F ≃ₗ[B] F := (LinearEquiv.smulOfNeZero F F _ hZ).restrictScalars B
  refine ⟨((β.smulTower b0).reindex (Equiv.prodComm _ _)).map e, fun j => ?_⟩
  simp [e, b0, inst, Algebra.smul_def]

/-- for the IOP: a wire that is zero outside c lanes is fixed by two non-conjugate responses -/
theorem two_point_unique_inst [FiniteDimensional K F] (hh : Function.Injective h) (hk : k0 ≤ k) (hP : 0 < P)
    (hΦ : ∀ p, (Φ p).totalDegree ≤ 2)
    (hQd : ∀ i, (Qb i).natDegree ≤ nQ - 1) (hc : 2 ≤ c) (X0 : Finset Λ) (hX : X0.card = c)
    (s s' : Row Λ σ δ c nQ → ℕ → K) (p : ℕ)
    (hs : ∀ l ∉ X0, s (Sum.inl l) p = 0) (hs' : ∀ l ∉ X0, s' (Sum.inl l) p = 0)
    (r r' : F) (hr : (minpoly K r).natDegree = c) (hr' : (minpoly K r').natDegree = c)
    (hne : minpoly K r ≠ minpoly K r')
    (e : ∀ u, aeval r ((inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).W s p u)
      = aeval r ((inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).W s' p u))
    (e' : ∀ u, aeval r' ((inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).W s p u)
      = aeval r' ((inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).W s' p u)) :
    ∀ l, s (Sum.inl l) p = s' (Sum.inl l) p := by
  set I := inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv
  have H : I.Shape _ _ _ := shape β ε c nQ k0 k P Ng h Φ Gm xr Qb vv hh hk hP hΦ hQd
  have hcard : X0ᶜ.card + c = Fintype.card Λ := by rw [← hX]; exact card_compl_add_card _
  have q : ∀ s : Row Λ σ δ c nQ → ℕ → K, (∀ l ∉ X0, s (Sum.inl l) p = 0) → ∀ u,
      ∃ q : K[X], I.W s p u = Lagrange.nodal X0ᶜ h * q ∧ q.degree < (2 * c : ℕ) := by
    intro s hs u
    refine quot h hh _ _ (fun l hl => ?_) _ (by have := I.W_deg H s p u; omega)
    have := I.W_lane H s l p u
    rw [show s (I.lane l) p = 0 from hs l (mem_compl.1 hl)] at this
    exact this.trans (by simp [IOP.bit])
  intro l
  refine β.ext_elem fun u => (algebraMap B K).injective ?_
  obtain ⟨J, hJ, dJ⟩ := q s hs u
  obtain ⟨J', hJ', dJ'⟩ := q s' hs' u
  have := two_point_unique c r r' hr hr' hne _ J J' (nodal_ne h X0ᶜ r (by omega)) (nodal_ne h X0ᶜ r' (by omega))
    dJ dJ' (by rw [← hJ, ← hJ', e]) (by rw [← hJ, ← hJ', e'])
  have h2 : I.W s p u = I.W s' p u := by rw [hJ, hJ', this]
  exact (I.W_lane H s l p u).symm.trans (h2 ▸ I.W_lane H s' l p u)

/-- every witness gives an honest prover (quotient rows exist with m+2c-1 rows) -/
theorem honest (hh : Function.Injective h) (t : ℕ) (hk : k = k0 + t) (hP : 0 < P) (hPk : P ≤ k0)
    (hΦ : ∀ p, (Φ p).totalDegree ≤ 2)
    (hQd : ∀ i, (Qb i).natDegree ≤ nQ - 1) (hc : 0 < c) (hQ : nQ = Fintype.card Λ + 2 * c - 1)
    (hQs : ∀ q : K[X], q.degree < nQ → ∃ a : Fin nQ → K, ∑ i, C (a i) * Qb i = q)
    (hG1 : ∀ ρ j p, Gm ρ (Sum.inr (Sum.inl j)) p = 0)
    (hG2 : ∀ ρ j p, Gm ρ (Sum.inr (Sum.inr (Sum.inl j))) p = 0)
    (s : Row Λ σ δ c nQ → ℕ → K) (hg : (inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).Gates s)
    (hl : (inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).Glue s) (v : Row Λ σ δ c nQ → K[X])
    (hv : ∀ d, (v (Sum.inr (Sum.inr (Sum.inr d)))).natDegree < P ∧
      ∀ p, s (Sum.inr (Sum.inr (Sum.inr d))) p = (v (Sum.inr (Sum.inr (Sum.inr d)))).coeff p) :
    ∃ H : (inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).Honest (fun j => Sum.inr (Sum.inl j)) t v,
      ∀ R l p, H.low R (Sum.inl l) p = s (Sum.inl l) p := by
  set I := inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv with hI
  have H : I.Shape _ _ _ := shape β ε c nQ k0 k P Ng h Φ Gm xr Qb vv hh (by omega) hP hΦ hQd
  let s0 : (Fin k0 → Fin c × σ → K) → Row Λ σ δ c nQ → ℕ → K := fun R =>
    Sum.elim (fun l => s (Sum.inl l)) (Sum.elim (fun j p => if hp : p < k0 then R ⟨p, hp⟩ j else 0) 0)
  have hq : ∀ R (p : Fin k0), ∃ q : K[X],
      MvPolynomial.aeval (Sum.elim (fun v : Fin k0 × σ => I.W (s0 R) v.1 v.2) I.pw) (Φ p) = Lagrange.nodal univ h * q
        ∧ q.degree < nQ := by
    intro R p
    refine quot h hh _ _ (fun l _ => ?_) _ ?_
    · have := I.gate_lane H (s0 R) l p
      unfold IOP.gatePoly at this
      rw [eval_sub, eval_mul, H.hZ, zero_mul, sub_zero] at this
      exact this.trans (hg l p)
    · have := MvPolynomial.aeval_natDegree_le _ (hΦ p)
        (Sum.elim (fun v : Fin k0 × σ => I.W (s0 R) v.1 v.2) I.pw)
        fun i => i.casesOn (fun _ => I.W_deg H (s0 R) _ _) H.dPw
      refine this.trans_lt ?_
      rw [card_univ]; omega
  choose q hq1 hq2 using hq
  choose qa hqa using fun R p => hQs _ (hq2 R p)
  let low : (Fin k0 → Fin c × σ → K) → Row Λ σ δ c nQ → Fin k0 → K := fun R =>
    Sum.elim (fun l p => s (Sum.inl l) p) (Sum.elim (fun j p => R p j)
      (Sum.elim (fun i p => qa R p i) fun d p => s (Sum.inr (Sum.inr (Sum.inr d))) p))
  have sy : ∀ R (τ : _ → Fin t → K) i p (hp : p < k0), I.syms (low R) τ i p = low R i ⟨p, hp⟩ :=
    fun R τ i p hp => dite_eq_left hp
  refine ⟨⟨low, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · rintro (l | j | j) hi
    · exact Or.inr fun _ _ => rfl
    · exact absurd ⟨j, rfl⟩ hi
    · exact Or.inl rfl
  · intro R τ p
    have e1 : ∀ v : Fin k0 × σ, I.W (I.syms (low R) τ) v.1 v.2 = I.W (s0 R) v.1 v.2 := by
      intro v
      refine sum_congr rfl fun i _ => ?_
      rw [sy R τ i _ v.1.2]
      rcases i with l | j | j
      · rfl
      · simp [low, s0]
      · have : I.Lam (Sum.inr (Sum.inr j)) = 0 := rfl
        rw [this, mul_zero, mul_zero]
    have e2 : I.Q (I.syms (low R) τ) p = q R p := by
      unfold IOP.Q
      simp only [sy R τ _ _ p.2]
      have e3 : I.Qc = Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim Qb fun _ => 0)) := rfl
      simp only [e3, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero,
        sum_const_zero, zero_add, add_zero, low]
      exact hqa R p
    unfold IOP.gatePoly
    rw [e2, sub_eq_zero]
    exact (congrArg (fun f => MvPolynomial.aeval (Sum.elim f I.pw) (Φ p)) (funext e1)).trans (hq1 R p)
  · intro R τ ρ hρ
    rw [← hl ρ hρ]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p hp => ?_
    have hp' : p < k0 := lt_of_lt_of_le (mem_range.1 hp) hPk
    rw [sy R τ i p hp']
    rcases i with l | j | j | d
    · rfl
    · rw [show I.Gm ρ _ p = 0 from hG1 ρ j p, zero_mul, zero_mul]
    · rw [show I.Gm ρ _ p = 0 from hG2 ρ j p, zero_mul, zero_mul]
    · rfl
  · rintro R τ _ ⟨d, rfl⟩
    have hd := (hv d).1
    rw [as_sum_range' (v _) k (by omega)]
    refine sum_congr rfl fun p _ => congrArg _ ?_
    by_cases hp : p < k0
    · rw [sy R τ _ p hp]; exact (hv d).2 p
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact (dite_eq_right hp).trans (dite_eq_right fun h' => h'.1 ⟨d, rfl⟩)

/-- the quotient basis {Lag_l, Z X^i} spans -/
theorem lag_span (hh : Function.Injective h) (n : ℕ) (hn : 0 < n) (q : K[X])
    (hq : q.natDegree < Fintype.card Λ + n) : ∃ (a : Λ → K) (b : Fin n → K),
      ∑ l, C (a l) * Lagrange.basis univ h l + ∑ i, C (b i) * (Lagrange.nodal univ h * X ^ (i : ℕ)) = q := by
  obtain ⟨q', e, d⟩ := quot h hh univ (q - Lagrange.interpolate univ h fun l => q.eval (h l))
    (fun l hl => by rw [eval_sub, Lagrange.eval_interpolate_at_node _ hh.injOn hl, sub_self]) n (by
      have := natDegree_le_of_degree_le
        (Lagrange.degree_interpolate_le (s := univ) (fun l => q.eval (h l)) hh.injOn)
      rw [card_univ] at this ⊢
      exact (natDegree_sub_le _ _).trans_lt (max_lt hq (by omega)))
  obtain ⟨b, hb⟩ := mono_span n q' d
  refine ⟨fun l => q.eval (h l), b, ?_⟩
  have e2 : ∑ i, C (b i) * (Lagrange.nodal univ h * X ^ (i : ℕ)) = Lagrange.nodal univ h * q' := by
    rw [← hb, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [e2, ← e, Lagrange.interpolate_apply, add_sub_cancel]

/-- Equal view laws for the concrete IOP: all side conditions reduced to deg r = c = [F:K] >= 2,
distinct nonzero points, cM nonzero -/
theorem equal_views_inst [FiniteDimensional K F] (t : ℕ) (hk : k = k0 + t) (hP : 0 < P) (hPk : P ≤ k0)
    (hc : 2 ≤ c) (hF : Module.finrank K F = c) (v : Row Λ σ δ c nQ → K[X])
    (hv : ∀ d, (v (Sum.inr (Sum.inr (Sum.inr d)))).natDegree < P)
    (H H' : (inst β ε c nQ k0 k P Ng h Φ Gm xr Qb vv).Honest (fun j => Sum.inr (Sum.inl j)) t v)
    (x : Fin t → K) (hx : Function.Injective x) (h0 : ∀ j, x j ≠ 0) (r : F)
    (hr : (minpoly K r).natDegree = c) (θ : E) (cf : Row Λ σ δ c nQ → E) (cM : E) (hcM : cM ≠ 0) :
    ∃ e : IOP.Coins _ E _ t ≃ IOP.Coins _ E _ t,
      ∀ z, H.view x r θ cf cM z = H'.view x r θ cf cM (e z) := by
  have hZ := nodal_ne h univ r (by omega)
  obtain ⟨b, hb⟩ := mask_basis β ε c nQ k0 k P Ng h Φ Gm xr Qb vv r hF hr hZ
  exact IOP.equal_views H H' (Sum.inr_injective.comp Sum.inl_injective) hP (show P ≤ k by omega) hk
    (by rintro _ ⟨d, rfl⟩; exact hv d) x hx h0 r hZ b hb θ cf cM hcM

end BinaryTwoChallenge
#print axioms BinaryTwoChallenge.shape
#print axioms BinaryTwoChallenge.switched_gates
#print axioms BinaryTwoChallenge.mask_basis
#print axioms BinaryTwoChallenge.nodal_ne
#print axioms BinaryTwoChallenge.two_point_unique_inst
#print axioms BinaryTwoChallenge.honest
#print axioms BinaryTwoChallenge.lag_span
#print axioms BinaryTwoChallenge.equal_views_inst
