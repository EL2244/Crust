import Seed.Proof.SessionBase
import Seed.Proof.Dealing.Basic
/-! # Polynomial families for the session's true values -/
noncomputable section
namespace Seed.Session
open Classical Finset Seed.Uq
variable {F M N ι : Type} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] {m : ℕ}

/-- Two polynomials of degree below m that agree at m points are equal. -/
theorem poly_ext {g g' : F → M} (hg : Poly m g) (hg' : Poly m g') {J : Finset F} (hJ : m ≤ #J)
    (h : ∀ j ∈ J, g j = g' j) : g = g' := funext fun x => by
  rw [← through_poly hg hJ x, through_congr h, through_poly hg' hJ]
/-- If the given points lie on a polynomial of degree at most f, the fitted one passes through them. -/
theorem fitted_spec {S U V P : Type} {p : Setup F S U V P} {s : S} {f : ℕ} {y : F → Option p.Row}
    (h : ∃ c, ∀ j u, y j = some u → u = at' f c j) {j : F} (hj : j ∈ p.committee s) {u : p.Row} (hu : y j = some u) :
    at' f (fitted (p := p) s y) j = u := by
  obtain ⟨c, hc⟩ := h
  set J := dom (p := p) s y with hJ
  have hjJ : j ∈ J := mem_filter.2 ⟨hj, by simp [hu]⟩
  have val : ∀ i ∈ J, (y i).getD 0 = at' f c i := fun i hi => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hi).2
    rw [hv, Option.getD_some, hc i v hv]
  have inj : Set.InjOn (id : F → F) J := fun _ _ _ _ h => h
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff F]
  intro φ
  rw [map_sub, sub_eq_zero]
  set Q := Lagrange.interpolate J id (fun i => φ ((y i).getD 0)) with hQ
  have nQ : Q.natDegree < f + 1 := by
    by_cases q0 : Q = 0
    · simp [q0]
    refine (Polynomial.natDegree_lt_iff_degree_lt q0).2 ?_
    by_cases hle : #J ≤ f + 1
    · exact lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ inj) (by exact_mod_cast hle)
    set R : Polynomial F := ∑ k ∈ range (f + 1), Polynomial.C (φ (c k)) * Polynomial.X ^ k with hR
    have dR : R.degree < ((f + 1 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k hk => ?_)
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast mem_range.1 hk)
    have : R = Q := Lagrange.eq_interpolate_of_eval_eq _ inj
      (dR.trans_le (by exact_mod_cast (not_le.1 hle).le)) fun i hi => by
        rw [id, val i hi, hR, Polynomial.eval_finsetSum, at', map_sum]
        exact sum_congr rfl fun k _ => by
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_smul, smul_eq_mul,
            mul_comm]
    exact this ▸ dR
  have e1 : φ (at' f (fitted (p := p) s y) j) = Q.eval j := by
    rw [Polynomial.eval_eq_sum_range' nQ, at', map_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [fitted, ← hJ, map_smul, map_sum, hQ, Lagrange.interpolate_apply, Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul, smul_eq_mul]
    rw [mul_comm]
    congr 1
    exact sum_congr rfl fun i _ => mul_comm _ _
  have := Lagrange.eval_interpolate_at_node (fun i => φ ((y i).getD 0)) inj hjJ
  rw [e1, hQ]
  exact this.trans (by rw [hu, Option.getD_some])
theorem poly_zero : Poly m fun _ : F => (0 : M) := ⟨0, fun _ => by simp⟩
theorem poly_pi {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module F (X i)] {g : F → (i : ι) → X i}
    (h : ∀ i, Poly m fun x => g x i) : Poly m g := by
  choose c hc using h
  exact ⟨fun k i => c i k, fun x => funext fun i => by simpa [Finset.sum_apply] using hc i x⟩
theorem poly_apply {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module F (X i)] {g : F → (i : ι) → X i}
    (h : Poly m g) (i : ι) : Poly m fun x => g x i := h.map (LinearMap.proj i)
theorem poly_fst {g : F → M × N} (h : Poly m g) : Poly m fun x => (g x).1 := h.map (LinearMap.fst F M N)
theorem poly_snd {g : F → M × N} (h : Poly m g) : Poly m fun x => (g x).2 := h.map (LinearMap.snd F M N)
theorem poly_prod {g : F → M} {g' : F → N} (h : Poly m g) (h' : Poly m g') : Poly m fun x => (g x, g' x) := by
  simpa using (h.map (LinearMap.inl F M N)).add (h'.map (LinearMap.inr F M N))
theorem poly_eval {q : Polynomial F} (hq : q.natDegree < m) (e : M) : Poly m fun x => q.eval x • e :=
  ⟨fun k => q.coeff k • e, fun x => by
    show q.eval x • e = _
    rw [Polynomial.eval_eq_sum_range' hq, sum_smul]
    exact sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]⟩
theorem natDegree_basis (f : ℕ) (l : Fin (f + 1)) : (Dealing.basis (F := F) f l).natDegree < f + 1 := by
  refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine (sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp)
  exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_add_C _).le
/-- A column reads its values at the slots. -/
theorem sum_basis {f : ℕ} (hd : ∀ l l' : Fin (f + 1), (l.val : F) = l'.val → l = l') (y : Fin (f + 1) → M)
    (l : Fin (f + 1)) : ∑ l', (Dealing.basis f l').eval (-((l.val : F) + 1)) • y l' = y l := by
  simp only [Dealing.basis_eval f hd]
  simp

variable {S U V P : Type} {p : Setup F S U V P} {v : V}
theorem tag_add (g : p.Coin) (y y' : p.Pair v) : tag g (y + y') = tag g y + tag g y' := by
  simp only [tag, Prod.fst_add, Prod.snd_add, map_add]; abel
theorem tag_sub (g : p.Coin) (y y' : p.Pair v) : tag g (y - y') = tag g y - tag g y' := by
  simp only [tag, Prod.fst_sub, Prod.snd_sub, map_sub]; abel
theorem poly_tag (g : p.Coin) {y : F → p.Pair v} (h : Poly m y) : Poly m fun x => tag g (y x) :=
  (poly_snd h).add ((poly_fst h).map (p.mac v g))
namespace Frame
variable {S U V P Pr K G Col : Type} {A : Kinds} {k : ℕ} {p : Setup F S U V P} {w : Frame p Pr A K G Col k}
  {σ σ' : w.State} {r : w.τ.Run} {i j : F} {d : Dealing (F := F) w.τ}
/-- The true family passes through each point that a listed process holds, if these points lie on a polynomial. -/
theorem family_at (ex : ∃ c, ∀ π y, (w.attempt π, (σ.mem π).joins) = r → (σ.mem π).held i = some (d, some y) →
    y = at' (p.f r.1) c (w.point π)) {ρ : Pr} {y : p.Row} (hk : r.2 j = some (w.keys ρ)) (hj : j ∈ p.committee r.1)
    (hr : (w.attempt ρ, (σ.mem ρ).joins) = r) (hp : w.point ρ = j) (hy : (σ.mem ρ).held i = some (d, some y)) :
    at' (p.f r.1) (family σ r i d) j = y := by
  obtain ⟨c, hc⟩ := ex
  refine fitted_spec ⟨c, fun l u hu => ?_⟩ hj (by simp [heldAt, hk, keys, hr, hp, hy])
  obtain ⟨π, -, hu⟩ := Option.bind_eq_some_iff.1 hu
  split_ifs at hu with a
  obtain ⟨⟨d', o⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hu
  dsimp only at h2
  split_ifs at h2 with b
  exact a.2 ▸ hc π u a.1 (by rw [h1, b, h2])
theorem family_congr (hj : ∀ π, (σ'.mem π).joins = (σ.mem π).joins)
    (h : ∀ π, (w.attempt π, (σ.mem π).joins) = r → (σ'.mem π).held i = (σ.mem π).held i) :
    family σ' r i d = family σ r i d := by
  have : heldAt σ' r i d = heldAt σ r i d := funext fun l => by
    unfold heldAt
    refine congrArg _ (funext fun π => ?_)
    rw [hj]
    split_ifs with a
    · rw [h π a.1]
    · rfl
  unfold family
  rw [this]
end Frame
end Seed.Session
