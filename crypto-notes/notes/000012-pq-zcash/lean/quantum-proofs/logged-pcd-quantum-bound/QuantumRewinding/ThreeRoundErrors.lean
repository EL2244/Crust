import QuantumRewinding.CurveAgreement
/-! Round-by-round errors of the three-round instance, for one slot. -/
open Finset Polynomial
noncomputable section
namespace QuantumRewinding

/-- Rows are polynomials of degree below k₀ given on the points σ; columns are taken at the points θ.
Constraints: linear ones (coefficients A, constants cst D) and products in fixed triples of rows.
loc places the entries of the word among the wires. -/
structure Lig (K Pos Lin Trp Dat : Type) [Field K] [Fintype Pos] (k0 k1 k : ℕ) where
  σ : Fin k0 → K
  θ : Pos → K
  σi : Function.Injective σ
  θi : Function.Injective θ
  card : Fintype.card Pos = 8 * k0
  k0pos : 0 < k0
  A : Lin → Fin k1 → Fin k0 → K
  cst : Dat → Lin → K
  trp : Trp → Fin k1 × Fin k1 × Fin k1
  loc : Fin k → Fin k1 × Fin k0

namespace Lig
open Classical
variable {K Pos Lin Trp Dat : Type} [Field K] [Fintype K] [Fintype Pos] [Fintype Lin] [Fintype Trp] {k0 k1 k : ℕ}
  (L : Lig K Pos Lin Trp Dat k0 k1 k)
/-- The defect of each constraint on the wires W. -/
def res (D : Dat) (W : Fin k1 → Fin k0 → K) : Lin ⊕ Trp × Fin k0 → K
  | .inl j => ∑ i, ∑ s, L.A j i s * W i s - L.cst D j
  | .inr x => W (L.trp x.1).1 x.2 * W (L.trp x.1).2.1 x.2 - W (L.trp x.1).2.2 x.2
def ip (v : Fin k0 → K) : K[X] := Lagrange.interpolate univ L.σ v
/-- The maps Qd and Ln, on any commutative ring R of row values, with coefficients c(weight polynomial). -/
def Qd {R : Type} [CommRing R] (c : K[X] → R) (a' : Lin ⊕ Trp × Fin k0 → K) (x : Fin k1 → R) : R :=
  ∑ i, c (L.ip fun s => ∑ j, a' (.inl j) * L.A j i s) * x i
    + ∑ t, c (L.ip fun s => a' (.inr (t, s))) * (x (L.trp t).1 * x (L.trp t).2.1 - x (L.trp t).2.2)
def Ln {R : Type} [CommRing R] (c : K[X] → R) (a : Fin k → K) (x : Fin k1 → R) : R :=
  ∑ n, c (L.ip fun s => if s = (L.loc n).2 then a n else 0) * x (L.loc n).1
/-- nv_c. -/
def nv (D : Dat) (a' : Lin ⊕ Trp × Fin k0 → K) : K := ∑ j, a' (.inl j) * L.cst D j
def comb (ρ : K) (x : Fin k1 → K) : K := ∑ i, x i * ρ ^ (i : ℕ)
/-- Column p fits. -/
def fit (f : Pos → Fin k1 → K) (ρ : K) (m : K[X]) (a : Fin k → K) (a' : Lin ⊕ Trp × Fin k0 → K) (g g' : K[X]) (p : Pos) :
    Prop := m.eval (L.θ p) = comb ρ (f p) ∧ g.eval (L.θ p) = L.Qd (eval (L.θ p)) a' (f p) ∧
      g'.eval (L.θ p) = L.Ln (eval (L.θ p)) a (f p)
def B1 (f : Pos → Fin k1 → K) : Finset K := univ.filter fun ρ => ∃ (g : K[X]) (S : Finset Pos), g.degree < k0 ∧
  5 * k0 ≤ S.card ∧ (∀ p ∈ S, g.eval (L.θ p) = comb ρ (f p)) ∧
  ∃ i, ¬ ∃ v : K[X], v.degree < k0 ∧ ∀ p ∈ S, v.eval (L.θ p) = f p i
/-- The codewords that agree with the rows where m₂ meets the combination, and the wires W* read from them. -/
def row (f : Pos → Fin k1 → K) (ρ : K) (m : K[X]) (i : Fin k1) : K[X] :=
  if h : ∃ v : K[X], v.degree < k0 ∧ ∀ p, m.eval (L.θ p) = comb ρ (f p) → v.eval (L.θ p) = f p i then h.choose else 0
def W (f : Pos → Fin k1 → K) (ρ : K) (m : K[X]) (i : Fin k1) (s : Fin k0) : K := (L.row f ρ m i).eval (L.σ s)
def B2 (D : Dat) (f : Pos → Fin k1 → K) (ρ : K) (m : K[X]) : Finset (Lin ⊕ Trp × Fin k0 → K) :=
  univ.filter fun a' => L.res D (L.W f ρ m) ≠ 0 ∧ a' ⬝ᵥ L.res D (L.W f ρ m) = 0
def B3 (k2 : ℕ) (f : Pos → Fin k1 → K) (ρ : K) (m : K[X]) (a : Fin k → K) (a' : Lin ⊕ Trp × Fin k0 → K) (g g' : K[X]) :
    Finset (Fin k2 → Pos) := univ.filter fun q =>
  (univ.filter (L.fit f ρ m a a' g g')).card < 5 * k0 ∧ ∀ j, L.fit f ρ m a a' g g' (q j)

theorem eq_on {g g' : K[X]} {n : ℕ} (h : g.degree < n) (h' : g'.degree < n) (S : Finset Pos) (c : n ≤ S.card)
    (e : ∀ p ∈ S, g.eval (L.θ p) = g'.eval (L.θ p)) : g = g' :=
  eq_of_degrees_lt_of_eval_index_eq S L.θi.injOn (h.trans_le (by exact_mod_cast c)) (h'.trans_le (by exact_mod_cast c)) e
theorem roots_le {x : Fin k1 → K} (h : x ≠ 0) : (univ.filter fun ρ => comb ρ x = 0).card ≤ k1 - 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have ne : (∑ i : Fin k1, C (x i) * X ^ (i : ℕ) : K[X]) ≠ 0 := fun z => hi (by
    simpa [finset_sum_coeff, Fin.val_inj] using congrArg (coeff · i) z)
  have d := (natDegree_lt_iff_degree_lt ne).2 (degree_sum_fin_lt x)
  refine le_trans (card_le_degree_of_subset_roots (p := ∑ i : Fin k1, C (x i) * X ^ (i : ℕ)) fun ρ a => ?_) (by omega)
  rw [mem_roots ne, IsRoot, eval_finset_sum]
  simpa [comb] using (mem_filter.1 (mem_val.mp a)).2
/-- Correlated agreement for this code, at distance 3/8 and for curves of degree k₁ − 1. -/
theorem gap (f : Pos → Fin k1 → K) (h : (k1 - 1) * (8 * k0) < (univ.filter fun ρ : K => ∃ g : K[X], g.degree < k0 ∧
      (univ.filter fun p => g.eval (L.θ p) ≠ comb ρ (f p)).card ≤ 3 * k0).card) :
    ∃ v : Fin k1 → K[X], (∀ i, (v i).degree < k0) ∧ (univ.filter fun p => ∃ i, (v i).eval (L.θ p) ≠ f p i).card ≤ 3 * k0 := by
  have ex : ∀ ρ : K, ∃ g : K[X], (∃ g : K[X], g.degree < k0 ∧ (univ.filter fun p => g.eval (L.θ p) ≠ comb ρ (f p)).card ≤ 3 * k0) →
      g.degree < k0 ∧ (univ.filter fun p => g.eval (L.θ p) ≠ comb ρ (f p)).card ≤ 3 * k0 := fun ρ => by
    by_cases c : ∃ g : K[X], g.degree < k0 ∧ (univ.filter fun p => g.eval (L.θ p) ≠ comb ρ (f p)).card ≤ 3 * k0
    exacts [c.imp fun _ a _ => a, ⟨0, fun a => absurd a c⟩]
  choose P hP using ex
  obtain ⟨W, w, v, dv, hv⟩ := CurveAgreement.curve (l := k1 - 1) (e := 3 * k0) (P := P) L.θi
    (u := fun p => ∑ i : Fin k1, C (f p i) * X ^ (i : ℕ))
    (fun p => natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)) L.k0pos
    (by rw [L.card]; omega) (L.card ▸ h) fun ρ r => ⟨(hP ρ (mem_filter.1 r).2).1, by
      refine (card_le_card fun p a => ?_).trans (hP ρ (mem_filter.1 r).2).2
      exact mem_filter.2 ⟨mem_univ _, by simpa [CurveAgreement.err, eval_finset_sum, comb] using a⟩⟩
  refine ⟨fun i => v i, fun i => dv i, (card_le_card fun p a => by_contra fun n => ?_).trans w⟩
  obtain ⟨i, ne⟩ := (mem_filter.1 a).2
  exact ne (by simpa [finset_sum_coeff, Fin.val_inj] using hv p n i)
theorem B1_card (f : Pos → Fin k1 → K) : (L.B1 f).card ≤ (k1 - 1) * (8 * k0) := by
  by_contra c
  obtain ⟨v, dv, ce⟩ := L.gap f ((not_le.1 c).trans_le (card_le_card fun ρ a => by
    obtain ⟨g, S, d, cs, e, -⟩ := (mem_filter.1 a).2
    refine mem_filter.2 ⟨mem_univ _, g, d, ?_⟩
    have : (univ.filter fun p => g.eval (L.θ p) ≠ comb ρ (f p)).card ≤ Sᶜ.card :=
      card_le_card fun p b => mem_compl.2 fun s => (mem_filter.1 b).2 (e p s)
    rw [card_compl, L.card] at this; omega))
  set E := univ.filter fun p => ∃ i, (v i).eval (L.θ p) ≠ f p i with hE
  have sub : L.B1 f ⊆ E.biUnion fun p => univ.filter fun ρ => comb ρ (fun i => (v i).eval (L.θ p) - f p i) = 0 := by
    intro ρ a
    obtain ⟨g, S, d, cs, e, i, ni⟩ := (mem_filter.1 a).2
    have ev : ∀ p, (∑ i : Fin k1, C (ρ ^ (i : ℕ)) * v i).eval (L.θ p) = comb ρ fun i => (v i).eval (L.θ p) := fun p => by
      simp [eval_finset_sum, comb, mul_comm]
    have eg : g = ∑ i : Fin k1, C (ρ ^ (i : ℕ)) * v i := by
      refine L.eq_on d (mem_degreeLT.1 (Submodule.sum_mem _ fun i _ => ?_)) (S \ E) ?_ fun p hp => ?_
      · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (mem_degreeLT.2 (dv i))
      · have := le_card_sdiff E S; omega
      · rw [e p (mem_sdiff.1 hp).1, ev]
        exact congrArg _ (funext fun i => by
          by_contra n; exact (mem_sdiff.1 hp).2 (mem_filter.2 ⟨mem_univ _, i, fun z => n z.symm⟩))
    obtain ⟨p, hp, n⟩ : ∃ p ∈ S, (v i).eval (L.θ p) ≠ f p i := by
      by_contra z; push Not at z; exact ni ⟨v i, dv i, z⟩
    refine mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ _, i, n⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have := e p hp
    rw [eg, ev] at this
    simpa [comb, sub_mul, sum_sub_distrib, sub_eq_zero] using this
  have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ (k1 - 1) fun p hp => roots_le (by
    obtain ⟨i, n⟩ := (mem_filter.1 hp).2
    exact fun z => n (sub_eq_zero.1 (congrFun z i))))
  exact c (this.trans ((Nat.mul_le_mul_right _ ce).trans (by nlinarith)))
theorem B2_card (D : Dat) (f : Pos → Fin k1 → K) (ρ : K) (m : K[X]) :
    (L.B2 D f ρ m).card * Fintype.card K ≤ Fintype.card (Lin ⊕ Trp × Fin k0 → K) := by
  unfold B2
  generalize L.res D (L.W f ρ m) = r
  by_cases z : r = 0
  · simp [z]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 z
  rw [← card_univ (α := K), ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun x => x.1 + Pi.single j x.2) (fun _ _ => mem_univ _) fun x a y b e => ?_
  have a := (mem_filter.1 (mem_product.1 a).1).2.2
  have b := (mem_filter.1 (mem_product.1 b).1).2.2
  have e2 := congrArg (· ⬝ᵥ r) e
  simp only [add_dotProduct, a, b, single_dotProduct, zero_add] at e2
  have e3 : x.2 = y.2 := mul_right_cancel₀ hj e2
  simp only [e3] at e
  exact Prod.ext (add_right_cancel e) e3
theorem B3_card (k2 : ℕ) (f : Pos → Fin k1 → K) (ρ : K) (m : K[X]) (a : Fin k → K) (a' : Lin ⊕ Trp × Fin k0 → K)
    (g g' : K[X]) : ((L.B3 k2 f ρ m a a' g g').card : ℝ) ≤ (5 / 8) ^ k2 * Fintype.card (Fin k2 → Pos) := by
  have : (L.B3 k2 f ρ m a a' g g').card ≤ (5 * k0) ^ k2 := by
    by_cases c : (univ.filter (L.fit f ρ m a a' g g')).card < 5 * k0
    · refine (card_le_card (t := Fintype.piFinset fun _ => univ.filter (L.fit f ρ m a a' g g')) fun q b => ?_).trans ?_
      · simpa using (mem_filter.1 b).2.2
      · rw [Fintype.card_piFinset_const]; exact Nat.pow_le_pow_left c.le _
    · simp [B3, c]
  refine (Nat.cast_le.2 this).trans (le_of_eq ?_)
  rw [Fintype.card_fun, L.card, Fintype.card_fin]; push_cast; rw [← mul_pow]; congr 1; ring
theorem ip_deg (v : Fin k0 → K) : (L.ip v).natDegree ≤ k0 - 1 := by
  have := Lagrange.degree_interpolate_le (s := univ) v L.σi.injOn
  rw [card_univ, Fintype.card_fin] at this
  exact natDegree_le_iff_degree_le.2 this
theorem ip_eval (v : Fin k0 → K) (s : Fin k0) : (L.ip v).eval (L.σ s) = v s :=
  Lagrange.eval_interpolate_at_node v L.σi.injOn (mem_univ s)
theorem Qd_eval (a' : Lin ⊕ Trp × Fin k0 → K) (v : Fin k1 → K[X]) (x : K) :
    (L.Qd id a' v).eval x = L.Qd (eval x) a' fun i => (v i).eval x := by simp [Qd, eval_finset_sum]
theorem Ln_eval (a : Fin k → K) (v : Fin k1 → K[X]) (x : K) :
    (L.Ln id a v).eval x = L.Ln (eval x) a fun i => (v i).eval x := by simp [Ln, eval_finset_sum]
theorem degs {v : Fin k1 → K[X]} (d : ∀ i, (v i).degree < k0) (a : Fin k → K) (a' : Lin ⊕ Trp × Fin k0 → K) :
    (L.Qd id a' v).degree < (3 * k0 : ℕ) ∧ (L.Ln id a v).degree < (3 * k0 : ℕ) := by
  have n : ∀ i, (v i).natDegree ≤ k0 := fun i => natDegree_le_iff_degree_le.2 (d i).le
  have p := L.k0pos
  have w : ∀ {q : K[X]}, q.natDegree ≤ k0 - 1 + (k0 + k0) → q.degree < (3 * k0 : ℕ) := fun h =>
    degree_le_natDegree.trans_lt (by exact_mod_cast (by omega))
  have u : ∀ c i, (L.ip c * v i).natDegree ≤ k0 - 1 + (k0 + k0) := fun c i =>
    natDegree_mul_le_of_le (L.ip_deg c) ((n i).trans (by omega))
  refine ⟨w (natDegree_add_le_of_degree_le (natDegree_sum_le_of_forall_le _ _ fun i _ => u _ i)
    (natDegree_sum_le_of_forall_le _ _ fun t _ => natDegree_mul_le_of_le (L.ip_deg _) ?_)),
    w (natDegree_sum_le_of_forall_le _ _ fun i _ => u _ _)⟩
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le (n _) (n _)) ((n _).trans (by omega)))
theorem sums (D : Dat) (v : Fin k1 → K[X]) (a : Fin k → K) (a' : Lin ⊕ Trp × Fin k0 → K) :
    ∑ s, (L.Qd id a' v).eval (L.σ s) - L.nv D a' = a' ⬝ᵥ L.res D (fun i s => (v i).eval (L.σ s)) ∧
    ∑ s, (L.Ln id a v).eval (L.σ s) = a ⬝ᵥ fun n => (v (L.loc n).1).eval (L.σ (L.loc n).2) := by
  constructor
  · simp only [Qd_eval]
    simp only [Qd, ip_eval, nv, dotProduct, Fintype.sum_sum_type, res, sum_add_distrib, Fintype.sum_prod_type_right]
    have : ∑ s, ∑ i, (∑ j, a' (.inl j) * L.A j i s) * (v i).eval (L.σ s)
        = ∑ j, a' (.inl j) * ∑ i, ∑ s, L.A j i s * (v i).eval (L.σ s) := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm, sum_congr rfl fun i _ => sum_comm, sum_comm]
    rw [this]
    simp only [mul_sub (a' (.inl _)), sum_sub_distrib]
    ring
  · simp only [Ln_eval]
    simp only [Ln, ip_eval, dotProduct]
    rw [sum_comm]
    simp
/-- In a good pair the wires W* meet all constraints and the symbol is true. -/
theorem good {k2 : ℕ} {D : Dat} {f : Pos → Fin k1 → K} {ρ : K} {m : K[X]} {a : Fin k → K} {a' : Lin ⊕ Trp × Fin k0 → K}
    {g g' : K[X]} {y : K} {q : Fin k2 → Pos} (n1 : ρ ∉ L.B1 f) (n2 : a' ∉ L.B2 D f ρ m) (n3 : q ∉ L.B3 k2 f ρ m a a' g g')
    (dm : m.degree < k0) (dg : g.degree < (3 * k0 : ℕ)) (dg' : g'.degree < (3 * k0 : ℕ))
    (s1 : ∑ s, g.eval (L.σ s) = L.nv D a') (s2 : ∑ s, g'.eval (L.σ s) = y) (ft : ∀ j, L.fit f ρ m a a' g g' (q j)) :
    L.res D (L.W f ρ m) = 0 ∧ y = a ⬝ᵥ fun n => L.W f ρ m (L.loc n).1 (L.loc n).2 := by
  have c : 5 * k0 ≤ (univ.filter (L.fit f ρ m a a' g g')).card :=
    not_lt.1 fun c => n3 (mem_filter.2 ⟨mem_univ _, c, ft⟩)
  have r : ∀ i, (L.row f ρ m i).degree < k0 ∧ ∀ p, m.eval (L.θ p) = comb ρ (f p) → (L.row f ρ m i).eval (L.θ p) = f p i :=
    fun i => by
      have ex : ∃ v : K[X], v.degree < k0 ∧ ∀ p, m.eval (L.θ p) = comb ρ (f p) → v.eval (L.θ p) = f p i := by
        by_contra z
        refine n1 (mem_filter.2 ⟨mem_univ _, m, univ.filter fun p => m.eval (L.θ p) = comb ρ (f p), dm,
          c.trans (card_le_card fun p b => mem_filter.2 ⟨mem_univ _, (mem_filter.1 b).2.1⟩),
          fun p b => (mem_filter.1 b).2, i, by simpa using z⟩)
      rw [row, dif_pos ex]; exact ex.choose_spec
  have d := L.degs (fun i => (r i).1) a a'
  have e : ∀ p ∈ univ.filter (L.fit f ρ m a a' g g'), (fun i => (L.row f ρ m i).eval (L.θ p)) = f p := fun p b =>
    funext fun i => (r i).2 p (mem_filter.1 b).2.1
  have e1 := L.eq_on dg d.1 _ (le_trans (by omega) c) fun p b => by rw [Qd_eval, e p b]; exact (mem_filter.1 b).2.2.1
  have e2 := L.eq_on dg' d.2 _ (le_trans (by omega) c) fun p b => by rw [Ln_eval, e p b]; exact (mem_filter.1 b).2.2.2
  have t := L.sums D (L.row f ρ m) a a'
  rw [← e1, ← e2, s1, s2, sub_self] at t
  exact ⟨by_contra fun z => n2 (mem_filter.2 ⟨mem_univ _, z, t.1.symm⟩), t.2⟩
/-- Honest provers pass, with each message chosen before the later challenges. -/
theorem complete {D : Dat} {w : Fin k1 → Fin k0 → K} (h : L.res D w = 0) (ρ : K) : ∃ m : K[X], m.degree < k0 ∧
    ∀ a a', ∃ g g' : K[X], g.degree < (3 * k0 : ℕ) ∧ g'.degree < (3 * k0 : ℕ) ∧
      ∑ s, g.eval (L.σ s) = L.nv D a' ∧ ∑ s, g'.eval (L.σ s) = a ⬝ᵥ (fun n => w (L.loc n).1 (L.loc n).2) ∧
      ∀ p, L.fit (fun p i => (L.ip (w i)).eval (L.θ p)) ρ m a a' g g' p := by
  have p := L.k0pos
  have dv : ∀ i, (L.ip (w i)).degree < k0 := fun i =>
    degree_le_natDegree.trans_lt (by exact_mod_cast (L.ip_deg _).trans_lt (by omega))
  have t := L.sums D fun i => L.ip (w i)
  simp only [ip_eval, h, dotProduct_zero, sub_eq_zero] at t
  refine ⟨∑ i : Fin k1, C (ρ ^ (i : ℕ)) * L.ip (w i), mem_degreeLT.1 (Submodule.sum_mem _ fun i _ => ?_), fun a a' => ⟨_, _,
    (L.degs dv a a').1, (L.degs dv a a').2, (t a a').1, (t a a').2, fun p => ⟨?_, L.Qd_eval _ _ _, L.Ln_eval _ _ _⟩⟩⟩
  · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (mem_degreeLT.2 (dv i))
  · simp [eval_finset_sum, comb, mul_comm]
end Lig

end QuantumRewinding
