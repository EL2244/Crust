import EscrowLeaves.BasisBatching
open Polynomial Finset
namespace BinaryTwoChallenge

/-- Parameters of the IOP. B = bit field, K = symbols, F = point field.
ι = all K-rows (lanes, masks, quotient rows, disclosed rows), Λ = lanes. -/
structure IOP (B K F σ α ι Λ : Type) [Field B] [Field K] [Field F] [Algebra B K] [Algebra B F] where
  β : Module.Basis σ B K
  ε : Module.Basis α B F
  (k0 k P Ng : ℕ)
  lane : Λ → ι
  h : Λ → K
  Z : K[X]
  Lam : ι → K[X]
  Qc : ι → K[X]
  /-- the gates, in a lane's wires and in its public values -/
  Φ : Fin k0 → MvPolynomial ((Fin k0 × σ) ⊕ ℕ) K
  Gm : ℕ → ι → ℕ → K
  xr : ℕ → K
  disc : ι → Prop
  /-- public wires: lane l reads its public value j as pw_j(h_l). They carry the lane constants and the disclosed array. -/
  pw : ℕ → K[X]

variable {B K F E σ α ι Λ : Type} [Field B] [Field K] [Field F] [Field E] [Algebra B K]
  [Algebra B F] [Algebra K F] [IsScalarTower B K F] [Algebra K E]
  [Fintype σ] [Fintype α] [Fintype ι]

/-- second message -/
structure Msg (K F E σ ι : Type) [Field K] [Field E] where
  w : ℕ → σ → F
  q : ℕ → F
  g : E[X]
  v : ι → K[X]

namespace IOP
variable (I : IOP B K F σ α ι Λ)

structure Shape (dW dQ m : ℕ) : Prop where
  hk : I.k0 ≤ I.k
  hP : 0 < I.P
  hZ : ∀ l, I.Z.eval (I.h l) = 0
  hone : ∀ l, (I.Lam (I.lane l)).eval (I.h l) = 1
  hzero : ∀ l i, i ≠ I.lane l → (I.Lam i).eval (I.h l) = 0
  dZ : I.Z.natDegree ≤ m
  dLam : ∀ i, (I.Lam i).natDegree ≤ dW
  dQc : ∀ i, (I.Qc i).natDegree ≤ dQ
  dΦ : ∀ p, (I.Φ p).totalDegree ≤ 2
  dPw : ∀ j, (I.pw j).natDegree ≤ dW

noncomputable def bit (s : K) (u : σ) : K := algebraMap B K (I.β.repr s u)
/-- the relation: gates on every lane, glue on the first P symbols of all rows -/
def Gates (s : ι → ℕ → K) : Prop :=
  ∀ l p, MvPolynomial.aeval (Sum.elim (fun v : Fin I.k0 × σ => I.bit (s (I.lane l) v.1) v.2)
    fun j => (I.pw j).eval (I.h l)) (I.Φ p) = 0
def Glue (s : ι → ℕ → K) : Prop :=
  ∀ ρ < I.Ng, ∑ i, ∑ p ∈ range I.P, I.Gm ρ i p * s i p = I.xr ρ
noncomputable def W (s : ι → ℕ → K) (p : ℕ) (u : σ) : K[X] := ∑ i, C (I.bit (s i p) u) * I.Lam i
noncomputable def Q (s : ι → ℕ → K) (p : ℕ) : K[X] := ∑ i, C (s i p) * I.Qc i
noncomputable def gatePoly (s : ι → ℕ → K) (p : Fin I.k0) : K[X] :=
  MvPolynomial.aeval (Sum.elim (fun v : Fin I.k0 × σ => I.W s v.1 v.2) I.pw) (I.Φ p) - I.Z * I.Q s p
noncomputable def gw (θ : E) (i : ι) (p : ℕ) : E :=
  ∑ ρ ∈ range I.Ng, θ ^ (ρ + 1) * algebraMap K E (I.Gm ρ i p)
noncomputable def mu (θ : E) (i : ι) : E[X] := ∑ p ∈ range I.P, monomial (I.P - 1 - p) (I.gw θ i p)
noncomputable def y (θ : E) : E := ∑ ρ ∈ range I.Ng, θ ^ (ρ + 1) * algebraMap K E (I.xr ρ)
/-- the verifier's q-hat: computed below k0, read from the message above -/
noncomputable def qhat (r : F) (m : Msg K F E σ ι) (p : ℕ) : F :=
  if hp : p < I.k0 then
    MvPolynomial.aeval (Sum.elim (fun v : Fin I.k0 × σ => m.w v.1 v.2) fun j => aeval r (I.pw j)) (I.Φ ⟨p, hp⟩)
      / aeval r I.Z
  else m.q p
noncomputable def u0 (θ : E) (U : ι → K → K) (x : K) : E :=
  ∑ i, (I.mu θ i).eval (algebraMap K E x) * algebraMap K E (U i x)
/-- right side of the row-combination check for row coefficients c, cM -/
noncomputable def comb (θ : E) (c : ι → E) (cM : E) (U : ι → K → K) (UM : K → E) (x : K) : E :=
  I.u0 θ U x + ∑ i, c i * algebraMap K E (x ^ I.P * U i x) + cM * UM x

def msgFormOK (θ : E) (m : Msg K F E σ ι) : Prop :=
  m.g.natDegree < I.k + I.P ∧ (∀ i, I.disc i → (m.v i).natDegree < I.P) ∧ m.g.coeff (I.P - 1) = I.y θ
def wireCheck (r : F) (m : Msg K F E σ ι) (U : ι → K → K) (x : K) : Prop :=
  ∀ a, ∑ p ∈ range I.k, x ^ p * ∑ u, I.β u * algebraMap B K (I.ε.repr (m.w p u) a)
    = ∑ i, algebraMap B K (I.ε.repr (aeval r (I.Lam i)) a) * U i x
def quotientCheck (r : F) (m : Msg K F E σ ι) (U : ι → K → K) (x : K) : Prop :=
  ∑ p ∈ range I.k, algebraMap K F x ^ p * I.qhat r m p = ∑ i, aeval r (I.Qc i) * algebraMap K F (U i x)
def Checks (r : F) (θ : E) (c : ι → E) (cM : E) (m : Msg K F E σ ι) (U : ι → K → K) (UM : K → E)
    (x : K) : Prop :=
  I.wireCheck r m U x ∧ I.quotientCheck r m U x ∧ m.g.eval (algebraMap K E x) = I.comb θ c cM U UM x ∧
    ∀ i, I.disc i → U i x = (m.v i).eval x

def Agr (U : ι → K → K) (UM : K → E) (T : (ι → K[X]) × E[X]) (x : K) : Prop :=
  (∀ i, (T.1 i).eval x = x ^ I.P * U i x) ∧ T.2.eval (algebraMap K E x) = UM x
/-- the list: pairs of degree < k+P that agree with (U, UM) on at least A points of Dm -/
def InList (Dm : Finset K) (A : ℕ) (U : ι → K → K) (UM : K → E) (T : (ι → K[X]) × E[X]) : Prop :=
  (∀ i, (T.1 i).natDegree < I.k + I.P) ∧ T.2.natDegree < I.k + I.P ∧
    ∃ S ⊆ Dm, A ≤ S.card ∧ ∀ x ∈ S, I.Agr U UM T x
/-- symbols of T: coefficients 0,1,.. of the Laurent polynomial p_i / X^P -/
noncomputable def sym (T : (ι → K[X]) × E[X]) (i : ι) (p : ℕ) : K := (T.1 i).coeff (I.P + p)

/-- u agrees on S with a polynomial of degree < D -/
def Low (D : ℕ) (S : Finset K) (u : K → E) : Prop :=
  ∃ f : E[X], f.natDegree < D ∧ ∀ x ∈ S, f.eval (algebraMap K E x) = u x
/-- conclusion of mutual correlated agreement at (θ, c, cM) -/
def MCAok (Dm : Finset K) (A : ℕ) (U : ι → K → K) (UM : K → E) (θ : E) (c : ι → E) (cM : E) : Prop :=
  ∀ S ⊆ Dm, A ≤ S.card → Low (I.k + I.P) S (I.comb θ c cM U UM) →
    Low (I.k + I.P) S (I.u0 θ U) ∧
    (∀ i, Low (I.k + I.P) S fun x => algebraMap K E (x ^ I.P * U i x)) ∧ Low (I.k + I.P) S UM

/-- Psi_T as a polynomial in theta -/
noncomputable def Psi (T : (ι → K[X]) × E[X]) (c : ι → E) (cM : E) : E[X] :=
  ∑ ρ ∈ range I.Ng, monomial (ρ + 1)
    (algebraMap K E (∑ i, ∑ p ∈ range I.P, I.Gm ρ i p * I.sym T i p - I.xr ρ))
  + C (∑ i, c i * algebraMap K E ((T.1 i).coeff (I.P - 1)) + cM * T.2.coeff (I.P - 1))

omit [Fintype α] [Fintype σ] in
theorem aeval_W (s : ι → ℕ → K) (r : F) (p : ℕ) (u : σ) :
    aeval r (I.W s p u) = ∑ i, I.β.repr (s i p) u • aeval r (I.Lam i) := by
  simp [W, bit, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

omit [Algebra K F] [IsScalarTower B K F] [Fintype α] in
/-- the wire check read coefficientwise is the same as w-hat = W(r) -/
theorem wireCheck_iff (s : ι → K) (lam : ι → F) (w : σ → F) :
    (∀ a, ∑ u, I.β u * algebraMap B K (I.ε.repr (w u) a)
      = ∑ i, algebraMap B K (I.ε.repr (lam i) a) * s i) ↔
    ∀ u, w u = ∑ i, I.β.repr (s i) u • lam i := by
  classical
  have e1 : ∀ a u, I.β.repr (∑ u, I.β u * algebraMap B K (I.ε.repr (w u) a)) u = I.ε.repr (w u) a := by
    intro a u
    simp [mul_comm (I.β _), ← Algebra.smul_def, Finsupp.single_apply]
  have e2 : ∀ a u, I.β.repr (∑ i, algebraMap B K (I.ε.repr (lam i) a) * s i) u
      = I.ε.repr (∑ i, I.β.repr (s i) u • lam i) a := by
    intro a u
    simp only [← Algebra.smul_def]
    simp [mul_comm]
  constructor
  · intro h u
    refine I.ε.ext_elem fun a => ?_
    rw [← e1, ← e2, h a]
  · intro h a
    refine I.β.ext_elem fun u => ?_
    rw [e1, e2, h u]

omit [Algebra K F] [IsScalarTower B K F] [Fintype σ] [Fintype α] [Fintype ι] in
theorem mu_deg (hP : 0 < I.P) (θ : E) (i : ι) : (I.mu θ i).natDegree < I.P :=
  nd_sum _ _ _ hP fun p _ => (natDegree_monomial_le _).trans_lt (by omega)

omit [Algebra K F] [IsScalarTower B K F] [Fintype σ] [Fintype α] [Fintype ι] in
theorem mu_coeff (θ : E) (i : ι) (f : E[X]) (a : ℕ) :
    (I.mu θ i * f).coeff (I.P - 1 + a) = ∑ p ∈ range I.P, I.gw θ i p * f.coeff (a + p) := by
  rw [mu, sum_mul, finsetSum_coeff]
  refine sum_congr rfl fun p hp => ?_
  have := mem_range.1 hp
  have e : I.P - 1 + a = (a + p) + (I.P - 1 - p) := by omega
  rw [e, coeff_monomial_mul]

omit [Algebra K F] [IsScalarTower B K F] [Fintype σ] [Fintype α] in
theorem glue_sum (θ : E) (s : ι → ℕ → K) :
    ∑ i, ∑ p ∈ range I.P, I.gw θ i p * algebraMap K E (s i p) - I.y θ
    = ∑ ρ ∈ range I.Ng, algebraMap K E (∑ i, ∑ p ∈ range I.P, I.Gm ρ i p * s i p - I.xr ρ) * θ ^ (ρ + 1) := by
  simp only [gw, y, map_sub, map_sum, map_mul, sub_mul, sum_sub_distrib, sum_mul]
  congr 1
  · symm
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun p _ => sum_congr rfl fun ρ _ => by ring
  · exact sum_congr rfl fun ρ _ => by ring

omit [Fintype α] in
/-- Deterministic core of the soundness theorem with disclosed rows. -/
theorem core (hk : I.k0 ≤ I.k) (hP : 0 < I.P) (Dm : Finset K) (A : ℕ) (hA : I.k + 2 * I.P ≤ A)
    (U : ι → K → K) (UM : K → E) (r : F) (hr : aeval r I.Z ≠ 0) (θ : E) (c : ι → E) (cM : E)
    (hM : I.MCAok Dm A U UM θ c cM) (m : Msg K F E σ ι) (h0 : I.msgFormOK θ m)
    (S : Finset K) (hS : S ⊆ Dm) (hSA : A ≤ S.card) (hc : ∀ x ∈ S, I.Checks r θ c cM m U UM x) :
    ∃ T, (I.InList Dm A U UM T ∧ ∀ x ∈ S, I.Agr U UM T x) ∧ (∀ p < I.k, ∀ u, m.w p u = aeval r (I.W (I.sym T) p u)) ∧
      (∀ i, I.disc i → T.1 i = X ^ I.P * m.v i) ∧
      (∀ p, aeval r (I.gatePoly (I.sym T) p) = 0) ∧ (I.Psi T c cM).eval θ = 0 := by
  obtain ⟨⟨p0, hp0, ep0⟩, hi, ⟨M, hMd, eM⟩⟩ := hM S hS hSA ⟨m.g, h0.1, fun x hx => (hc x hx).2.2.1⟩
  have hi' : ∀ i, ∃ p : K[X], p.natDegree < I.k + I.P ∧ ∀ x ∈ S, p.eval x = x ^ I.P * U i x := by
    intro i
    obtain ⟨f, hf, ef⟩ := hi i
    obtain ⟨p, _, h2, h3⟩ := descend (algebraMap K E) S f _ (by omega) ef
    exact ⟨p, by omega, h3⟩
  choose p hp ep using hi'
  have hw : ∀ q < I.k, ∀ u, m.w q u = aeval r (I.W (I.sym (p, M)) q u) := by
    intro q hq
    simp only [aeval_W]
    rw [← wireCheck_iff]
    intro a
    exact coef (RingHom.id K) S I.k I.P (by omega) _ _ p U hp ep (fun x hx => (hc x hx).1 a) q hq
  have hq : ∀ q < I.k, I.qhat r m q = aeval r (I.Q (I.sym (p, M)) q) := by
    intro q hq
    rw [coef (algebraMap K F) S I.k I.P (by omega) _ _ p U hp ep (fun x hx => (hc x hx).2.1) q hq]
    simp [Q, sym, mul_comm]
  refine ⟨(p, M), ⟨⟨hp, hMd, S, hS, hSA, fun x hx => ⟨fun i => ep i x hx, eM x hx⟩⟩,
    fun x hx => ⟨fun i => ep i x hx, eM x hx⟩⟩, hw, ?_, ?_, ?_⟩
  · intro i hd
    refine eq_on (RingHom.id K) S _ _ (by have := hp i; simp only; omega) ?_ ?_
    · have := h0.2.1 i hd
      have h2 : (X ^ I.P * m.v i).natDegree ≤ _ := natDegree_mul_le
      rw [natDegree_X_pow] at h2; omega
    · intro x hx
      simp [ep i x hx, (hc x hx).2.2.2 i hd]
  · intro q
    have := hq q (by omega)
    rw [qhat, dite_eq_left q.2, div_eq_iff hr] at this
    have e : (fun i => aeval r (Sum.elim (fun v : Fin I.k0 × σ => I.W (I.sym (p, M)) v.1 v.2) I.pw i))
        = Sum.elim (fun v : Fin I.k0 × σ => m.w v.1 v.2) fun j => aeval r (I.pw j) :=
      funext fun i => i.casesOn (fun v => (hw v.1 (by omega) v.2).symm) fun _ => rfl
    rw [gatePoly, map_sub, map_mul, MvPolynomial.comp_aeval_apply, mul_comm, ← this,
      sub_eq_zero, e]
  · have dmap : ∀ i, ((p i).map (algebraMap K E)).natDegree < I.k + I.P :=
      fun i => natDegree_map_le.trans_lt (hp i)
    have g1 : m.g = p0 + ∑ i, C (c i) * (p i).map (algebraMap K E) + C cM * M := by
      refine eq_on (algebraMap K E) S _ _ (by have := h0.1; omega) ?_ ?_
      · have a1 := nd_sum univ (fun i => C (c i) * (p i).map (algebraMap K E)) (I.k + I.P) (by omega)
          fun i _ => (natDegree_C_mul_le _ _).trans_lt (dmap i)
        have a2 := natDegree_C_mul_le cM M
        refine (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
          <;> omega
      · intro x hx
        rw [(hc x hx).2.2.1]
        simp [comb, eval_finsetSum, ep0 x hx, eM x hx, ep _ x hx, eval_map_algebraMap,
          aeval_algebraMap_apply]
    have g2 : p0 * X ^ I.P = ∑ i, I.mu θ i * (p i).map (algebraMap K E) := by
      refine eq_on (algebraMap K E) S _ _ ?_ ?_ ?_
      · have h2 : (p0 * X ^ I.P).natDegree ≤ _ := natDegree_mul_le
        rw [natDegree_X_pow] at h2; omega
      · refine nd_sum _ _ _ (by omega) fun i _ => natDegree_mul_le.trans_lt ?_
        have := I.mu_deg hP θ i; have := dmap i; omega
      · intro x hx
        simp only [eval_mul, eval_pow, eval_X, ep0 x hx, u0, eval_finsetSum, eval_map_algebraMap,
          aeval_algebraMap_apply, coe_aeval_eq_eval, ep _ x hx, sum_mul, map_mul, map_pow]
        exact sum_congr rfl fun i _ => by ring
    have g3 : p0.coeff (I.P - 1) = ∑ i, ∑ q ∈ range I.P, I.gw θ i q * algebraMap K E (I.sym (p, M) i q) := by
      rw [← coeff_mul_X_pow p0 I.P, g2, finsetSum_coeff]
      simp [mu_coeff, sym]
    have g4 := h0.2.2
    rw [g1] at g4
    simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_map] at g4
    simp only [Psi, eval_add, eval_finsetSum, eval_monomial, eval_C]
    rw [← glue_sum, ← g3, ← g4]; ring

end IOP
end BinaryTwoChallenge
#print axioms BinaryTwoChallenge.IOP.core
