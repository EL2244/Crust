import Mathlib
/-! # The ticket's gate test (Section G): one integer sum checks all the gates of a row.
Cells are doubled (2X) so that everything lives in ℤ. -/
open Finset
namespace TicketGateCheck

abbrev F2 := ZMod 2

/-- the sign (-1)^t -/
def sg (t : F2) : ℤ := if t = 0 then 1 else -1

/-- masked table tau(u,v) = (a_p+u)(a_q+v)+a_z -/
def tau (ap aq az u v : F2) : F2 := (ap + u) * (aq + v) + az

/-- One gate: tau(d_p,d_q)+d_z = 0 iff the AND gate holds on d+a. -/
theorem table_iff (ap aq az dp dq dz : F2) :
    tau ap aq az dp dq + dz = 0 ↔ (dp + ap) * (dq + aq) = dz + az := by
  revert ap aq az dp dq dz; unfold tau; decide

/-- doubled ticket cell 2X(u,v) = b (-1)^tau(u,v) -/
def cell2 (b : ℤ) (ap aq az u v : F2) : ℤ := b * sg (tau ap aq az u v)
/-- public selector Phi: (-1)^d_z in column (d_p,d_q), 0 in the other three -/
def phi (dp dq dz u v : F2) : ℤ := if u = dp ∧ v = dq then sg dz else 0

/-- One gate's term of the row sum is b(1 - 2 viol), where viol in {0,1} marks a violated gate. -/
theorem gate_term (b : ℤ) (ap aq az dp dq dz : F2) :
    ∑ u, ∑ v, cell2 b ap aq az u v * phi dp dq dz u v
      = b * (1 - 2 * if (dp + ap) * (dq + aq) = dz + az then 0 else 1) := by
  have h : ∀ ap aq az dp dq dz : F2, ∑ u, ∑ v, sg (tau ap aq az u v) * phi dp dq dz u v
      = (1 - 2 * if (dp + ap) * (dq + aq) = dz + az then 0 else 1) := by
    unfold sg tau phi; decide
  rw [← h]; simp only [cell2, mul_sum, mul_assoc]

/-- An F2-affine form in the variables; 'k' collects public wires (mask 0). -/
structure Form (ι : Type) where
  c : ι → F2
  k : F2
variable {ι : Type} [Fintype ι]
def Form.ev (p : Form ι) (w : ι → F2) : F2 := ∑ i, p.c i * w i + p.k
def Form.mask (p : Form ι) (a : ι → F2) : F2 := ∑ i, p.c i * a i
theorem Form.ev_add (p : Form ι) (d a : ι → F2) : p.ev (d + a) = p.ev d + p.mask a := by
  simp only [Form.ev, Form.mask, Pi.add_apply, mul_add, sum_add_distrib]; ring

/-- AND gate p*q = z with free XOR (z is a form too: a variable, or 0 at the check gate). -/
structure Gate (ι : Type) where
  p : Form ι
  q : Form ι
  z : Form ι
def Gate.Holds (g : Gate ι) (w : ι → F2) : Prop := g.p.ev w * g.q.ev w = g.z.ev w
instance (g : Gate ι) (w : ι → F2) : Decidable (g.Holds w) := by unfold Gate.Holds; infer_instance

/-- 2<X_row, Phi_row>: X depends only on the masks a and b (not on d or the public constants),
Phi only on public data. -/
def rowSum {γ : Type} (s : Finset γ) (G : γ → Gate ι) (b : ℤ) (a d : ι → F2) : ℤ :=
  ∑ g ∈ s, ∑ u, ∑ v, cell2 b ((G g).p.mask a) ((G g).q.mask a) ((G g).z.mask a) u v
     * phi ((G g).p.ev d) ((G g).q.ev d) ((G g).z.ev d) u v

/-- Layout identity: the row sum is b (n - 2 viol), where n is the number of gates of the row and viol the number violated on d+a. -/
theorem rowSum_eq {γ : Type} (s : Finset γ) (G : γ → Gate ι) (b : ℤ) (a d : ι → F2) :
    rowSum s G b a d = b * (s.card - 2 * (s.filter fun g => ¬ (G g).Holds (d + a)).card) := by
  unfold rowSum
  simp only [gate_term, ← mul_sum]
  congr 1
  rw [sum_sub_distrib, ← mul_sum, card_filter]
  push_cast
  simp only [sum_const, nsmul_eq_mul, mul_one]
  congr 2
  refine sum_congr rfl fun g _ => ?_
  simp only [Gate.Holds, Form.ev_add]
  split_ifs <;> simp_all

/-- Last step of Theorem 6, over the integers: with the constant term -b n of the U part (n gates in the row), b nonzero,
the integer -b n + rowSum is 0 iff all gates of the row hold on d+a. -/
theorem one_sum_iff {γ : Type} (s : Finset γ) (G : γ → Gate ι) (b : ℤ) (hb : b ≠ 0)
    (a d : ι → F2) :
    -b * s.card + rowSum s G b a d = 0 ↔ ∀ g ∈ s, (G g).Holds (d + a) := by
  rw [rowSum_eq]
  have : -b * (s.card : ℤ) + b * (s.card - 2 * ((s.filter fun g => ¬ (G g).Holds (d + a)).card : ℤ))
      = -2 * b * (s.filter fun g => ¬ (G g).Holds (d + a)).card := by ring
  rw [this]
  simp [hb, filter_eq_empty_iff]

/-- The sign clause of the ticket is needed. With the opposite sign (constant term +b n in place of -b n)
the test passes iff ALL gates of the row are false. -/
theorem opposite_sign_iff {γ : Type} (s : Finset γ) (G : γ → Gate ι) (b : ℤ) (hb : b ≠ 0)
    (a d : ι → F2) :
    b * s.card + rowSum s G b a d = 0 ↔ ∀ g ∈ s, ¬ (G g).Holds (d + a) := by
  rw [rowSum_eq]
  have : b * (s.card : ℤ) + b * (s.card - 2 * ((s.filter fun g => ¬ (G g).Holds (d + a)).card : ℤ))
      = 2 * b * (s.card - (s.filter fun g => ¬ (G g).Holds (d + a)).card) := by ring
  rw [this, ← card_filter_eq_iff]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · omega
    · omega
  · intro h; rw [h]; simp

/-- The chain e_1 = o_1, e_(j+1) = e_j + o_(j+1) + e_j o_(j+1) and the check gate e (1 + f) = 0, on unmasked values
and counted from 0: the gate holds exactly when the flag is set or all tests vanish. -/
theorem check_gate_iff (n : ℕ) (e o : ℕ → F2) (f : F2) (h0 : e 0 = o 0)
    (hstep : ∀ j < n, e (j + 1) = e j + o (j + 1) + e j * o (j + 1)) :
    e n * (1 + f) = 0 ↔ f = 1 ∨ ∀ j ≤ n, o j = 0 := by
  have key : e n = 0 ↔ ∀ j ≤ n, o j = 0 := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h : ∀ x y : F2, x + y + x * y = 0 ↔ x = 0 ∧ y = 0 := by decide
      rw [hstep n (Nat.lt_succ_self n), h, ih fun j hj => hstep j (by omega)]
      refine ⟨fun ⟨a, b⟩ j hj => ?_, fun a => ⟨fun j hj => a j (by omega), a _ le_rfl⟩⟩
      rcases hj.eq_or_lt with rfl | hj
      exacts [b, a j (by omega)]
  rw [← key]
  generalize e n = x
  revert x f; decide

/-! ## Ring layout: R = Z[x]/(x^D+1), ct, s(Phi) = -x^D Phi(1/x) -/
section ring
variable {R : Type} [CommRing R] {D : ℕ} (x : R) (ct : R →+ ℤ)
def pol (f : Fin D → ℤ) : R := ∑ i, f i • x ^ (i : ℕ)
def conj (g : Fin D → ℤ) : R := -∑ j, g j • x ^ (D - j)

/-- conj is the conjugation x ↦ 1/x on monomials. -/
theorem conj_mono (hx : x ^ D = -1) (j : Fin D) : x ^ (j : ℕ) * -x ^ (D - j) = 1 := by
  rw [mul_neg, ← pow_add, Nat.add_sub_cancel' j.2.le, hx, neg_neg]

/-- ct(f s(g)) = <f,g>. -/
theorem ct_inner (hx : x ^ D = -1) (hct : ∀ i < D, ct (x ^ i) = if i = 0 then 1 else 0)
    (f g : Fin D → ℤ) : ct (pol x f * conj x g) = ∑ i, f i * g i := by
  have key : ∀ i j : Fin D, ct (x ^ (i : ℕ) * x ^ (D - j)) = if i = j then -1 else 0 := by
    intro i j
    have hi := i.2
    have hj := j.2
    rw [← pow_add]
    by_cases h : (j : ℕ) ≤ i
    · have : (i : ℕ) + (D - j) = D + (i - j) := by omega
      rw [this, pow_add, hx, neg_one_mul, map_neg, hct _ (by omega)]
      by_cases h2 : i = j
      · simp [h2]
      · have : (i : ℕ) - j ≠ 0 := fun h3 => h2 (Fin.ext (by omega))
        simp [h2, this]
    · rw [hct _ (by omega)]
      have h2 : i ≠ j := fun h3 => h (by rw [h3])
      have : (i : ℕ) + (D - j) ≠ 0 := by omega
      simp only [h2, this, ite_false]
  simp only [pol, conj, mul_neg, sum_mul_sum, map_neg, map_sum, smul_mul_smul_comm, map_zsmul, key]
  simp

variable {τ : Type} [Fintype τ] [DecidableEq τ]
/-- 2 P_ii = Σ_k 2 X_ik conj(Φ_ik). Gates sit at (group t, coefficient c) ∈ s, the columns are k = (t, u, v),
and unused cells are 0. -/
def diag (s : Finset (τ × Fin D)) (G : τ × Fin D → Gate ι) (b : ℤ) (a d : ι → F2) : R :=
  ∑ t, ∑ u, ∑ v,
    pol x (fun c => if (t, c) ∈ s then
        cell2 b ((G (t, c)).p.mask a) ((G (t, c)).q.mask a) ((G (t, c)).z.mask a) u v else 0)
    * conj x (fun c => if (t, c) ∈ s then
        phi ((G (t, c)).p.ev d) ((G (t, c)).q.ev d) ((G (t, c)).z.ev d) u v else 0)

/-- Lemma 9(a), doubled: ct(2 P_ii) = b (n_i - 2 viol_i). -/
theorem ct_diag (hx : x ^ D = -1) (hct : ∀ i < D, ct (x ^ i) = if i = 0 then 1 else 0)
    (s : Finset (τ × Fin D)) (G : τ × Fin D → Gate ι) (b : ℤ) (a d : ι → F2) :
    ct (diag x s G b a d) = b * (s.card - 2 * (s.filter fun g => ¬ (G g).Holds (d + a)).card) := by
  rw [← rowSum_eq]
  simp only [diag, map_sum, ct_inner x ct hx hct]
  have : rowSum s G b a d = ∑ t, ∑ c, if (t, c) ∈ s then ∑ u, ∑ v,
      cell2 b ((G (t, c)).p.mask a) ((G (t, c)).q.mask a) ((G (t, c)).z.mask a) u v *
      phi ((G (t, c)).p.ev d) ((G (t, c)).q.ev d) ((G (t, c)).z.ev d) u v else 0 := by
    rw [← Fintype.sum_prod_type', sum_ite_mem, univ_inter]; rfl
  rw [this]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- The last step of Theorem 6, once the kernel vectors are zero: with U2 = 2 U_ii and ct(U2) = -b n_i,
ct(2 Z_ii) = ct(U2 + 2 P_ii) is 0 exactly when all gates of the row hold on d + a. -/
theorem ring_row_iff (hx : x ^ D = -1) (hct : ∀ i < D, ct (x ^ i) = if i = 0 then 1 else 0)
    (s : Finset (τ × Fin D)) (G : τ × Fin D → Gate ι)
    (b : ℤ) (hb : b ≠ 0) (a d : ι → F2) (U2 : R) (hU : ct U2 = -b * s.card) :
    ct (U2 + diag x s G b a d) = 0 ↔ ∀ g ∈ s, (G g).Holds (d + a) := by
  rw [← one_sum_iff s G b hb a d, map_add, hU, ct_diag x ct hx hct, rowSum_eq]

open Polynomial in
/-- the hypotheses on (R, x, ct) hold in Z[x]/(x^D+1), every D ≥ 1. -/
theorem ring_exists (D : ℕ) (hD : 0 < D) :
    ∃ ct : AdjoinRoot (X ^ D + 1 : ℤ[X]) →+ ℤ, (AdjoinRoot.root (X ^ D + 1 : ℤ[X])) ^ D = -1 ∧
      ∀ i < D, ct (AdjoinRoot.root _ ^ i) = if i = 0 then 1 else 0 := by
  have hm : (X ^ D + 1 : ℤ[X]).Monic := by simpa using monic_X_pow_add_C (1:ℤ) hD.ne'
  have hdeg : (X ^ D + 1 : ℤ[X]).degree = D := by simpa using degree_X_pow_add_C hD (1:ℤ)
  refine ⟨((lcoeff ℤ 0).comp (AdjoinRoot.modByMonicHom hm)).toAddMonoidHom, ?_, fun i hi => ?_⟩
  · have := AdjoinRoot.mk_self (f := (X ^ D + 1 : ℤ[X]))
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at this
    exact eq_neg_of_add_eq_zero_left this
  · rw [← AdjoinRoot.mk_X, ← map_pow]
    show ((AdjoinRoot.modByMonicHom hm) (AdjoinRoot.mk _ (X ^ i))).coeff 0 = _
    rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hm).2
      (by rw [hdeg, degree_X_pow]; exact_mod_cast hi), coeff_X_pow]
    simp [eq_comm]
end ring

/-! ## Non-vacuity: gates w0*w1 = w2 and (w2+1)*w0 = w3 -/
def var (i : Fin 4) (k : F2) : Form (Fin 4) := ⟨fun j => if j = i then 1 else 0, k⟩
def exG : Fin 2 → Gate (Fin 4) := ![⟨var 0 0, var 1 0, var 2 0⟩, ⟨var 2 1, var 0 0, var 3 0⟩]
example : -(-1) * ((univ : Finset (Fin 2)).card : ℤ) + rowSum univ exG (-1) ![1,0,1,1] ![0,1,0,1] = 0 := by decide
example : -(-1) * ((univ : Finset (Fin 2)).card : ℤ) + rowSum univ exG (-1) ![1,0,1,1] ![0,1,0,0] = 2 := by decide
example : (-1) * ((univ : Finset (Fin 2)).card : ℤ) + rowSum univ exG (-1) ![1,0,1,1] ![0,1,1,1] = 0 := by decide

#print axioms table_iff
#print axioms rowSum_eq
#print axioms one_sum_iff
#print axioms opposite_sign_iff
#print axioms check_gate_iff
#print axioms ct_diag
#print axioms ring_row_iff
#print axioms ring_exists
end TicketGateCheck
