import LowDegreePcd.OracleStep
/-! The one-curve step as a Step, with its densities. -/
namespace LowDegreeOracle
open Finset Classical Module
noncomputable section
variable {K σ J N Cn α C Wit : Type*} [Field K] [Fintype K] [Fintype J] [Fintype N] [Fintype Cn]

/-- where the gate rounds sit in the transcript; all of it is f-free. role q = 0, 1: the coin after
prefix q is α, β; any other value: not a gate round. -/
structure Lay (K Cn α C Wit : Type*) [Field K] where
  name : Pre α C → Pre α C
  name_le : ∀ p, (name p).Le p
  L : ℕ
  Lam : Pre α C → List Wit
  Lam_len : ∀ p, (Lam p).length ≤ L
  role : Pre α C → ℕ
  k0 : C → Cn
  k1 : C → K
  cOf : Pre α C → Cn
  L' : ℕ → ℕ
  LamP : Pre α C → Finset (Polynomial K)
  LamP_card : ∀ p, (LamP p).card ≤ L' (role p)

/-- q is a prefix of p in role i, followed by coin ρ, naming the same witness list as p -/
def Lay.At (Y : Lay K Cn α C Wit) (p : Pre α C) (i : ℕ) (q : Pre α C) (ρ : C) : Prop :=
  (∃ m, (Pre.next q ρ m).Le p) ∧ Y.role q = i ∧ Y.name q = Y.name p

variable (Y : Lay K Cn α C Wit) (V : Submodule K (MvPolynomial σ K)) [FiniteDimensional K V]
  (f0 : J → MvPolynomial σ K) (D D' : ℕ) (hV : ∀ p ∈ V, p.totalDegree ≤ D)

section one
variable {g : Gate1 K J N Cn} (rows : Wit → Rows1 σ g)
def Lay.bad1 (F : J → MvPolynomial σ K) (q : Pre α C) (ρ : C) : Prop :=
  (Y.role q = 0 ∧ ∃ w ∈ Y.Lam (Y.name q), (rows w).bad0 F (Y.k0 ρ)) ∨
  (Y.role q = 1 ∧ ∃ w ∈ Y.Lam (Y.name q), ∃ p ∈ Y.LamP q, (rows w).bad1 F D' (Y.cOf q) p (Y.k1 ρ))

/-- the one-curve step: u = L (deg · e + 1), every row a full-width gate -/
def Lay.step1 : Step K (Dual K V) (J → K) α C Wit ((σ → K) × (J → K)) where
  tru f z := ∀ j, val (pol V f0 f j) z.1 = z.2 j
  Tr f w := (rows w).True' (pol V f0 f)
  gates w := (univ : Finset N).toList.map fun n => (pev V ((rows w).x n),
      fun y => ∀ j, True → val (f0 j) ((rows w).x n) + y j = (rows w).y n j)
  δ := 1 / (Fintype.card K : ℝ) ^ Fintype.card J
  gate_den w γ h := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact fix_den (fun _ => True) _ (by simp) _ _
  gate_tr f w t γ h := by
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
    intro j _
    rw [← pol_val]; exact t n j
  name := Y.name
  name_le := Y.name_le
  L := Y.L
  Lam := Y.Lam
  Lam_len := Y.Lam_len
  Fit z p w := ∃ q0 ρ0 q1 ρ1, Y.At p 0 q0 ρ0 ∧ Y.At p 1 q1 ρ1 ∧ Y.cOf q1 = Y.k0 ρ0 ∧
    ∃ p1 ∈ Y.LamP q1, (rows w).Fits D' (Y.k0 ρ0) p1 (Y.k1 ρ1) z.1 z.2
  u := Y.L * (D * g.e + 1)
  J q := (Y.Lam (Y.name q)).toFinset.sup fun w => qry V (rows w).γ
  J_dim q := (rank_fsup_le _ _ _ fun w _ => (rows w).rank V hV).trans
      (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (Y.Lam_len _)))
  Bad f := Y.bad1 D' rows (pol V f0 f)
  Bad_meas q f f' h ρ b := by
    have k := fun w (hw : w ∈ Y.Lam (Y.name q)) => (rows w).loc (D := D') f0
      (agr_of V (h.mono (le_sup (f := fun w => qry V (rows w).γ) (List.mem_toFinset.2 hw))))
    rcases b with ⟨r, w, m, b⟩ | ⟨r, w, m, p, mp, b⟩
    · exact .inl ⟨r, w, m, by unfold pol at b ⊢; rw [← (k w m).1]; exact b⟩
    · exact .inr ⟨r, w, m, p, mp, by unfold pol at b ⊢; rw [← (k w m).2]; exact b⟩
  sound f z p tr nb w m := by
    rintro ⟨q0, ρ0, q1, ρ1, ⟨⟨m0, l0⟩, r0, n0⟩, ⟨⟨m1, l1⟩, r1, n1⟩, c1, p1, h1, fit⟩
    exact (rows w).sound _ fit tr (fun b => nb _ _ _ l0 (.inl ⟨r0, w, n0 ▸ m, b⟩))
      (fun b => nb _ _ _ l1 (.inr ⟨r1, w, n1 ▸ m, p1, h1, c1 ▸ b⟩))

def Lay.err1 (g : Gate1 K J N Cn) (μ0 μ1 η : ℝ) : ℕ → ℝ
  | 0 => Y.L * (g.N0 * μ0 + η)
  | 1 => Y.L * Y.L' 1 * ((D' * g.e : ℕ) * μ1 + η)
  | _ => 0

omit [Fintype K] [Fintype N] in
theorem Lay.bad1_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (F : Ω → J → MvPolynomial σ K) (co : Ω → C)
    (μ0 μ1 η : ℝ) (h0 : 0 ≤ μ0) (h1 : 0 ≤ μ1) (hη : 0 ≤ η) (q : Pre α C)
    (b0 : ∀ w, cnt (fun ω => (rows w).bad0 (F ω) (Y.k0 (co ω))) ≤ (g.N0 * μ0 + η) * Fintype.card Ω)
    (b1 : ∀ w c p, cnt (fun ω => (rows w).bad1 (F ω) D' c p (Y.k1 (co ω)))
      ≤ ((D' * g.e : ℕ) * μ1 + η) * Fintype.card Ω) :
    P (fun ω => Y.bad1 D' rows (F ω) q (co ω)) ≤ Y.err1 D' g μ0 μ1 η (Y.role q) := by
  rw [P_le_iff]
  have c := Y.LamP_card q
  unfold Lay.bad1
  rcases h : Y.role q with _ | _ | n <;> rw [h] at c
  · simpa [Lay.err1, mul_assoc] using cnt_list1 _ _ _ (by positivity) _ (Y.Lam_len (Y.name q)) b0
  · simpa [Lay.err1, mul_assoc] using
      cnt_list _ _ _ _ (by positivity) _ _ (Y.Lam_len (Y.name q)) c fun w p => b1 w (Y.cOf q) p
  · simp [Lay.err1, cnt]

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (co : Ω → C) (μ0 μ1 η : ℝ)
  (hD : D ≤ D') (hf0 : ∀ j, (f0 j).totalDegree ≤ D')
  (m0 : ∀ c, P (fun ω => Y.k0 (co ω) = c) ≤ μ0) (m1 : ∀ c, P (fun ω => Y.k1 (co ω) = c) ≤ μ1)

omit [Fintype K] [Fintype N] in
include hV hD hf0 m0 m1 in
theorem Lay.den1 (f : Dual K V →ₗ[K] (J → K)) (q : Pre α C) :
    P (fun ω => Y.bad1 D' rows (pol V f0 f) q (co ω)) ≤ Y.err1 D' g μ0 μ1 0 (Y.role q) := by
  have h0 := (P_nonneg _).trans (m0 (Y.cOf q))
  have h1 := (P_nonneg _).trans (m1 0)
  have hf := pol_deg V f0 (fun p hp => (hV p hp).trans hD) hf0 f
  refine Y.bad1_le D' rows (fun _ => _) co μ0 μ1 0 h0 h1 le_rfl q (fun w => ?_) (fun w c p => ?_)
  all_goals rw [add_zero]
  · exact cnt_pull (fun ω => Y.k0 (co ω)) μ0 h0 (fun c => (P_le_iff _ _).1 (m0 c)) _ _
      ((card_le_card (filter_subset_filter _ (subset_univ _))).trans ((rows w).bad0_card _))
  · exact cnt_pull (fun ω => Y.k1 (co ω)) μ1 h1 (fun c => (P_le_iff _ _).1 (m1 c)) _ _
      ((rows w).bad1_card _ hf c p _)

end one
end
end LowDegreeOracle
#print axioms LowDegreeOracle.Lay.step1
#print axioms LowDegreeOracle.Lay.den1
