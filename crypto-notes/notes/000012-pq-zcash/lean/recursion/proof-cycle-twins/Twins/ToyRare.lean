import Twins.ToySoundKeys
import Twins.BoundRows
/-! The toy meets RareRows with p = 1/|K|, eps = 4/|K|, t = 2, a = 2. -/
open Classical Polynomial
noncomputable section
namespace LazyTwins.Toy
open Sys
variable {K : Type} [Field K] [Fintype K] {a : Par K}
theorem dens_sub {E : K × K → Prop} (Z : Finset (K × K)) (h : ∀ v, E v → v ∈ Z) {x : ℝ}
    (c : (Z.card : ℝ) ≤ x * (Fintype.card K * Fintype.card K)) : dens E ≤ x := by
  have p : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  unfold dens
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos), Fintype.card_prod]; push_cast
  exact le_trans (by exact_mod_cast Finset.card_le_card fun v hv => h v (Finset.mem_filter.1 hv).2) c
theorem dens_snd {E : K × K → Prop} (Z : Finset K) (h : ∀ v, E v → v.2 ∈ Z) (c : Z.card ≤ 4) :
    dens E ≤ 4 / Fintype.card K := by
  have p : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine dens_sub (Finset.univ ×ˢ Z) (fun v e => by simpa using h v e) ?_
  rw [Finset.card_product, Finset.card_univ]; push_cast
  have : (Z.card : ℝ) ≤ 4 := by exact_mod_cast c
  field_simp; exact this
def dfc (a : Par K) (c : Cl K) : K := ∑ i, c.1 i * a.mu i - c.2
def pl (a : Par K) : List (Cl K) → K[X]
  | [] => 0
  | c :: l => C (dfc a c) + X * pl a l
omit [Fintype K] in
theorem tru_iff {X c} : (mk a X).tru c ↔ dfc a c = 0 := sub_eq_zero.symm
omit [Fintype K] in
theorem pl_eval (ρ l) : (pl a l).eval ρ = dfc a (comb ρ l) := by
  induction l with
  | nil => simp [pl, comb, dfc]
  | cons c l ih =>
    simp only [pl, comb, eval_add, eval_C, eval_mul, eval_X, ih]
    simp only [dfc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
omit [Fintype K] in
theorem pl_deg (l) : (pl a l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [pl]
  | cons c l ih =>
    refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    have := natDegree_X_le (R := K)
    simp only [List.length_cons]; omega
omit [Fintype K] in
theorem pl_zero {l} : pl a l = 0 ↔ ∀ c ∈ l, dfc a c = 0 := by
  induction l with
  | nil => simp [pl]
  | cons c l ih =>
    rw [List.forall_mem_cons, ← ih, pl]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    have h0 : dfc a c = 0 := by simpa using congrArg (eval 0) h
    exact ⟨h0, by simpa [h0] using h⟩
omit [Fintype K] in
theorem comb_tru {X ρ l} (h : ∀ c ∈ l, (mk a X).tru c) : (mk a X).tru (comb ρ l) := by
  rw [tru_iff, ← pl_eval, pl_zero.2 fun c hc => tru_iff.1 (h c hc), eval_zero]

theorem rare : (S a).RareRows id (1 / Fintype.card K) (fun _ : Bool => 4 / Fintype.card K) (fun _ => 2)
    (4 / Fintype.card K) 2 := by
  have p : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have sq : (1 / (Fintype.card K : ℝ)) ^ 2 ≤ 1 / Fintype.card K := by field_simp; exact p
  have one : ∀ (E : K × K → Prop) t, (∀ v, E v → v = t) → dens E ≤ (1 / Fintype.card K) ^ 2 := fun E t h =>
    dens_sub {t} (fun v e => by simpa using h v e) (by simp only [Finset.card_singleton]; field_simp; simp)
  refine ⟨fun g => ?_, fun x => (one _ x fun _ e => e).trans sq, fun c => one _ a.tau fun _ e => e.2, ?_, ?_, ?_, ?_, ?_,
    fun _ => ⟨by positivity, le_rfl⟩, by positivity, by omega⟩
  · refine dens_sub ({g} ×ˢ Finset.univ) (fun v e => Finset.mem_product.2 ⟨Finset.mem_singleton.2 e, Finset.mem_univ _⟩) ?_
    rw [Finset.card_product, Finset.card_univ, Finset.card_singleton]; push_cast; field_simp; rfl
  · rintro _ v ⟨⟨s, rfl⟩, -⟩
    rw [cls, parse_none fun k e => by cases e <;> simp [S, mk]]
    exact if_pos (Or.inr ⟨s, rfl⟩)
  · intro d t m x
    by_cases h : ∃ m R U w, t = [(m, (some R, U), w)]
    · obtain ⟨m, R, U, w, rfl⟩ := h
      refine dens_snd {a.mu (stOf m).1.id * x.2 (0, [false]) - R.word} ?_ (by simp)
      rintro v ⟨_, _, _, _, e, -, y⟩
      cases e; exact Finset.mem_singleton.2 y
    · exact dens_snd ∅ (fun v ⟨_, _, _, _, e, _⟩ => (h ⟨_, _, _, _, e⟩).elim) (by simp)
  · intro d t m x
    by_cases h : ∃ v, fbad a t m x v
    · obtain ⟨_, -, ks, q, rfl, l, ⟨c, hc, f⟩, -⟩ := h
      have nz : pl a ((S0 a).fcl ks ((S0 a).fh () [m])) ≠ 0 := fun z => f (tru_iff.2 (pl_zero.1 z c hc))
      refine dens_snd ((pl a ((S0 a).fcl ks ((S0 a).fh () [m]))).roots.toFinset.image (· - q)) ?_
        (Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((pl_deg _).trans l))))
      rintro v ⟨-, ks', q', e, -, -, y⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain rfl := List.map_injective_iff.2 (Option.some_injective _) e1
      cases e2
      refine Finset.mem_image.2 ⟨v.2 + q, ?_, by ring⟩
      rw [Multiset.mem_toFinset, mem_roots nz, IsRoot, pl_eval]
      exact tru_iff.1 y
    · exact dens_snd ∅ (fun v e => (h ⟨v, e⟩).elim) (by simp)
  · intro k d ps c x
    change (if _ then _ else _) = _ at x
    split_ifs at x with h
    exact h.trans (by omega)
  · intro d n m' m
    change (if _ then _ else _ : List _).length ≤ 2
    split_ifs
    · cases m <;> simp [kidsIn]
    · simp
end LazyTwins.Toy
