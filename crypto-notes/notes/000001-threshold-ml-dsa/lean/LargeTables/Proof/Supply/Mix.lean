import LargeTables.Statement.Engine.Supply
import Mathlib.LinearAlgebra.Lagrange

/-! # The mix by a Cauchy matrix is onto -/
noncomputable section
namespace LargeTables.Proof
open Finset Function Classical Polynomial

/-- A Cauchy matrix is onto from as many columns as it has rows. -/
theorem cauchy_onto {F I J : Type} [Field F] (a : I → F) (b : J → F) (inj : Injective (Sum.elim a b)) (S : Finset I) (T : Finset J) (h : #S ≤ #T)
    (e : I → F) : ∃ z : J → F, ∀ i ∈ S, ∑ j ∈ T, (a i - b j)⁻¹ * z j = e i := by
  have ia : Set.InjOn a S := fun x _ y _ k => Sum.inl_injective (inj (a₁ := .inl x) (a₂ := .inl y) k)
  have ib : Set.InjOn b T := fun x _ y _ k => Sum.inr_injective (inj (a₁ := .inr x) (a₂ := .inr y) k)
  have ne (i j) : a i ≠ b j := fun k => Sum.inl_ne_inr (inj (a₁ := .inl i) (a₂ := .inr j) k)
  let g := Lagrange.interpolate S a fun i => e i * eval (a i) (Lagrange.nodal T b)
  have deg : g.degree < #T := (Lagrange.degree_interpolate_lt _ ia).trans_le (by exact_mod_cast h)
  refine ⟨fun j => Lagrange.nodalWeight T b j * eval (b j) g, fun i hi => ?_⟩
  have k := Lagrange.eval_interpolate_not_at_node (s := T) (v := b) (x := a i) (fun j => eval (b j) g) fun j _ => ne i j
  rw [← Lagrange.eq_interpolate ib deg, Lagrange.eval_interpolate_at_node _ ia hi, mul_comm] at k
  rw [mul_left_cancel₀ (Lagrange.eval_nodal_not_at_node fun j _ => ne i j) k]
  exact sum_congr rfl fun j _ => by ring

/-- The matrix with the identity in front is onto from the columns outside any set that is no larger than its second part. -/
theorem joined_onto {F : Type} [Field F] {R f : ℕ} (a : Fin R → F) (b : Fin f → F) (inj : Injective (Sum.elim a b)) (bad : Finset (Fin R ⊕ Fin f))
    (h : #bad ≤ f) (e : Fin R → F) : ∃ z : Fin R ⊕ Fin f → F, (∀ c ∈ bad, z c = 0) ∧ ∀ i, z (.inl i) + ∑ j, (a i - b j)⁻¹ * z (.inr j) = e i := by
  have size : #bad.toLeft ≤ #bad.toRightᶜ := by
    have := card_toLeft_add_card_toRight (u := bad)
    rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨z, hz⟩ := cauchy_onto a b inj _ _ size e
  let z' (j) := if j ∈ bad.toRightᶜ then z j else 0
  have cut (i) : ∑ j, (a i - b j)⁻¹ * z' j = ∑ j ∈ bad.toRightᶜ, (a i - b j)⁻¹ * z j := by
    simp only [z', mul_ite, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  refine ⟨Sum.elim (fun i => e i - ∑ j, (a i - b j)⁻¹ * z' j) z', ?_, fun i => by simp⟩
  rintro (i | j) hc
  · simp only [Sum.elim_inl]
    rw [cut, hz i (mem_toLeft.2 hc), sub_self]
  · simp [z', hc]

/-- A right inverse modulo p, with zero rows at the columns that are left out. -/
theorem inverse_mod {F : Type} [Field F] {p w R f : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (basis : Module.Basis (Fin w) (ZMod p) F)
    (a : Fin R → F) (b : Fin f → F) (inj : Injective (Sum.elim a b)) (bad : Finset (Fin R ⊕ Fin f)) (h : #bad ≤ f) :
    ∃ (N : (Fin R ⊕ Fin f) × Fin w → Fin R × Fin w → ℤ) (K : Fin R × Fin w → Fin R × Fin w → ℤ), (∀ c r, c.1 ∈ bad → N c r = 0) ∧
      ∀ r r', ∑ c, cauchy basis a b r c * N c r' = (if r = r' then 1 else 0) + p * K r r' := by
  choose z hz hz' using fun r' : Fin R × Fin w => joined_onto a b inj bad h (Pi.single r'.1 (basis r'.2))
  let N (c : (Fin R ⊕ Fin f) × Fin w) (r' : Fin R × Fin w) : ℤ := (basis.repr (z r' c.1) c.2).val
  have key (r r') : (p : ℤ) ∣ ∑ c, cauchy basis a b r c * N c r' - if r = r' then 1 else 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have k := congrArg (fun y => basis.repr y r.2) (hz' r' r.1)
    have split (j) : basis.repr ((a r.1 - b j)⁻¹ * z r' (.inr j)) r.2 =
        ∑ t, basis.repr ((a r.1 - b j)⁻¹ * basis t) r.2 * basis.repr (z r' (.inr j)) t := by
      conv_lhs => rw [← basis.sum_repr (z r' (.inr j))]
      simp only [mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun t _ => mul_comm _ _
    have right : basis.repr ((Pi.single r'.1 (basis r'.2) : Fin R → F) r.1) r.2 = if r = r' then 1 else 0 := by
      obtain ⟨i, t⟩ := r; obtain ⟨i', t'⟩ := r'
      by_cases e : i = i'
      · subst e; simp [Finsupp.single_apply, eq_comm]
      · simp [e]
    simp only [map_add, map_sum, Finsupp.add_apply, Finsupp.finset_sum_apply, split, right] at k
    push_cast
    rw [← k, Fintype.sum_prod_type, Fintype.sum_sum_type, ← Fintype.sum_prod_type' (fun i t => ((cauchy basis a b r (.inl i, t) : ℤ) : ZMod p) *
      (N (.inl i, t) r' : ZMod p))]
    simp [cauchy, N]
  choose K hK using key
  exact ⟨N, K, fun c r hc => by simp [N, hz r _ hc], fun r r' => by rw [← hK]; ring⟩

theorem mixOnto : MixOnto := by
  intro H F _ p w R f n _ _ basis a b W _ _ code dealer meet C' inj dinj kill size y v _ quiet _
  obtain ⟨N, K, zero, mul⟩ := inverse_mod basis a b inj {c | dealer c ∈ C'} (le_trans
    (card_le_card_of_injOn dealer (fun c hc => (mem_filter.1 hc).2) dinj.injOn) size)
  let Q (y : H → W) : Prop := y ∈ code ∧ ∀ j ∈ C', y j = 0
  have sums {ι : Type} [Fintype ι] (m : ι → ℤ) (y : ι → H → W) (h : ∀ i, Q (y i)) : Q (∑ i, m i • y i) :=
    ⟨sum_mem fun i _ => zsmul_mem (h i).1 _, fun j hj => by simp [Finset.sum_apply, (h _).2 j hj]⟩
  have all (k : ℕ) : ∀ y : Fin R × Fin w → H → W, (∀ r, Q (y r)) → (∀ r, (p : ℤ) ^ k • y r = 0) →
      ∃ x : (Fin R ⊕ Fin f) × Fin w → H → W, (∀ c, Q (x c) ∧ (dealer c.1 ∈ C' → x c = 0)) ∧ ∀ r, y r = ∑ c, cauchy basis a b r c • x c := by
    induction k with
    | zero => exact fun y _ h => ⟨0, fun c => ⟨⟨zero_mem _, fun _ _ => rfl⟩, fun _ => rfl⟩, fun r => by simpa using h r⟩
    | succ k ih =>
      intro y hy h
      obtain ⟨x, hx, e⟩ := ih (fun r => ∑ r', (-(p * K r r')) • y r') (fun r => sums _ _ hy) fun r => by
        rw [smul_sum]
        refine sum_eq_zero fun r' _ => ?_
        rw [smul_smul, show (p : ℤ) ^ k * -(p * K r r') = -K r r' * p ^ (k + 1) by ring, ← smul_smul, h, smul_zero]
      refine ⟨fun c => ∑ r', N c r' • y r' + x c, fun c => ⟨⟨add_mem (sums _ _ hy).1 (hx c).1.1, fun j hj => ?_⟩, fun hc => ?_⟩, fun r => ?_⟩
      · show (∑ r', N c r' • y r') j + x c j = 0
        rw [(sums _ _ hy).2 j hj, (hx c).1.2 j hj, add_zero]
      · simp [(hx c).2 hc, zero c _ (mem_filter.2 ⟨mem_univ _, hc⟩)]
      · simp only [smul_add, sum_add_distrib, ← e r, smul_sum, smul_smul]
        rw [sum_comm]
        simp only [← sum_smul, mul, ← sum_add_distrib, ← add_smul]
        simp
  obtain ⟨x, hx, e⟩ := all n y quiet fun r => funext fun j => by
    have := kill (y r j)
    rw [Pi.smul_apply, ← Nat.cast_pow, natCast_zsmul]; exact this
  exact ⟨x, fun c => ⟨(hx c).1, rfl, (hx c).2⟩, e⟩

end LargeTables.Proof
