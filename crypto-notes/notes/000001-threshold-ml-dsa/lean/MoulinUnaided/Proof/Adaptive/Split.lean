import MoulinUnaided.Proof.Adaptive.Algebra
import Common.Ladder.Proof.Shapes
import Common.Ladder.Proof.LowPart
/-! # Uniform shares, independent draws and sharings under a change of places -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function

theorem coupled_bind_same {α β γ : Type} {Rel : β → γ → Prop} (p : PMF α) {f : α → PMF β} {f' : α → PMF γ}
    (h : ∀ a, Coupled Rel 1 0 (f a) (f' a)) : Coupled Rel 1 0 (p.bind f) (p.bind f') := by
  simpa using (Coupled.refl p).bind (f := f) (f' := f') (Rel₂ := Rel) fun a b e => by subst e; exact h a
theorem coupled_map_same {α β γ : Type} {Rel : β → γ → Prop} (p : PMF α) {f : α → β} {f' : α → γ}
    (h : ∀ a, Rel (f a) (f' a)) : Coupled Rel 1 0 (p.map f) (p.map f') :=
  ((Coupled.refl p).mono (fun a b e => by subst e; exact h a) le_rfl le_rfl).map

variable {H : Finset ℕ} {π : Equiv.Perm ℕ}
theorem perm_mem (fix : ∀ k, k ∉ H → π k = k) (j : ℕ) : π j ∈ H ↔ j ∈ H := by
  constructor
  · intro h; by_contra n; exact n (fix j n ▸ h)
  · intro h; by_contra n; exact n (by rw [π.injective (fix _ n)]; exact h)
/-- The permutation on the parties of `H`. -/
def inside (fix : ∀ k, k ∉ H → π k = k) : H ≃ H := π.subtypeEquiv fun j => (perm_mem fix j).symm
theorem sum_perm {M : Type} [AddCommMonoid M] (fix : ∀ k, k ∉ H → π k = k) (f : ℕ → M) : ∑ j ∈ H, f (π j) = ∑ j ∈ H, f j :=
  Finset.sum_equiv π (fun j => (perm_mem fix j).symm) fun _ _ => rfl

theorem split_move {G : Type} [AddCommGroup G] [Fintype G] (hne : H.Nonempty) (fix : ∀ k, k ∉ H → π k = k) (t : ℕ → G)
    {s s' : G} (e : s = s' + ∑ j ∈ H, t j) :
    (split H s').map (fun f j => if j ∈ H then f (π j) + t j else f j) = split H s := by
  let e0 : (H → G) ≃ (H → G) := ((inside fix).symm.arrowCongr (Equiv.refl G)).trans (Equiv.addRight fun i => t i)
  have ap (f : H → G) (i : H) : e0 f i = f (inside fix i) + t i := rfl
  let e1 : {f : H → G // ∑ i, f i = s'} ≃ {f : H → G // ∑ i, f i = s} := e0.subtypeEquiv fun f => by
    simp only [ap, sum_add_distrib, Equiv.sum_comp (inside fix) f, e, sum_coe_sort H t, add_left_inj]
  simp only [split, dif_pos hne, Ladder.pmf_map]
  have : Nonempty {f : H → G // ∑ i, f i = s'} := ⟨⟨Pi.single ⟨_, hne.choose_spec⟩ s', by simp⟩⟩
  have : Nonempty {f : H → G // ∑ i, f i = s} := ⟨⟨Pi.single ⟨_, hne.choose_spec⟩ s, by simp⟩⟩
  rw [← unif_map_equiv e1, PMF.map_comp, PMF.map_comp]
  congr 1
  funext f j
  by_cases c : j ∈ H
  · simp only [comp_apply, if_pos c, dif_pos c, dif_pos ((perm_mem fix j).2 c)]; rfl
  · simp only [comp_apply, if_neg c, dif_neg c]

theorem spread_move {X : Type} [Zero X] {h : ℕ} (hh : h ∈ H) (fix : ∀ k, k ∉ H → π k = k) (p : PMF X) :
    ((spread H p).bind fun u => p.map fun e j => if j ∈ H then (if j = h then e else u (π j)) else u j) = spread H p := by
  let ι : Fin #H → Fin #H := fun i => H.equivFin (inside fix (H.equivFin.symm i))
  have hι : Injective ι := (H.equivFin.symm.trans ((inside fix).trans H.equivFin)).injective
  have e : (each #H fun _ => p) = p.bind fun x => ((each #H fun _ => p).map (· ∘ ι)).map (update · (H.equivFin ⟨h, hh⟩) x) := by
    rw [Ladder.each_part p hι]; exact Ladder.each_resample (fun _ => p) _
  simp only [spread, Ladder.pmf_map]
  conv_rhs => rw [e]
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map]
  simp only [← PMF.bind_pure_comp, comp_def]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun x => congrArg _ (funext fun v => congrArg _ (funext fun j => ?_)))
  by_cases c : j ∈ H
  · rw [if_pos c, dif_pos c]
    by_cases d : j = h
    · subst d; rw [if_pos rfl, update_self]
    · rw [if_neg d, update_of_ne fun q => d (congrArg Subtype.val (H.equivFin.injective q)), dif_pos ((perm_mem fix j).2 c)]
      simp only [ι, Equiv.symm_apply_apply]; rfl
  · rw [if_neg c, dif_neg c, dif_neg c]

/-- The dithers of a batch are drawn apart from its other values. -/
theorem law_split (k : Size) : ∃ (B : Type) (base : PMF B) (mk : B → (Fin 8 → Fin 4 → Pair) → Batch),
    Batch.law k = base.bind (fun b => (dithers k).map (mk b)) ∧
      (∀ b e, (mk b e).total k.row = (mk b 0).total k.row) ∧ ∀ b e i j, ((mk b e).tries (i, j)).e = e i j := by
  refine ⟨(Fin 8 → Block × (Fin 4 → Coin × Fp)) × (Auth × (Fin 982 → F) × (Slot → (Fin 768 → Fp) × Keys AttemptRow)),
    (each 8 fun _ => unif _).bind fun v => (unif _).map (v, ·),
    fun b e => ⟨b.2.1, b.2.2.1, fun a => ⟨(b.1 a.1).1.nonce a.2, ((b.1 a.1).2 a.2).1.E, ((b.1 a.1).2 a.2).2, e a.1 a.2,
      (b.2.2.2 a).1, (b.2.2.2 a).2⟩⟩, ?_, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have e : (each 8 fun _ => (unif (Block × (Fin 4 → Coin × Fp))).bind fun u => (each 4 fun _ => k.dither).bind fun d =>
      PMF.pure (u, d)) = (each 8 fun _ => unif _).bind fun v => (dithers k).map fun d i => (v i, d i) := by
    rw [Ladder.each_bind]
    exact congrArg _ (funext fun v => Ladder.each_map 8 (fun _ => each 4 fun _ => k.dither) fun i d => (v i, d))
  simp only [Batch.law, Ladder.pmf_bind, Ladder.pmf_pure]
  rw [e]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def]
  refine congrArg _ (funext fun v => ?_)
  rw [PMF.bind_comm]
  rfl

/-- The polynomial that vanishes at more parties, as a multiple of the one that vanishes at fewer. -/
theorem vanish_more {K : Type} [_root_.Field K] {c : Committee τ} {bad bad' : ℕ → Prop} (hb : ∀ j, bad j → bad' j)
    (few : #(c.parties.filter bad') < c.T) (hT : c.T ≤ 128) : ∃ γ : Fin 127 → K, ∀ j, vanish K c bad' j = vanish K c bad j *
      (1 + ∑ e : Fin 127 with e.val + 1 + #(c.parties.filter bad) < c.T, (rank c.parties j : K) ^ (e.val + 1) * γ e) := by
  have sub : c.parties.filter bad ⊆ c.parties.filter bad' := fun j hj => mem_filter.2 ⟨(mem_filter.1 hj).1, hb j (mem_filter.1 hj).2⟩
  let D := c.parties.filter bad' \ c.parties.filter bad
  let f : Polynomial K := ∏ i ∈ D, (1 - Polynomial.C (rank c.parties i : K)⁻¹ * Polynomial.X)
  have ev (x : K) : f.eval x = ∏ i ∈ D, (1 - x / rank c.parties i) := by
    simp only [f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, div_eq_inv_mul]
  have deg : f.natDegree ≤ #D := by
    refine (Polynomial.natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have cD : #D + #(c.parties.filter bad) = #(c.parties.filter bad') := card_sdiff_add_card_eq_card sub
  have c0 : f.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, ev]; simp
  refine ⟨fun e => f.coeff (e.val + 1), fun j => ?_⟩
  rw [vanish, vanish, ← prod_sdiff sub, mul_comm, ← ev, Polynomial.eval_eq_sum_range' (n := 127 + 1) (by omega),
    sum_range_succ', c0, pow_zero, mul_one, add_comm, sum_range, sum_filter]
  congr 2
  refine sum_congr rfl fun e _ => ?_
  split_ifs with g
  · exact mul_comm ..
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
theorem sharing_more {K V : Type} [_root_.Field K] [AddCommGroup V] [Module K V] {c : Committee τ} {bad bad' : ℕ → Prop}
    (hb : ∀ j, bad j → bad' j) (few : #(c.parties.filter bad') < c.T) (hT : c.T ≤ 128) (k : V) :
    ∃ ψ₀ : Fin 127 → V, ∀ ψ j, sharing K c bad k (ψ₀ + ψ) j = sharing K c bad 0 ψ j + vanish K c bad' j • k := by
  obtain ⟨γ, hγ⟩ := vanish_more (K := K) hb few hT
  refine ⟨fun e => γ e • k, fun ψ j => ?_⟩
  rw [hγ j, sharing, sharing, mul_smul, ← smul_add]
  congr 1
  simp only [Pi.add_apply, smul_add, sum_add_distrib, add_smul, one_smul, sum_smul, mul_smul, zero_add]
  abel
end MoulinUnaided.Adaptive
