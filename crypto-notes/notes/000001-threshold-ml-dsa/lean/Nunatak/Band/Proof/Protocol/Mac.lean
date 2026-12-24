import Nunatak.Band.Proof.Protocol.DeferKey
/-! # A false opening rarely passes

Under the redraw of `P*`'s key, a recorded false opening passes its check with chance at most the count of blocks over
the size of the field: the check is a nonzero polynomial of that degree in the uniform `Δ`. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open scoped BigOperators ENNReal

variable {M : Mac}

theorem tagPoly_eval (e η : Eta × Omega) (C0 : M.F) (x : M.F) :
    (∑ j : Fin M.blocks, Polynomial.C (M.encode e j - M.encode η j) * Polynomial.X ^ (j.val + 1) +
      Polynomial.C C0).eval x = tagPoly M e x - tagPoly M η x + C0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, tagPoly, sub_mul, Finset.sum_sub_distrib]

/-- A tag on a false opening passes for a uniform `Δ` with chance at most the count of blocks over the size of the
field. -/
theorem mean_tag_le {e η : Eta × Omega} (h : e ≠ η) (C0 : M.F) :
    mean (unif M.F) (fun x => ind (tagPoly M e x - tagPoly M η x + C0 = 0)) ≤ M.blocks / Fintype.card M.F := by
  set Q : Polynomial M.F := ∑ j : Fin M.blocks, Polynomial.C (M.encode e j - M.encode η j) * Polynomial.X ^ (j.val + 1) +
    Polynomial.C C0 with hQ
  obtain ⟨j0, hj0⟩ : ∃ j0, M.encode e j0 ≠ M.encode η j0 := by
    by_contra hc
    exact h (M.inj (funext fun j => by by_contra hne; exact hc ⟨j, hne⟩))
  have hcoeff : Q.coeff (j0.val + 1) = M.encode e j0 - M.encode η j0 := by
    simp only [hQ, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      Nat.succ_ne_zero, if_false, add_zero]
    rw [Finset.sum_eq_single j0]
    · simp
    · intro b _ hb
      rw [if_neg]; intro e'; exact hb (Fin.ext (by omega))
    · simp
  have hQ0 : Q ≠ 0 := fun h0 => by
    have := hcoeff; rw [h0, Polynomial.coeff_zero] at this; exact hj0 (sub_eq_zero.1 this.symm)
  have hdeg : Q.natDegree ≤ M.blocks := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hS : {x : M.F | tagPoly M e x - tagPoly M η x + C0 = 0}.encard ≤ M.blocks := by
    have hsub : {x : M.F | tagPoly M e x - tagPoly M η x + C0 = 0} ⊆ (Q.roots.toFinset : Set M.F) := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def, hQ, tagPoly_eval]
      exact hx
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hdeg)
  exact mean_unif_set _ _ hS

/-- The law of one entry of independent draws is that entry's law. -/
theorem mean_listDraw_getD {α : Type} (ps : List (PMF α)) (j : ℕ) (hj : j < ps.length) (d : α) (G : α → ℝ≥0∞) :
    mean (listDraw ps) (fun l => G (l.getD j d)) = mean ps[j] G := by
  induction ps generalizing j with
  | nil => simp at hj
  | cons p ps ih =>
    simp only [listDraw, mean_bind, mean_map]
    cases j with
    | zero => simp [mean_const]
    | succ j =>
      simp only [List.getD_cons_succ, List.getElem_cons_succ]
      rw [← ih j (by simpa using hj)]
      exact mean_const _ _

/-- A record that the chance applies to: its attempt exists, its signer is `P*`'s and its opening is false. -/
def RecOK (c : Corruption) (st : State M) (r : Rec M) : Prop :=
  ∃ t, st.attempts[r.j]? = some t ∧ starSigner c t.roles = some r.k ∧ r.v ≠ t.own r.k

theorem mean_redraw_rec (c : Corruption) (u : State M × Extra M) (r : Rec M) (h : RecOK c u.1 r) :
    mean (redraw (keyKernel c) u) (fun v => ind (r.Passes v.1)) ≤ M.blocks / Fintype.card M.F := by
  obtain ⟨t, ht, hb, hv⟩ := h
  have hj : r.j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  simp only [redraw, mean_map]
  have hp : ∀ fs : List (AttemptRec M → AttemptRec M), ind (r.Passes (mapAt (fnOf fs) u.1)) =
      ind (r.τ = M.tag ((fs.getD r.j id t).key r.k) r.v) := by
    intro fs
    refine ind_congr ?_
    simp only [Rec.Passes, mapAt_get, ht, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', fnOf]
  simp only [hp]
  rw [mean_listDraw_getD (u.1.attempts.map (keyKernel c)) r.j (by simpa using hj) id
    (fun g => ind (r.τ = M.tag ((g t).key r.k) r.v))]
  simp only [List.getElem_map]
  rw [show u.1.attempts[r.j] = t from (List.getElem?_eq_some_iff.1 ht).2]
  simp only [keyKernel, hb, mean_map]
  simp only [starSigner_spec hb, if_true]
  have he : ∀ Δ, ind (r.τ = M.tag (keyFor M (M.tag (t.key r.k) (t.own r.k)) (t.own r.k) Δ) r.v) =
      ind (tagPoly M r.v Δ - tagPoly M (t.own r.k) Δ + (M.tag (t.key r.k) (t.own r.k) - r.τ) = 0) := by
    intro Δ
    refine ind_congr ?_
    simp only [tag_eq, keyFor]
    constructor <;> intro h0 <;> linear_combination (-1 : M.F) * h0
  simp only [he]
  exact mean_tag_le hv _

/-- **The chance that some recorded false opening passes**, under the redraw. -/
theorem mean_redraw_records (c : Corruption) (u : State M × Extra M) (h : ∀ r ∈ u.2.records, RecOK c u.1 r) :
    mean (redraw (keyKernel c) u) (fun v => ind (∃ r ∈ v.2.records, r.Passes v.1)) ≤
      u.2.records.length * (M.blocks / Fintype.card M.F) := by
  have e : ∀ v ∈ (redraw (keyKernel c) u).support, v.2 = u.2 := by
    intro v hv
    simp only [redraw, PMF.mem_support_map_iff] at hv
    obtain ⟨fs, -, rfl⟩ := hv
    rfl
  calc mean (redraw (keyKernel c) u) (fun v => ind (∃ r ∈ v.2.records, r.Passes v.1))
      ≤ mean (redraw (keyKernel c) u) (fun v => ∑ r ∈ u.2.records.toFinset, ind (r.Passes v.1)) := by
        refine mean_mono _ fun v hv => ?_
        rw [e v hv]
        by_cases hx : ∃ r ∈ u.2.records, r.Passes v.1
        · obtain ⟨r, hr, hp⟩ := hx
          rw [ind_pos ⟨r, hr, hp⟩]
          calc (1 : ℝ≥0∞) = ind (r.Passes v.1) := (ind_pos hp).symm
            _ ≤ _ := Finset.single_le_sum (f := fun r => ind (r.Passes v.1)) (fun _ _ => bot_le)
                (List.mem_toFinset.2 hr)
        · rw [ind_neg hx]; exact bot_le
    _ = ∑ r ∈ u.2.records.toFinset, mean (redraw (keyKernel c) u) (fun v => ind (r.Passes v.1)) := mean_sum _ _ _
    _ ≤ ∑ _r ∈ u.2.records.toFinset, (M.blocks / Fintype.card M.F : ℝ≥0∞) :=
        Finset.sum_le_sum fun r hr => mean_redraw_rec c u r (h r (List.mem_toFinset.1 hr))
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast List.toFinset_card_le _
end Nunatak.Band.Protocol
