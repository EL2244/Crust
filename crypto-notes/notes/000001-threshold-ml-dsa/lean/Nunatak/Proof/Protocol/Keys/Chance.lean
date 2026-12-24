import Nunatak.Proof.Protocol.Keys.Run
import Common.Tools.GaussVec
import Common.Tools.RingSlots
/-! # The chance that a false value passes under redrawn keys

A vector tag on a false pair passes for the nine uniform rows of `χ` with chance `q^-9`, and a tag on a false `η` for a
uniform `Δ` with chance at most the count of blocks over the size of the field. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable {M : EtaMac}

theorem mean_listUnif_getD {α : Type} [Fintype α] [Nonempty α] {n i : ℕ} (hi : i < n) (x0 : α) (f : α → ℝ≥0∞) :
    mean (listUnif α n) (fun l => f (l.getD i x0)) = mean (unif α) f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [mean_listUnif_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · have : ∀ l ∈ (listUnif α n).support, ∀ x, (l ++ [x]).getD i x0 = l.getD i x0 := fun l hl x =>
        getD_append_lt l x x0 (by rw [listUnif_length hl]; exact h)
      rw [← ih h]
      refine mean_congr _ fun l hl => ?_
      simp only [this l hl, mean_const]
    · subst h
      have : ∀ l ∈ (listUnif α i).support, ∀ x, (l ++ [x]).getD i x0 = x := fun l hl x => by
        have := getD_append_eq l x x0; rwa [listUnif_length hl] at this
      rw [mean_congr _ fun l hl => congrArg _ (funext fun x => by rw [this l hl x]), mean_const]

/-- The linear form `x ↦ ⟨x, w⟩` on pairs. -/
def dotW (w : ModPair) (x : ModPair) : Fq := ∑ i, x.1 i * w.1 i + ∑ k, x.2 k * w.2 k

theorem dotW_add_smul (w x u : ModPair) (t : Fq) : dotW w (x + t • u) = dotW w x + t * dotW w u := by
  simp only [dotW, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem exists_dotW_one {w : ModPair} (hw : w ≠ 0) : ∃ u, dotW w u = 1 := by
  by_cases h1 : w.1 = 0
  · have h2 : w.2 ≠ 0 := fun h => hw (Prod.ext h1 h)
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h2
    refine ⟨(0, Pi.single k (w.2 k)⁻¹), ?_⟩
    simp only [dotW, Prod.fst_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Pi.single_apply, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (by simpa using hk)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    refine ⟨(Pi.single i (w.1 i)⁻¹, 0), ?_⟩
    simp only [dotW, Prod.snd_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.single_apply, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (by simpa using hi)

theorem mean_dotW_eq {w : ModPair} (hw : w ≠ 0) (c0 : Fq) :
    mean (unif ModPair) (fun x => ind (dotW w x = c0)) = 1 / (q : ℝ≥0∞) := by
  obtain ⟨u, hu⟩ := exists_dotW_one hw
  have hconst : ∀ c, mean (unif ModPair) (fun x => ind (dotW w x = c)) = mean (unif ModPair) (fun x => ind (dotW w x = 0)) := by
    intro c
    have e : ModPair ≃ ModPair := Equiv.addRight (c • u)
    have h := mean_unif_equiv (Equiv.addRight (c • u)) fun x => ind (dotW w x = c)
    rw [← h]
    refine congrArg _ (funext fun x => ?_)
    simp only [Equiv.coe_addRight, dotW_add_smul, hu, mul_one]
    exact ind_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have hsum : ∑ c : Fq, mean (unif ModPair) (fun x => ind (dotW w x = c)) = 1 := by
    rw [← mean_sum]
    have : ∀ x : ModPair, ∑ c : Fq, ind (dotW w x = c) = 1 := fun x => by
      rw [Finset.sum_eq_single (dotW w x) (fun b _ hb => ind_neg (Ne.symm hb)) (by simp)]; exact ind_pos rfl
    simp only [this, mean_const]
  simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  rw [hconst c0, ENNReal.eq_div_iff (Nat.cast_ne_zero.2 (by decide)) (ENNReal.natCast_ne_top _)]
  exact hsum
theorem ind_forall_fin {n : ℕ} (P : Fin n → Prop) : ind (∀ r, P r) = ∏ r, ind (P r) := by
  by_cases h : ∀ r, P r
  · rw [ind_pos h]; simp [ind_pos (h _)]
  · obtain ⟨r, hr⟩ := not_forall.1 h
    rw [ind_neg (fun h' => hr (h' r))]
    exact (Finset.prod_eq_zero (Finset.mem_univ r) (ind_neg hr)).symm

/-- Nine uniform rows meet a nonzero pair's fixed products with chance `q^-9`. -/
theorem mean_chi_eq {w : ModPair} (hw : w ≠ 0) (c0 : Tag) :
    mean (unif Chi) (fun d => ind (applyChi d w = c0)) = (1 / (q : ℝ≥0∞)) ^ 9 := by
  have h : ∀ d : Chi, ind (applyChi d w = c0) = ∏ r, ind (dotW w (d r) = c0 r) := by
    intro d
    rw [← ind_forall_fin]
    exact ind_congr ⟨fun h r => by rw [← h]; rfl, fun h => funext fun r => h r⟩
  simp only [h]
  rw [show unif Chi = each 9 fun _ => unif ModPair from unif_pi]
  have := Gauss.mean_each_prod (fun _ => unif ModPair) (fun r y => ind (dotW w y = c0 r))
  rw [this]
  simp only [mean_dotW_eq hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tagPoly_eval (e η : Eta) (C0 : M.F) (x : M.F) :
    (∑ j : Fin M.blocks, Polynomial.C (M.encode e j - M.encode η j) * Polynomial.X ^ (j.val + 1) +
      Polynomial.C C0).eval x = tagPoly M e x - tagPoly M η x + C0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, tagPoly, sub_mul, Finset.sum_sub_distrib]

/-- A tag on a false `η` passes for a uniform `Δ` with chance at most the count of blocks over the size of the field. -/
theorem mean_eta_le {e η : Eta} (h : e ≠ η) (C0 : M.F) :
    mean (unif M.F) (fun x => ind (tagPoly M e x - tagPoly M η x + C0 = 0)) ≤ M.blocks / Fintype.card M.F := by
  set Q : Polynomial M.F := ∑ j : Fin M.blocks, Polynomial.C (M.encode e j - M.encode η j) * Polynomial.X ^ (j.val + 1) +
    Polynomial.C C0 with hQ
  obtain ⟨j0, hj0⟩ : ∃ j0, M.encode e j0 ≠ M.encode η j0 := by
    by_contra hc
    exact h (M.inj (funext fun j => by by_contra hne; exact hc ⟨j, hne⟩))
  have hcoeff : Q.coeff (j0.val + 1) = M.encode e j0 - M.encode η j0 := by
    simp only [hQ, Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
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
      simp only [Set.mem_setOf_eq] at hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def, hQ, tagPoly_eval]
      exact hx
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hdeg)
  exact mean_unif_set _ _ hS
section Records
variable (c : Corruption) (A : Mat) (piece : Party → ModPair)

/-- What a recorded false value needs for its chance: its attempt and nonce exist, its signer's keys are hidden, its
value is false, and its batch lies in the state. -/
def RecOK (u : State M × Extra M) : Rec M → Prop
  | .eta j i e _ => ∃ t n, u.1.attempts[j]? = some t ∧ u.1.nonces[t.nonce]? = some n ∧
      hiddenAt c t.batch.roles = some i ∧ e ≠ t.eta i
  | .vec j i ch v _ => ∃ t n, u.1.attempts[j]? = some t ∧ u.1.nonces[t.nonce]? = some n ∧ n.roles = t.batch.roles ∧
      hiddenAt c t.batch.roles = some i ∧ v ≠ responseAt A piece n t ch (pieceOf i) ∧
      u.2.batchOf.getD j 0 < u.1.batches.length

/-- The chance of a record: a field's blocks over its size for `η`, and `q^-9` for a pair. -/
def recChance (M : EtaMac) : Rec M → ℝ≥0∞
  | .eta .. => M.blocks / Fintype.card M.F
  | .vec .. => (1 / (q : ℝ≥0∞)) ^ 9

theorem mean_redraw_rec (u : State M × Extra M) (r : Rec M) (h : RecOK c A piece u r) :
    mean (redraw c A piece u) (fun t => ind (r.Passes t.1)) ≤ recChance M r := by
  obtain ⟨st, e⟩ := u
  simp only [redraw, mean_bind, mean_map]
  cases r with
  | eta j i e' τ =>
    obtain ⟨t, n, ht, hn, hi, he⟩ := h
    have hj : j < st.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
    have hpass : ∀ (ds : List Chi) (es : List M.F), ind ((Rec.eta j i e' τ).Passes (shiftState c A piece ds es (st, e)).1) =
        ind (tagPoly M e' (es.getD j 0) - tagPoly M (t.eta i) (es.getD j 0) +
          ((t.key i).2.2.2 + tagPoly M (t.eta i) (t.key i).2.2.1 - τ) = 0) := by
      intro ds es
      refine ind_congr ?_
      simp only [Rec.Passes, show (shiftState c A piece ds es (st, e)).1 = shS c A piece ds es st e from rfl,
        shS_attempts_get, ht, hn, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
      rw [show shiftAt c A piece ds es e j n t = shiftAttempt c A piece (ds.getD (e.batchOf.getD j 0) 0) (es.getD j 0) n t
        from rfl, shiftAttempt_key_of_some hi]
      simp only [update_self, shiftAttemptKey, EtaMac.tag, tagPoly]
      constructor <;> intro h <;> linear_combination -h
    simp only [hpass, mean_const]
    rw [mean_listUnif_getD hj 0 (fun x => ind (tagPoly M e' x - tagPoly M (t.eta i) x +
      ((t.key i).2.2.2 + tagPoly M (t.eta i) (t.key i).2.2.1 - τ) = 0))]
    exact mean_eta_le he _
  | vec j i ch v τ =>
    obtain ⟨t, n, ht, hn, hr, hi, hv, hb⟩ := h
    set w : ModPair := v - (attemptValues A n.X n.g t.P i + keyPart ch (keyPieceAt piece t.batch.roles (pieceOf i)))
    have hw : w ≠ 0 := by
      intro h0
      apply hv
      have := sub_eq_zero.1 h0
      rw [this]
      simp only [responseAt, responsePiece, attemptValues, hr]
    have hpass : ∀ (ds : List Chi) (es : List M.F), ind ((Rec.vec j i ch v τ).Passes (shiftState c A piece ds es (st, e)).1) =
        ind (applyChi (ds.getD (e.batchOf.getD j 0) 0) w = τ - expectedTag t ch i v) := by
      intro ds es
      refine ind_congr ?_
      simp only [Rec.Passes, show (shiftState c A piece ds es (st, e)).1 = shS c A piece ds es st e from rfl,
        shS_attempts_get, ht, hn, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
      rw [show shiftAt c A piece ds es e j n t = shiftAttempt c A piece (ds.getD (e.batchOf.getD j 0) 0) (es.getD j 0) n t
        from rfl, expectedTag_shift hi]
      constructor <;> intro h
      · exact (sub_eq_of_eq_add' h).symm
      · exact eq_add_of_sub_eq' h.symm
    simp only [hpass, mean_const]
    rw [mean_listUnif_getD hb 0 (fun d => ind (applyChi d w = τ - expectedTag t ch i v)), mean_chi_eq hw]
    exact le_rfl

theorem ind_exists_list_le {β : Type} (l : List β) (P : β → Prop) :
    ind (∃ r ∈ l, P r) ≤ (l.map fun r => ind (P r)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (ind_or_le _ _).trans (add_le_add le_rfl ih)

theorem mean_list_sum {α β : Type} (p : PMF α) (l : List β) (f : β → α → ℝ≥0∞) :
    mean p (fun a => (l.map fun r => f r a).sum) = (l.map fun r => mean p (f r)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, mean_add, ih]

/-- **The union bound under the redraw.** -/
theorem mean_redraw_bad (u : State M × Extra M) (h : ∀ r ∈ u.2.records, RecOK c A piece u r) :
    mean (redraw c A piece u) (fun t => ind (Bad t)) ≤ (u.2.records.map (recChance M)).sum := by
  have hrec : ∀ t ∈ (redraw c A piece u).support, t.2 = u.2 := by
    intro t ht
    simp only [redraw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
    obtain ⟨ds, -, es, -, rfl⟩ := ht; rfl
  calc mean (redraw c A piece u) (fun t => ind (Bad t))
      ≤ mean (redraw c A piece u) (fun t => (u.2.records.map fun r => ind (r.Passes t.1)).sum) := by
        refine mean_mono _ fun t ht => ?_
        simp only [Bad, hrec t ht]
        exact ind_exists_list_le _ _
    _ = (u.2.records.map fun r => mean (redraw c A piece u) fun t => ind (r.Passes t.1)).sum :=
        mean_list_sum _ _ fun (r : Rec M) (t : State M × Extra M) => ind (r.Passes t.1)
    _ ≤ (u.2.records.map (recChance M)).sum := by
        refine List.sum_le_sum fun r hr => ?_
        exact mean_redraw_rec c A piece u r (h r hr)
end Records
end Nunatak.Protocol
