import GyreHelped.Engine.Proof.Check.Live
/-! # The folds are complete

With true answers, a fold's kept values are the true `h` at the shown nodes, and the claim gives `h(K)`, so the fold's polynomial
is `h` and a true claim stays true at every coin. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function
set_option linter.constructorNameAsVariable false

variable {κ : ℕ} {α : Type}

theorem shown_eq {lo K nH : ℕ} (h1 : lo ≤ K) (h2 : K < lo + nH) :
    (List.range' lo nH).filter (· ≠ K) = List.range' lo (K - lo) ++ List.range' (K + 1) (lo + nH - K - 1) := by
  have e1 : List.range' lo nH = List.range' lo (K - lo) ++ List.range' (lo + 1 * (K - lo)) (nH - (K - lo)) := by
    rw [List.range'_append]; congr 1; omega
  rw [e1, show lo + 1 * (K - lo) = K by omega, show nH - (K - lo) = (lo + nH - K - 1) + 1 by omega, List.range'_succ,
    List.filter_append, List.filter_cons_of_neg (by simp), List.filter_eq_self.2, List.filter_eq_self.2]
  · intro x hx; simp [List.mem_range'] at hx ⊢; omega
  · intro x hx; simp [List.mem_range'] at hx ⊢; omega

theorem shown_get {lo K nH c : ℕ} (h1 : lo ≤ K) (h2 : K < lo + nH) (hc1 : lo ≤ c) (hc2 : c < lo + nH) (hcK : c ≠ K) :
    ∃ h : (if c < K then c - lo else c - lo - 1) < ((List.range' lo nH).filter (· ≠ K)).length,
      ((List.range' lo nH).filter (· ≠ K))[(if c < K then c - lo else c - lo - 1)] = c := by
  simp only [shown_eq h1 h2]
  by_cases hlt : c < K
  · simp only [if_pos hlt]
    refine ⟨by simp; omega, ?_⟩
    rw [List.getElem_append_left (by simp; omega), List.getElem_range']; omega
  · simp only [if_neg hlt]
    refine ⟨by simp; omega, ?_⟩
    rw [List.getElem_append_right (by simp; omega), List.getElem_range']; simp; omega

theorem getD_flatMap_ofFn {A : Type} (F : ℕ → Fin 16 → A) (d : A) (kk : Fin 16) :
    ∀ (l : List ℕ) (idx : ℕ) (h : idx < l.length), (l.flatMap fun c => List.ofFn (F c)).getD (16 * idx + kk) d = F l[idx] kk
  | [], idx, h => by simp at h
  | x :: l, 0, h => by
    rw [List.flatMap_cons, List.getD_eq_getElem _ _ (by simp <;> omega), List.getElem_append_left (by simp <;> omega),
      List.getElem_ofFn]
    simp only [List.getElem_cons_zero]
    congr 1; ext; simp
  | x :: l, idx + 1, h => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), ← List.getD_eq_getElem?_getD]
    simp only [List.length_ofFn, show 16 * (idx + 1) + kk - 16 = 16 * idx + kk by omega, List.getElem_cons_succ]
    exact getD_flatMap_ofFn F d kk l idx (by simpa using h)

theorem length_flatMap_ofFn {A : Type} (F : ℕ → Fin 16 → A) :
    ∀ l : List ℕ, (l.flatMap fun c => List.ofFn (F c)).length = 16 * l.length
  | [] => rfl
  | x :: l => by rw [List.flatMap_cons, List.length_append, length_flatMap_ofFn F l]; simp; ring

theorem ev_list_sum (l : List (Ext Fq)) : l.sum.ev = (l.map Ext.ev).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]
theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) : ((List.range m).map f).sum = ∑ p ∈ range m, f p := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The shown nodes of a fold. -/
def shownL (K lo : ℕ) : List ℕ := (List.range' lo (2 * K + 1 - 2 * lo)).filter (· ≠ K)
/-- The place of a shown node among the shown nodes. -/
def posL (K lo c : ℕ) : ℕ := if c < K then c - lo else c - lo - 1
/-- The fold's show of coordinate `kk` at node `c`. -/
def foldShow (K lo len m i : ℕ) (τ' : ℕ → Fin κ → Fq) (u v : ℕ → Ext (Fin κ → Fq)) (a b : Ext (Fin κ → Fq)) (c : ℕ)
    (kk : Fin 16) : Show (Fin κ → Fq) :=
  prodShow ((List.range m).map fun p => (interp lo (K + 1 - lo) (fun c' => chunk K len u a c' p) (.of ((c : ℕ) : Fq)),
    interp lo (K + 1 - lo) (fun c' => chunk K len v b c' p) (.of ((c : ℕ) : Fq))))
    (τ' (i + 16 * (if c < K then c - lo else c - lo - 1) + kk)) kk

/-- With true answers, a kept value of the fold is the true product's value at its node. -/
theorem honest_Hs {K lo len m i c : ℕ} (hK : 1 ≤ K) (hK16 : K ≤ 16) (hlo : lo ≤ 1) (τ' : ℕ → Fin κ → Fq)
    (u v : ℕ → Ext (Fin κ → Fq)) (a b : Ext (Fin κ → Fq)) (hc1 : lo ≤ c) (hc2 : c < lo + (2 * K + 1 - 2 * lo)) (hcK : c ≠ K)
    (s : Fin κ) :
    (Ext.lane (fun kk : Fin 16 => kept LinearMap.id (τ' (i + 16 * (if c < K then c - lo else c - lo - 1) + kk))
      ((((shownL K lo).flatMap fun c => List.ofFn (foldShow K lo len m i τ' u v a b c)).map Show.value).getD
        (16 * (if c < K then c - lo else c - lo - 1) + kk) 0)) s).ev =
      (∑ p ∈ range m, chunkPoly K lo len u a s p * chunkPoly K lo len v b s p).eval (c : F16) := by
  obtain ⟨hidx, hget⟩ := shown_get (nH := 2 * K + 1 - 2 * lo) (by omega) (by omega) hc1 hc2 hcK
  have hidx' : (if c < K then c - lo else c - lo - 1) < (shownL K lo).length := hidx
  have hget' : (shownL K lo)[(if c < K then c - lo else c - lo - 1)] = c := hget
  have e : ∀ kk : Fin 16, (((shownL K lo).flatMap fun c => List.ofFn (foldShow K lo len m i τ' u v a b c)).map
      Show.value).getD (16 * (if c < K then c - lo else c - lo - 1) + kk) 0 = (foldShow K lo len m i τ' u v a b c kk).value := by
    intro kk
    have hlen : 16 * (if c < K then c - lo else c - lo - 1) + kk <
        ((shownL K lo).flatMap fun c => List.ofFn (foldShow K lo len m i τ' u v a b c)).length := by
      rw [length_flatMap_ofFn]; omega
    rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map, ← List.getD_eq_getElem _ (⟨[], 0⟩ : Show _) hlen,
      getD_flatMap_ofFn _ _ kk _ _ hidx', hget']
  have e2 : (Ext.lane (fun kk : Fin 16 => kept LinearMap.id (τ' (i + 16 * (if c < K then c - lo else c - lo - 1) + kk))
      ((((shownL K lo).flatMap fun c => List.ofFn (foldShow K lo len m i τ' u v a b c)).map Show.value).getD
        (16 * (if c < K then c - lo else c - lo - 1) + kk) 0)) s) =
      (((List.range m).map fun p => (interp lo (K + 1 - lo) (fun c' => chunk K len u a c' p) (.of ((c : ℕ) : Fq)),
        interp lo (K + 1 - lo) (fun c' => chunk K len v b c' p) (.of ((c : ℕ) : Fq)))).map
          fun p => (p.1.lane s).mul (p.2.lane s)).sum := by
    funext kk
    rw [Ext.lane_apply, e kk, kept, foldShow, LinearMap.id_apply, Pi.add_apply, prodShow_value]
    ring
  rw [e2, ev_list_sum, List.map_map, List.map_map, list_sum_range, eval_finset_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, Ext.ev_mul, ev_chunk_at, Ext.ev_of_nat, eval_mul]

theorem live_fold (g : Geometry) (τ' : ℕ → Fin g.κ → Fq) (f K lo : ℕ) (a b : Ext (Fin g.κ → Fq)) (i len : ℕ)
    (u v : ℕ → Ext (Fin g.κ → Fq)) (z : Ext (Fin g.κ → Fq))
    (k : ℕ → Ext Fq → (ℕ → Ext (Fin g.κ → Fq)) → (ℕ → Ext (Fin g.κ → Fq)) → Ext (Fin g.κ → Fq) → Plan g.κ (Fin g.κ → Fq) α)
    (P : α → Prop) (hK : 1 ≤ K) (hK16 : K ≤ 16) (hlo : lo ≤ 1)
    (hlen : len ≤ (if lo = 0 then 1 else (len + K - 1) / K) * K) (hcl : ∀ s, LaneClaim s len u v z)
    (hk : ∀ i' r u' v' z', (∀ s, LaneClaim s (if lo = 0 then 1 else (len + K - 1) / K) u' v' z') →
      Live P (k i' r u' v' z')) :
    Live P (fold g LinearMap.id τ' f K lo a b i len u v z k) := by
  unfold fold
  dsimp only
  refine live_show (live_echo ?_)
  unfold coinPlan
  refine live_list fun _ _ => live_coin fun r hr => ?_
  have hnode : ¬ IsNode lo (2 * K + 1 - 2 * lo) r := by
    rintro ⟨j, hj, rfl⟩
    simp only [mem_Ico] at hj
    exact hr j (by omega) rfl
  rw [if_neg hnode]
  apply hk
  intro s
  rw [laneClaim_fold_iff]
  congr 1
  have hdeg : (∑ p ∈ range (if lo = 0 then 1 else (len + K - 1) / K), chunkPoly K lo len u a s p *
      chunkPoly K lo len v b s p).natDegree ≤ 2 * (K - lo) := by
    refine natDegree_sum_le_of_forall_le _ _ fun p _ => natDegree_mul_le.trans ?_
    have := chunkPoly_natDegree (K := K) (lo := lo) (len := len) (by unfold q; omega) (by omega) u a s p
    have := chunkPoly_natDegree (K := K) (lo := lo) (len := len) (by unfold q; omega) (by omega) v b s p
    omega
  have hlt : (∑ p ∈ range (if lo = 0 then 1 else (len + K - 1) / K), chunkPoly K lo len u a s p *
      chunkPoly K lo len v b s p).natDegree < #(Ico lo (lo + (2 * K + 1 - 2 * lo))) := by
    rw [Nat.card_Ico]; omega
  refine Lagrange.eq_interpolate_of_eval_eq _ (nodes_injOn (by unfold q; omega))
    ((degree_le_natDegree).trans_lt (by exact_mod_cast hlt)) fun c hc => ?_
  simp only [mem_Ico] at hc
  by_cases hcK : c = K
  · subst hcK
    rw [if_pos rfl, Ext.lane_sub, Ext.lane_sum, Ext.ev_sub, Ext.ev_sum]
    have h1 := sum_chunks (m := if lo = 0 then 1 else (len + c - 1) / c) (lo := lo) hK (by unfold q; omega) hlo hlen u v a b s
    simp only [← eval_mul, ← eval_finset_sum] at h1
    rw [← hcl s, ← h1, sum_Ico_succ_top (by omega)]
    have e := sum_congr rfl fun j (hj : j ∈ Ico 1 c) => honest_Hs (K := c) (lo := lo) (len := len)
      (m := if lo = 0 then 1 else (len + c - 1) / c) (i := i) hK hK16 hlo τ' u v a b (c := j)
      (by simp at hj; omega) (by simp at hj; omega) (by simp at hj; omega) s
    rw [eq_sub_iff_add_eq, add_comm]
    congr 1
  · rw [if_neg hcK]
    exact (honest_Hs hK hK16 hlo τ' u v a b hc.1 hc.2 hcK s).symm
end GyreHelped.Engine
