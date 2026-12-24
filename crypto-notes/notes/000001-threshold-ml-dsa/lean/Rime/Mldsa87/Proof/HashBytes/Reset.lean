import Rime.Mldsa87.Proof.HashBytes.StreamSpec
import Rime.Mldsa87.Proof.ToolTv
noncomputable section
namespace Rime.Mldsa87.Streamed
open Function Shared.Games Common
open scoped ENNReal
variable {α : Type} {ok : ℕ → α → Bool} {new new' : ℕ → α → α}

def taken (ok : ℕ → α → Bool) : ℕ → List α → List α
  | _, [] => []
  | k, v :: l => if ok k v then v :: taken ok (k + 1) l else taken ok k l
theorem count_eq (k : ℕ) (l : List α) : count ok k l = k + (taken ok k l).length := by
  induction l generalizing k with
  | nil => rfl
  | cons v l ih => by_cases h : ok k v <;> simp [count, taken, h, ih]; omega
theorem reset_length (k : ℕ) (l : List α) : (reset ok new k l).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons v l ih => by_cases h : ok k v <;> simp [reset, h, ih]
theorem taken_filter (P : α → Bool) (k : ℕ) (l : List α) : taken (fun _ => P) k l = l.filter P := by
  induction l generalizing k with
  | nil => rfl
  | cons v l ih => by_cases h : P v <;> simp [taken, h, ih]
theorem taken_ok (k : ℕ) (l : List α) (i : ℕ) (h : i < (taken ok k l).length) : ok (k + i) (taken ok k l)[i] := by
  induction l generalizing k i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons v l ih =>
    by_cases e : ok k v
    · simp only [taken, e, if_true] at h ⊢
      cases i with
      | zero => exact e
      | succ i => have := ih (k + 1) i (by simpa using h); rwa [add_assoc, add_comm 1 i] at this
    · simp only [taken, e, Bool.false_eq_true, if_false] at h ⊢; exact ih k i h
theorem taken_reset (keep : ∀ k v, ok k v → ok k (new k v)) (k : ℕ) (l : List α) :
    taken ok k (reset ok new k l) = (taken ok k l).mapIdx fun i v => new (k + i) v := by
  induction l generalizing k with
  | nil => rfl
  | cons v l ih =>
    by_cases e : ok k v
    · simp only [reset, taken, e, keep k v e, if_true, ih, List.mapIdx_cons, add_zero, List.cons.injEq, true_and]
      congr 1; funext i; rw [add_assoc, add_comm 1 i]
    · simp only [reset, taken, e, Bool.false_eq_true, if_false, ih]
theorem reset_reset (keep : ∀ k v, ok k v → ok k (new k v)) (k : ℕ) (l : List α)
    (back : ∀ i (h : i < (taken ok k l).length), new' (k + i) (new (k + i) (taken ok k l)[i]) = (taken ok k l)[i]) :
    reset ok new' k (reset ok new k l) = l := by
  induction l generalizing k with
  | nil => rfl
  | cons v l ih =>
    by_cases e : ok k v
    · have t : taken ok k (v :: l) = v :: taken ok (k + 1) l := by simp [taken, e]
      have a := back 0 (by simp [t])
      simp only [t, add_zero, List.getElem_cons_zero] at a
      simp only [reset, e, keep k v e, if_true, a, List.cons.injEq, true_and]
      refine ih _ fun i h => ?_
      have := back (i + 1) (by simpa [t] using h)
      simp only [t, List.getElem_cons_succ] at this
      rwa [add_assoc, add_comm 1 i]
    · have t : taken ok k (v :: l) = taken ok k l := by simp [taken, e]
      simp only [reset, e, Bool.false_eq_true, if_false, List.cons.injEq, true_and]
      exact ih _ fun i h => by have := back i (t ▸ h); simpa only [t] using this
theorem reset_all {Q : α → Prop} (h : ∀ k v, ok k v → Q v → Q (new k v)) (k : ℕ) {l : List α} (hl : ∀ v ∈ l, Q v) :
    ∀ v ∈ reset ok new k l, Q v := by
  induction l generalizing k with
  | nil => exact hl
  | cons v l ih =>
    have a := hl v List.mem_cons_self
    have b (k) := ih k fun x m => hl x (List.mem_cons_of_mem _ m)
    by_cases e : ok k v <;> simp only [reset, e, if_true, Bool.false_eq_true, if_false, List.forall_mem_cons]
    exacts [⟨h k v e a, b _⟩, ⟨a, b _⟩]
theorem reset_none (k : ℕ) {l : List α} (h : ∀ v ∈ l, ¬ ok k v) : reset ok new k l = l ∧ taken ok k l = [] := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons v l ih =>
    have := ih fun x m => h x (List.mem_cons_of_mem _ m)
    simp [reset, taken, h v List.mem_cons_self, this]
theorem bytes_getD {n : ℕ} {l : Bytes} (h : l.length = n) : B.bytes (fun i : Fin n => l.getD i 0) = l :=
  List.ext_getElem (by simp [B.bytes, h]) fun i _ h' => by simp [B.bytes, h']
theorem getD_bytes {n : ℕ} (x : B n) : (fun i : Fin n => x.bytes.getD i 0) = x := funext fun i => by simp [B.bytes]
theorem bytes_len {n : ℕ} (x : B n) : x.bytes.length = n := by simp [B.bytes]

section
variable {A D U γ : Type} [Fintype A] [Nonempty A] [Fintype D] [Nonempty D] [Fintype U] [Nonempty U]
theorem unif_pair (F : A × D → PMF γ) : (unif (A × D)).bind F = (unif A).bind fun a => (unif D).bind fun b => F (a, b) := by
  ext c
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, Finset.mul_sum, ← mul_assoc]
  rw [ENNReal.mul_inv (by simp) (by simp)]
theorem unif_onto (e : A ≃ D) (F : D → PMF γ) : ((unif A).bind fun a => F (e a)) = (unif D).bind F := by
  ext c
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_congr e]
  exact e.sum_comp fun b => ((Fintype.card D : ℝ≥0∞))⁻¹ * F b c
theorem swap_law {S : D × U → D × U} (h : Involutive S) :
    ((unif D).bind fun d => (unif U).map fun u => (S (d, u)).2) = unif U := by
  refine (unif_pair fun z : D × U => PMF.pure (S z).2).symm.trans ((unif_onto h.toPerm fun z => PMF.pure z.2).trans ?_)
  rw [unif_pair fun z : D × U => PMF.pure z.2]
  exact (PMF.bind_const _ _).trans (PMF.bind_pure _)
theorem unif_mass (P : A → Prop) [DecidablePred P] :
    (unif A).toOuterMeasure {a | P a} = ((Finset.univ.filter P).card : ℝ≥0∞) / Fintype.card A := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]; congr!
end
theorem Streams.Sound.near {G : Setting} {T : Signer G} {S : Streams T} {μ : ℝ} (h : S.Sound μ) (x : T.P) :
    tv ((S.law x).map (S.read x)) (T.law x) ≤ .ofReal μ := by
  refine le_trans ?_ (h.rare x)
  rw [← h.law x, PMF.map_bind, PMF.toOuterMeasure_bind_apply]
  conv_lhs => rhs; rw [← PMF.bind_pure (T.law x)]
  refine (tv_bind _ _ _ _).trans ?_
  rw [tv_self, zero_add, avg]
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul_right ?_ _
  rw [tv_eq_iSup]
  refine iSup_le fun E => ?_
  by_cases e : a ∈ E
  · rw [((PMF.pure a).toOuterMeasure_apply_eq_one_iff E).2 (by simpa using e), tsub_eq_zero_of_le]
    · exact zero_le
    · exact (PMF.toOuterMeasure_mono _ (t := Set.univ) (by simp)).trans ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (by simp)).le
  · refine tsub_le_self.trans ?_
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_mono _ fun z hz => ?_
    by_contra n
    exact e (h.back x a z n ▸ hz.1)
end Rime.Mldsa87.Streamed
