import Gyre.Engine.Proof.Field
import Gyre.Engine.Proof.Maps
/-! # The check is complete: on true values it locks, whatever the challenges but 0 -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial
variable {α : Type}

/-- On true values and any challenges but 0, the program reaches its lock, and the rest meets `P`. -/
def Leads : Plan Fq → (Plan Fq → Prop) → Prop
  | .sum v k, P => Leads (k v) P
  | .coin k, P => ∀ r, r ≠ 0 → Leads (k r) P
  | .echo k, P => Leads k P
  | .show v _ k, P => Leads (k v) P
  | .lock k, P => P k
  | _, _ => False
theorem getD_blocks (n : ℕ) (f : ℕ → Ext Fq) {u : ℕ} (hu : u < n) (c : Fin 16) :
    ((List.range n).flatMap fun u => List.ofFn (f u)).getD (16 * u + c) 0 = f u c := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl : ((List.range n).flatMap fun u => List.ofFn (f u)).length = 16 * n := by
      simp [List.length_flatMap, mul_comm]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | rfl
    · rw [List.getD_append _ _ _ _ (by have := c.2; omega), ih h]
    · rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left, List.flatMap_singleton, List.getD_eq_getElem _ _ (by simp),
        List.getElem_ofFn]
theorem fold_leads {n m : ℕ} (hn : 0 < n) (hq : 2 * n ≤ q) (w l X Y : ℕ → Ext Fq) (Z : Ext Fq) {k P}
    (hZ : Z.ev = ∑ s ∈ range m, (X (n * s)).ev * (Y (n * s)).ev +
      ∑ j ∈ range (n - 1), (w (j + 1)).ev * ∑ s ∈ range m, (X (j + 1 + n * s)).ev * (Y (j + 1 + n * s)).ev)
    (hk : ∀ r, r ≠ 0 → ∀ Z' : Ext Fq, Z'.ev = ∑ s ∈ range m, (interpolate n (fun j => X (j + n * s)) r).ev *
        (interpolate n (fun j => Y (j + n * s)) r).ev →
      Leads (k r (fun s => interpolate n (fun j => X (j + n * s)) r) (fun s => interpolate n (fun j => Y (j + n * s)) r) Z') P) :
    Leads (fold n m w l X Y Z k) P := by
  intro r hr
  refine hk r hr _ ?_
  dsimp only
  let I (W : ℕ → Ext Fq) (s : ℕ) : K[X] := Lagrange.interpolate (range n) (Nat.cast : ℕ → K) fun j => (W (j + n * s)).ev
  let h (u : ℕ) : Ext Fq := ∑ s ∈ range m, (interpolate n (fun j => X (j + n * s)) (.of u)).mul
    (interpolate n (fun j => Y (j + n * s)) (.of u))
  have hh (u : ℕ) : (h u).ev = (∑ s ∈ range m, I X s * I Y s).eval (u : K) := by
    simp only [h, Ext.ev_sum, Ext.ev_mul, ev_interpolate, Ext.ev_of, map_natCast, eval_finsetSum, eval_mul, I]
  have hnode (u : ℕ) (hu : u < n) : (h u).ev = ∑ s ∈ range m, (X (u + n * s)).ev * (Y (u + n * s)).ev := by
    simp only [h, Ext.ev_sum, Ext.ev_mul, interpolate_node (show n ≤ q by omega) hu]
  have hg (u : ℕ) (hu : u < 2 * n - 2) : (fun c : Fin 16 => held (((List.range (2 * n - 2)).flatMap fun u =>
      List.ofFn (h (u + 1) - l u)).getD (16 * u + c) 0) (l u c)) = h (u + 1) := funext fun c => by
    rw [getD_blocks _ (fun u => h (u + 1) - l u) hu]; simp [held]
  have hd : (∑ s ∈ range m, I X s * I Y s).degree < #(range (2 * n - 1)) := by
    have d (W s) : (I W s).natDegree ≤ n - 1 := by
      have := Lagrange.degree_interpolate_le (r := fun j => (W (j + n * s)).ev) (cast_K_injOn (show n ≤ q by omega))
      rw [card_range] at this
      exact natDegree_le_of_degree_le (by simpa [I] using this)
    refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := 2 * n - 2) (natDegree_sum_le_of_forall_le _ _ fun s _ =>
      natDegree_mul_le.trans (by have := d X s; have := d Y s; omega))) ?_
    rw [card_range]; exact_mod_cast (by omega)
  rw [ev_interpolate, ← Lagrange.eq_interpolate_of_eval_eq _ (cast_K_injOn (show 2 * n - 1 ≤ q by omega)) hd fun u hu => ?_]
  · simp only [eval_finsetSum, eval_mul, ev_interpolate, I]
  rw [← hh]
  have hu' := mem_range.1 hu
  split
  · rename_i h0
    subst h0
    rw [hnode 0 hn, Ext.ev_sub, Ext.ev_sum, hZ, eq_sub_iff_add_eq]
    refine congrArg₂ _ (by simp) (sum_congr rfl fun j hj => ?_)
    have := mem_range.1 hj
    exact (Ext.ev_act _ _).trans (congrArg _ ((congrArg Ext.ev (hg j (by omega))).trans (hnode _ (by omega))))
  · exact (congrArg Ext.ev ((hg (u - 1) (by omega)).trans (congrArg h (by omega)))).symm
theorem meet_of {F G Z : Ext Fq} (h : Z.ev = F.ev * G.ev) : endsMeet (List.ofFn F ++ List.ofFn G ++ List.ofFn Z) := by
  have e : List.ofFn F ++ List.ofFn G ++ List.ofFn Z =
      (List.range 3).flatMap fun u => List.ofFn (if u = 0 then F else if u = 1 then G else Z) := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_singleton]; rfl
  have r (u : ℕ) (hu : u < 3) : Ext.read ((List.ofFn F ++ List.ofFn G ++ List.ofFn Z).getD · 0) (16 * u) =
      if u = 0 then F else if u = 1 then G else Z := funext fun c => by rw [e]; exact getD_blocks 3 _ hu c
  have r0 : Ext.read _ 0 = F := r 0 (by omega)
  have r1 : Ext.read _ 16 = G := r 1 (by omega)
  have r2 : Ext.read _ 32 = Z := r 2 (by omega)
  unfold endsMeet
  rw [r0, r1, r2]
  exact Ext.ev_injective (by simp [h])
theorem lastFold_leads (τ : ℕ → Fq) {k P} (hk : P k) {X Y : ℕ → Ext Fq} {Z : Ext Fq} (hZ : Z.ev = (X 0).ev * (Y 0).ev) :
    Leads (lastFold τ k X Y Z) P := by
  refine fold_leads (by omega) (by decide) _ _ _ _ _ (by simpa using hZ) fun r hr Z' h => ?_
  rw [ends, if_neg hr]
  show Leads (lockIf k _) P
  rw [lockIf_pos _ (meet_of (by simpa using h))]
  exact hk
theorem sum_blocks {M : Type} [AddCommMonoid M] (n m : ℕ) (f : ℕ → M) :
    ∑ s ∈ range (n * m), f s = ∑ j ∈ range n, ∑ s ∈ range m, f (j + n * s) := by
  rw [sum_comm]
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp only [add_comm]
theorem folds_leads (τ : ℕ → Fq) {k P} (hk : P k) (i m : ℕ) (hm : m ≤ 16 ^ i) {w X Y : ℕ → Ext Fq} {Z : Ext Fq}
    (hw : (w 0).ev = 1) (hX : ∀ s, m ≤ s → X s = 0) (hZ : Z.ev = ∑ s ∈ range m, (w (s % 16)).ev * ((X s).ev * (Y s).ev)) :
    Leads (folds τ k i m w X Y Z) P := by
  induction i generalizing m w X Y Z with
  | zero =>
    rw [folds_last _ _ _ _ (.inl rfl)]
    refine lastFold_leads τ hk ?_
    rcases (by simpa using hm : m ≤ 1).eq_or_lt with rfl | h
    · simpa [hw] using hZ
    · obtain rfl : m = 0 := by omega
      simpa [hX 0 le_rfl] using hZ
  | succ i ih =>
    rcases m with _ | _ | m
    · rw [folds_last _ _ _ _ (.inr (by omega))]; exact lastFold_leads τ hk (by simpa [hX 0 le_rfl] using hZ)
    · rw [folds_last _ _ _ _ (.inr (by omega))]; exact lastFold_leads τ hk (by simpa [hw] using hZ)
    rw [folds_succ]
    refine fold_leads (by omega) (by decide) _ _ _ _ _ ?_ fun r _ Z' h => ih _ (by rw [pow_succ] at hm; omega) (by simp)
      (fun s hs => ?_) (by simpa using h)
    · rw [hZ, sum_subset (range_subset_range.2 (show m + 1 + 1 ≤ 16 * ((m + 17) / 16) by omega)) fun s _ hs => by
        rw [hX s (by simpa using hs)]; simp, sum_blocks, sum_range_succ', add_comm]
      refine congrArg₂ _ (sum_congr rfl fun s _ => by simp [hw]) (sum_congr rfl fun j hj => ?_)
      have := mem_range.1 hj
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by rw [show (j + 1 + 16 * s) % 16 = j + 1 by omega]
    · refine sum_eq_zero fun j _ => Ext.ev_injective ?_
      dsimp only
      rw [hX _ (by omega)]; simp
theorem check_leads (τ : ℕ → Fq) {cs : List (Claim Fq)} {k P} (hk : P k) (hl : cs.length ≤ 16 ^ 6)
    (hc : ∀ g ∈ cs, g.1 * g.2.1 = g.2.2) : Leads (check τ cs k) P := by
  rw [check, if_neg (by omega)]
  intro γ _
  refine folds_leads τ hk 6 _ hl (by simp) (fun s hs => Ext.ev_injective ?_) ?_
  · rw [List.getD_eq_default _ _ hs]; simp
  · rw [Ext.ev_sum]
    refine sum_congr rfl fun s hs => ?_
    have h := hc (cs.getD s 0) (by rw [List.getD_eq_getElem _ _ (mem_range.1 hs)]; exact List.getElem_mem _)
    simp only [Ext.ev_act, Ext.ev_pow, Ext.ev_of, ← h, map_mul]
    rw [show γ.ev ^ s = γ.ev ^ (s % 16) * γ.ev ^ (16 * (s / 16)) by rw [← pow_add, Nat.mod_add_div]]
    ring
theorem value_eq (r : Round Fq) : ((gatesOf r).map fun g => g.1 * g.2.1 - g.2.2) = r.value := by
  simp [gatesOf, Round.value, Function.comp_def]
theorem bySums_leads {k : α → List (Claim Fq) → Plan Fq} {P} (c : Circ Fq α) (cs : List (Claim Fq))
    (hc : ∀ g ∈ cs, g.1 * g.2.1 = g.2.2) (hk : ∀ cs' : List (Claim Fq), (∀ g ∈ cs', g.1 * g.2.1 = g.2.2) →
      cs'.length = cs.length + (c.run.1.map List.length).sum → Leads (k c.run.2 cs') P) : Leads (bySums k c cs) P := by
  induction c generalizing cs with
  | ret a => exact hk cs hc (by simp [Circ.run])
  | ask r c ih =>
    show Leads (bySums k (c _) _) P
    rw [value_eq]
    have hl : r.value.length = (gatesOf r).length := by rw [← value_eq, List.length_map]
    refine ih _ _ (fun g hg => ?_) fun cs' h1 h2 => hk cs' h1 (by simp [Circ.run, hl] at h2 ⊢; omega)
    rcases List.mem_append.1 hg with hg | hg
    · exact hc g hg
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hg
      rw [← value_eq, List.getD_eq_getElem _ _ (by simpa using hi)]
      simp [held]
/-- Completeness. With at most `16^6` opened values, a batch on true values locks and goes on with the circuit's result. -/
theorem complete (τ : ℕ → Fq) (c : Circ Fq α) (k : α → Plan Fq) (h : (c.run.1.map List.length).sum ≤ 16 ^ 6) :
    Leads (batch τ c k) (· = k c.run.2) :=
  bySums_leads c [] (by simp) fun _ h1 h2 => check_leads τ rfl (by simpa [h2] using h) h1
end Gyre.Engine.Witness
