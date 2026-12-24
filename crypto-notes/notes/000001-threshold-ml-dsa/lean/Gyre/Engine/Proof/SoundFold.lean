import Gyre.Engine.Proof.SoundRules
/-! # One fold of the check is sound -/
noncomputable section
namespace Gyre.Engine.Sound
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {κ : Type}

theorem length_blocks (a : ℕ) (F : ℕ → Ext Fq) : ((List.range a).flatMap fun u => List.ofFn (F u)).length = 16 * a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
theorem getD_blocks (a : ℕ) (F : ℕ → Ext Fq) (u : ℕ) (hu : u < a) (c : Fin 16) :
    ((List.range a).flatMap fun u => List.ofFn (F u)).getD (16 * u + c) 0 = F u c := by
  induction a with
  | zero => omega
  | succ a ih =>
    have hc := c.isLt
    rw [List.range_succ, List.flatMap_append]
    by_cases h : u < a
    · rw [List.getD_append _ _ _ _ (by rw [length_blocks]; omega), ih h]
    · obtain rfl : u = a := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [length_blocks]; omega), length_blocks, Nat.add_sub_cancel_left]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
theorem eq_blocks {a : ℕ} {F : ℕ → Ext Fq} {o : List Fq} (hl : o.length = 16 * a)
    (h : ∀ u < a, ∀ c : Fin 16, o.getD (16 * u + c) 0 = F u c) : o = (List.range a).flatMap fun u => List.ofFn (F u) := by
  refine List.ext_getElem (by rw [hl, length_blocks]) fun i h1 h2 => ?_
  have hu : i / 16 < a := by omega
  have e : i = 16 * (i / 16) + (⟨i % 16, Nat.mod_lt _ (by norm_num)⟩ : Fin 16) := by simp; omega
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, e, h _ hu, getD_blocks _ _ _ hu]

/-- The polynomial through the values of `W` at the nodes of term `s`. -/
def through (n : ℕ) (W : ℕ → Ext Fq) (s : ℕ) : K[X] :=
  Lagrange.interpolate (range n) (Nat.cast : ℕ → K) fun j => (W (j + n * s)).ev
theorem through_natDegree {n : ℕ} (hn : n ≤ q) (W : ℕ → Ext Fq) (s : ℕ) : (through n W s).natDegree ≤ n - 1 := by
  have := Lagrange.degree_interpolate_le (fun j => (W (j + n * s)).ev) (cast_K_injOn hn)
  rw [card_range] at this
  exact natDegree_le_iff_degree_le.2 this

theorem safe_fold (n m : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 16) (w : ℕ → Ext Fq) (l X Y : ℕ → Ext Fq) (Z : Ext Fq)
    (k : κ → Ext Fq → (ℕ → Ext Fq) → (ℕ → Ext Fq) → Ext Fq → Plan Fq)
    (hk : ∀ r Z', Safe p (∑ s ∈ range m, (interpolate n (fun j => X (j + n * s)) r).ev *
      (interpolate n (fun j => Y (j + n * s)) r).ev = Z'.ev) fun c => k c r (fun s => interpolate n (fun j => X (j + n * s)) r)
        (fun s => interpolate n (fun j => Y (j + n * s)) r) Z') :
    Safe p (∑ s ∈ range m, (X (n * s)).ev * (Y (n * s)).ev + ∑ j ∈ range (n - 1), (w (j + 1)).ev *
      ∑ s ∈ range m, (X (j + 1 + n * s)).ev * (Y (j + 1 + n * s)).ev = Z.ev) fun c => fold n m w l X Y Z (k c) := by
  have hq : 31 ≤ q := by unfold q; omega
  set hP : K[X] := ∑ s ∈ range m, through n X s * through n Y s with hhP
  have hev : ∀ r : Ext Fq, hP.eval r.ev = ∑ s ∈ range m, (interpolate n (fun j => X (j + n * s)) r).ev *
      (interpolate n (fun j => Y (j + n * s)) r).ev := fun r => by
    simp only [hhP, eval_finsetSum, eval_mul, through, ev_interpolate]
  have hdeg : hP.natDegree ≤ 2 * n - 2 := natDegree_sum_le_of_forall_le _ _ fun s _ => natDegree_mul_le.trans (by
    have := through_natDegree (by omega : n ≤ q) X s; have := through_natDegree (by omega : n ≤ q) Y s; omega)
  let g (o : List Fq) (u : ℕ) : Ext Fq := fun c => held (o.getD (16 * u + c) 0) (l u c)
  let h' (o : List Fq) (u : ℕ) : Ext Fq := if u = 0 then Z - ∑ j ∈ range (n - 1), (w (j + 1)).act (g o j) else g o (u - 1)
  let hP' (o : List Fq) : K[X] := Lagrange.interpolate (range (2 * n - 1)) (Nat.cast : ℕ → K) fun u => (h' o u).ev
  refine safe_sum (Q := fun o => hP = hP' o) (fun o => ?_) fun o hl he => ?_
  · have hd' : (hP' o).natDegree ≤ 2 * n - 2 := by
      have := Lagrange.degree_interpolate_le (fun u => (h' o u).ev) (cast_K_injOn (by omega : 2 * n - 1 ≤ q))
      rw [card_range] at this
      exact natDegree_le_iff_degree_le.2 this
    by_cases he : hP = hP' o
    · exact safe_coin (fun r => hk r (interpolate (2 * n - 1) (h' o) r)) ∅ (by simp) fun _ _ _ => he
    · obtain ⟨T, hT, hm⟩ := exists_roots_ext (sub_ne_zero.2 he) ((natDegree_sub_le _ _).trans (max_le hdeg hd'))
      refine safe_coin (fun r => hk r (interpolate (2 * n - 1) (h' o) r)) T (by omega) fun r hr hQ => (hr (hm r ?_)).elim
      rw [eval_sub, hev, hQ, ev_interpolate, sub_self]
  · have node : ∀ u < 2 * n - 1, hP.eval (u : K) = (h' o u).ev := fun u hu => by
      rw [he]; exact Lagrange.eval_interpolate_at_node _ (cast_K_injOn (by omega)) (mem_range.2 hu)
    have cast : ∀ u : ℕ, (Ext.of (u : Fq)).ev = (u : K) := fun u => by simp
    have small : ∀ j < n, hP.eval (j : K) = ∑ s ∈ range m, (X (j + n * s)).ev * (Y (j + n * s)).ev := fun j hj => by
      rw [← cast, hev]
      exact sum_congr rfl fun s _ => by rw [interpolate_node (by omega) hj, interpolate_node (by omega) hj]
    constructor
    · have h0 := node 0 (by omega)
      rw [small 0 (by omega)] at h0
      simp only [h', if_true, Ext.ev_sub, Ext.ev_sum, Ext.ev_act, zero_add] at h0
      rw [h0, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [← small (j + 1) (by omega), node (j + 1) (by omega)]
      simp [h']
    · refine eq_blocks (by rw [hl, length_blocks]) fun u hu c => ?_
      have h1 := node (u + 1) (by omega)
      rw [← cast, hev] at h1
      have h2 : (∑ s ∈ range m, (interpolate n (fun j => X (j + n * s)) (.of ((u + 1 : ℕ) : Fq))).mul
          (interpolate n (fun j => Y (j + n * s)) (.of ((u + 1 : ℕ) : Fq)))) = g o u :=
        Ext.ev_injective (by simpa [h'] using h1)
      rw [Pi.sub_apply]
      beta_reduce
      rw [h2]
      simp [g, held]
end Gyre.Engine.Sound
