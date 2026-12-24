import SelfTarget.RealA
import SelfTarget.RareB
import SelfTarget.RareC
import Oracle.Octets
/-! The value of a program in the table of its oracle: a tree, or of low degree. -/
namespace Threshold.Target
open Skel Skel.Q Skel.Dist Classical Quant
variable {X K Y α : Type} {uY : List Y}

theorem prod_off {D : Dist Y} {v₀ : Y} {l : List K} {F : K → Y} (h : (prodF (fun _ => D) (fun _ => v₀) l).Supp F) (x : K) :
    F x = v₀ ∨ D.Supp (F x) := by
  induction l generalizing F with
  | nil => rw [supp_pure h]; exact .inl rfl
  | cons y l ih =>
    obtain ⟨v, hv, h⟩ := supp_bind h
    obtain ⟨F', h', rfl⟩ := supp_map h
    unfold setAt
    split
    · exact .inr hv
    · exact ih h'
theorem deg_rare' {U : List Y} {p : Y → Bool} {ε : Rat} (hp : (unif U).Pr p ≤ ε) {v₀ : Y} (hU : v₀ ∈ U) (hv : p v₀ = false) {d : Nat}
    {f : (K → Y) → Rat} (h : Deg d f) (h01 : Test f) (h0 : ∀ F, (∀ x, p (F x) = false) → f F = 0) (l : List K) :
    (prodF (fun _ => unif U) (fun _ => v₀) l).E f ≤ 4 * (d : Rat) ^ 2 * ε := by
  have x0 : 0 ≤ (unif U).Pr p := E_nonneg _ fun _ => ind_nonneg _
  have x1 : (unif U).Pr p ≤ 1 := E_test_le_one _ (test_ind _)
  have d0 : (0 : Rat) ≤ 4 * (d : Rat) ^ 2 := Rat.mul_nonneg (by decide) (Rat.pow_nonneg Rat.natCast_nonneg)
  have zero : ∀ D : Dist Y, (∀ v, D.Supp v → p v = false) → (prodF (fun _ => D) (fun _ => v₀) l).E f ≤ 0 := fun D hD =>
    E_le_const _ Rat.le_refl fun F hF => le_of_eq' (h0 F fun x => (prod_off hF x).elim (fun e => e ▸ hv) (hD _))
  by_cases hb : U.filter p = []
  · refine Rat.le_trans (zero _ fun v m => ?_) (Rat.mul_nonneg d0 (Rat.le_trans x0 hp))
    cases q : p v
    · rfl
    · have : v ∈ U.filter p := List.mem_filter.2 ⟨supp_unif m, q⟩
      rw [hb] at this; cases this
  · have hg : (U.filter fun v => !p v) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨hU, by simp [hv]⟩)
    obtain ⟨P, a1, a2⟩ := tilt_poly hb hg v₀ h l
    have b := interp_rare a1 (fun x h0 h1 => by rw [a2 x h0 h1]; exact ⟨E_test_nonneg _ h01, E_test_le_one _ h01⟩) x0 x1
    have c : P 0 ≤ 0 := by
      rw [a2 0 Rat.le_refl (by decide)]
      refine zero _ fun v m => ?_
      have z := eq_zero_of_E_le_zero (tilt U p 0) (f := fun v => ind (p v)) (fun _ => ind_nonneg _) (by
        rw [E_tilt U p Rat.le_refl (by decide), Rat.zero_mul, Rat.zero_add,
          E_congr_supp (g := fun _ => 0) fun w hw => by
            have := (List.mem_filter.1 (supp_unif hw)).2
            cases q : p w
            · rfl
            · simp [q] at this, E_zero, Rat.mul_zero]
        all_goals exact Rat.le_refl) v m
      cases q : p v
      · rfl
      · rw [q] at z; exact absurd z (by decide)
    rw [a2 _ x0 x1, prodF_congr _ (fun _ _ => tilt_eq U p (List.ne_nil_of_mem hU)) f] at b
    have := Rat.mul_le_mul_of_nonneg_left hp d0
    grind

theorem pv_tree [DecidableEq K] {T : Prog K Y α} {q e : Nat} (h : T.Budget (fun _ => 1) q) {g : α → (K → Y) → Rat}
    (hg : ∀ a, Tree e 1 (g a)) : Tree (q + e) 1 fun t => pv t (g · t) T := by
  induction T generalizing q with
  | ret x => exact (hg x).more (by omega) Rat.le_refl
  | ask x k ih =>
    have : 1 ≤ q := h.1
    exact (Tree.read x (fun y t => pv t (g · t) (k y)) fun y => ih y (q := q - 1) (h.2 y)).more (by omega) Rat.le_refl
  | coin d k ih => exact Tree.E d zero_le_one' fun b hb => ih b (h b hb)
theorem ev_deg [DecidableEq X] (hY : Full uY) (key : X → K) {R : Reg X Y} {T : QP R X Y α} {q e j : Nat}
    (h : T.Budget (fun _ => 1) 1 q) {g : α → (K → Y) → Rat} (hg : ∀ a, Deg e (g a)) {v : (K → Y) → R.V} (hv : ∀ b, Deg j (v · b)) :
    Deg (2 * j + 2 * q + e) fun t => ev (fun p => t (key p)) (g · t) T (v t) := by
  induction T generalizing q j v with
  | ret x => exact ((Deg.lsum R.uB fun b _ => (hv b).mul (hv b)).mul (hg x)).more (by omega)
  | ask x k ih =>
    have : 1 ≤ q := h.1
    exact (Deg.read hY (key x) (φ := fun y t => ev (fun p => t (key p)) (g · t) (k y) (v t)) fun y => ih y (q := q - 1) (h.2 y) hv).more (by omega)
  | coin d k ih => exact Deg.E d fun b hb => ih b (h b hb) hv
  | meas I k ih =>
    exact Deg.lsum I.l fun o _ => ih o (h o) (v := fun t => R.app (I.M o) (v t)) fun b => Deg.lsum R.uB fun c _ => (hv c).smul _
  | qry u k ih =>
    have : 1 ≤ q := h.1
    exact (ih h.2 (j := j + 1) (v := fun t => R.orc (over u fun p => t (key p)) (v t)) fun b =>
      Deg.read hY (key (R.pt b)) (φ := fun y t => v t (R.act ((look u (R.pt b)).getD y) b)) fun _ => hv _).more (by omega)

variable {bad : Y → Bool} {β : Rat} {v₀ : Y} {q : Nat}
theorem pv_rare [i : DecidableEq K] (hb : (unif uY).Pr bad ≤ β) (hv : bad v₀ = false) {T : Prog K Y α} (h : T.Budget (fun _ => 1) q)
    (sel : α → K) (zs : List K) : ((tabs uY v₀ zs).E fun t => pv t (fun x => ind (bad (t (sel x)))) T) ≤ (q + 1) * β := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  have a := tree_rare (unif uY) bad hb hv (pv_tree h (g := fun x t => ind (bad (t (sel x)))) fun x =>
    Tree.read (k := 0) (sel x) (fun y _ => ind (bad y)) fun _ => .leaf 0 (ind_nonneg _) (ind_le_one _)) zs fun F hF => by
      simp only [hF, ind_false]
      have := pv_mul F 0 (fun _ => 0) T
      simpa only [Rat.zero_mul] using this
  rw [Rat.one_mul, Rat.natCast_add] at a
  exact a
theorem ev_rare [i : DecidableEq K] [DecidableEq X] (hY : Full uY) (hb : (unif uY).Pr bad ≤ β) (hv : bad v₀ = false) (key : X → K)
    {R : Reg X Y} {T : QP R X Y α} (h : T.Budget (fun _ => 1) 1 q) (sel : α → K) (zs : List K) :
    ((tabs uY v₀ zs).E fun t => ev (fun p => t (key p)) (fun x => ind (bad (t (sel x)))) T R.v0) ≤ 4 * (2 * (q : Rat) + 1) ^ 2 * β := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  have a := deg_rare' hb (hY.all v₀) hv (ev_deg hY key h (j := 0) (g := fun x t => ind (bad (t (sel x)))) (fun x =>
    Deg.read (d := 0) hY (sel x) (φ := fun y _ => ind (bad y)) fun _ => .const 0 _) (v := fun _ => R.v0) fun _ => .const ..)
    (fun t => ⟨ev_nonneg _ (fun _ => ind_nonneg _) _ _, R.nrm_v0 ▸ ev_le _ (fun _ => ⟨ind_nonneg _, ind_le_one _⟩) _ _⟩)
    (fun F hF => by
      simp only [hF, ind_false]
      have := ev_add (fun p => F (key p)) (fun _ : α => 0) (fun _ => 0) T R.v0
      simp only [Rat.add_zero] at this
      grind) zs
  have e : ((2 * 0 + 2 * q + (0 + 1) : Nat) : Rat) = 2 * (q : Rat) + 1 := by
    rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Rat.natCast_add, Rat.natCast_mul]; rfl
  rw [e] at a
  exact a
theorem all_bad (hY : Full uY) (y : Y) (h : ∀ v, bad v = true) (hb : (unif uY).Pr bad ≤ β) : 1 ≤ β := by
  unfold Pr at hb
  simp only [h, ind_true] at hb
  rwa [Br.unif_const hY y] at hb
theorem mean_at {T V : Type} [MM.FinT T] [MM.FinT V] [Nonempty V] (x : T) (g : V → Rat) :
    ((E2E.unifT (T → V)).E fun f => g (f x)) = (E2E.unifT V).E g := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [Orc.unifT_fun v]
  exact marginal (mass_unif (List.ne_nil_of_mem (MM.mem_univ v))) v MM.nodup_univ (MM.mem_univ x) g
end Threshold.Target
