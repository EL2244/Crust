import SelfTarget.RareA
/-! Trees: functions against injections, and rare values. -/
namespace Threshold.Target
open Skel Skel.Dist Classical
variable {T V : Type}

def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + k
theorem tri_mono {k k' : Nat} (h : k ≤ k') : tri k ≤ tri k' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)
theorem tri_cast (k : Nat) : (tri k : Rat) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp [tri]; grind
  | succ k ih => rw [tri, Rat.natCast_add, ih, Rat.natCast_add]; simp only [Rat.natCast_ofNat]; grind
theorem lsum_sub_list {U u : List V} (hU : U.Nodup) (all : ∀ v, v ∈ U) (hu : u.Nodup) (ψ : V → Rat) :
    lsum U (fun v => if v ∈ u then ψ v else 0) = lsum u ψ := by
  rw [lsum_congr (g := fun v => lsum u fun w => if w = v then ψ w else 0) fun v _ => ?_, lsum_comm]
  · exact lsum_congr fun w _ => (lsum_ite_eq hU (all w) fun _ => ψ w)
  · by_cases m : v ∈ u
    · rw [if_pos m, ← lsum_ite_eq hu m ψ]
      refine lsum_congr fun w _ => ?_
      by_cases e : v = w
      · rw [if_pos e, if_pos e.symm]
      · rw [if_neg e, if_neg (Ne.symm e)]
    · rw [if_neg m, lsum_congr (g := fun _ => 0) fun w hw => if_neg fun e : w = v => m (e ▸ hw), lsum_zero]
theorem mul_le_l {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := Rat.mul_le_mul_of_nonneg_left h hc

theorem tree_switch {U : List V} (hU : U.Nodup) (all : ∀ v, v ∈ U) (v₀ : V) {k : Nat} {c : Rat} {f : (T → V) → Rat}
    (h : Tree k c f) : ∀ (l : List T) (u : List V) (j : Nat), u.Nodup → l.length ≤ u.length → u.length + j = U.length →
      (prodF (fun _ => unif U) (fun _ => v₀) l).E f ≤ (inj v₀ l u).E f + c * (((k * j + tri k : Nat) : Rat) * (U.length : Rat)⁻¹) := by
  have i0 : (0 : Rat) ≤ (U.length : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  have up : ∀ {a b : Nat} {c c' : Rat}, a ≤ b → 0 ≤ c → c ≤ c' →
      c * ((a : Rat) * (U.length : Rat)⁻¹) ≤ c' * ((b : Rat) * (U.length : Rat)⁻¹) := fun h c0 hc =>
    mul_le_mul' hc (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) i0) c0 (Rat.mul_nonneg Rat.natCast_nonneg i0)
  refine Tree.ind (P := fun k c f => ∀ (l : List T) (u : List V) (j : Nat), u.Nodup → l.length ≤ u.length → u.length + j = U.length →
      (prodF (fun _ => unif U) (fun _ => v₀) l).E f ≤ (inj v₀ l u).E f + c * (((k * j + tri k : Nat) : Rat) * (U.length : Rat)⁻¹))
    (fun k c x h0 hc l u j _ hl _ => ?_) (fun k c c' f g _ _ a b l u j hu hl hj => ?_)
    (fun k k' c c' f t a hk hc l u j hu hl hj => ?_) (fun k c x g t a l u j hu hl hj => ?_) h
  · have a := E_le_const (prodF (fun _ => unif U) (fun _ : T => v₀) l) (f := fun _ => x) h0 fun _ _ => Rat.le_refl
    have b := Rat.mul_nonneg (Rat.le_trans h0 hc) (Rat.mul_nonneg (Rat.natCast_nonneg (a := k * j + tri k)) i0)
    rw [E_const (inj v₀ l u), inj_mass v₀ l u hl]
    grind
  · have a := a l u j hu hl hj
    have b := b l u j hu hl hj
    rw [E_add, E_add]
    grind
  · have b := t.bounds fun _ => v₀
    have := up (Nat.add_le_add (Nat.mul_le_mul_right j hk) (tri_mono hk)) (Rat.le_trans b.1 b.2) hc
    have := a l u j hu hl hj
    grind
  · have c0 : 0 ≤ c := have b := (t v₀).bounds fun _ => v₀; Rat.le_trans b.1 b.2
    by_cases hx : x ∈ l
    · rw [prod_pull _ _ hx, inj_pull _ hx hu]
      simp only [setAt_self]
      have lp : 0 < l.length := List.length_pos_of_mem hx
      generalize hA : (fun v => (prodF (fun _ => unif U) (fun _ => v₀) (l.erase x)).E fun F => g v (setAt F x v)) = A
      generalize hB : (fun v => (inj v₀ (l.erase x) (u.erase v)).E fun F => g v (setAt F x v)) = B
      generalize hD : c * (((k * (j + 1) + tri k : Nat) : Rat) * (U.length : Rat)⁻¹) = D
      have D0 : 0 ≤ D := hD ▸ Rat.mul_nonneg c0 (Rat.mul_nonneg Rat.natCast_nonneg i0)
      have a1 : ∀ v ∈ u, A v ≤ B v + D := fun v hv => by
        subst hA hB hD
        exact a v _ _ (j + 1) (hu.erase v) (by rw [List.length_erase_of_mem hx, List.length_erase_of_mem hv]; omega)
          (by have := List.length_pos_of_mem hv; rw [List.length_erase_of_mem hv]; omega)
      have a2 : ∀ v, A v ≤ c := fun v => by subst hA; exact E_le_const _ c0 fun F _ => ((t v).bounds F).2
      have b0 : 0 ≤ lsum u B := lsum_nonneg fun v _ => by subst hB; exact E_nonneg _ fun F => ((t v).bounds F).1
      have s1 : lsum U A ≤ lsum U fun v => c + if v ∈ u then B v + D - c else 0 := lsum_le fun v _ => by
        by_cases m : v ∈ u
        · have := a1 v m; rw [if_pos m]; grind
        · have := a2 v; rw [if_neg m]; grind
      rw [lsum_add, lsum_const, lsum_sub_list hU all hu, lsum_sub, lsum_add, lsum_const, lsum_const] at s1
      rw [E_unif, E_unif]
      have e : ((( k + 1) * j + tri (k + 1) : Nat) : Rat) = (k * (j + 1) + tri k : Nat) + j := by
        rw [← Rat.natCast_add]; refine congrArg _ ?_; rw [tri, Nat.add_mul, Nat.mul_add]; omega
      have en : (U.length : Rat) = u.length + j := by rw [← hj, Rat.natCast_add]
      have mp : (0 : Rat) < u.length := Rat.natCast_pos.2 (by omega)
      have j0 : (0 : Rat) ≤ j := Rat.natCast_nonneg
      have np : (0 : Rat) < U.length := by grind
      have mi : (u.length : Rat) * (u.length : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
      have ni : (U.length : Rat) * (U.length : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
      have m0 : (0 : Rat) ≤ (u.length : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
      rw [e, Rat.add_mul, Rat.mul_add, hD]
      generalize (U.length : Rat)⁻¹ = r at *
      generalize (u.length : Rat)⁻¹ = r' at *
      generalize lsum U A = sA at *
      generalize lsum u B = sB at *
      generalize (U.length : Rat) = n at *
      generalize (u.length : Rat) = m at *
      generalize (j : Rat) = j at *
      have t1 := mul_le_l s1 i0
      have t2 : r ≤ r' := by
        have := Rat.mul_nonneg j0 (Rat.mul_nonneg i0 m0)
        have z : r' = r' * (n * r) := by rw [ni, Rat.mul_one]
        have z' : r = r * (m * r') := by rw [mi, Rat.mul_one]
        subst en; grind
      have t3 := Rat.mul_le_mul_of_nonneg_right t2 b0
      have t4 := Rat.mul_nonneg (Rat.mul_nonneg j0 i0) D0
      have t5 : D = (n * r) * D := by rw [ni, Rat.one_mul]
      subst en
      grind
    · rw [prod_out _ _ hx, inj_out _ hx]
      simp only [setAt_self]
      have := a v₀ l u j hu hl hj
      have := up (a := k * j + tri k) (b := (k + 1) * j + tri (k + 1))
        (Nat.add_le_add (Nat.mul_le_mul_right j (Nat.le_succ k)) (tri_mono (Nat.le_succ k))) c0 Rat.le_refl
      grind

theorem good_set {p : V → Bool} {F : T → V} (h : ∀ y, p (F y) = false) (x : T) {v : V} (hv : p v = false) (y : T) :
    p (setAt F x v y) = false := by
  unfold setAt; split
  · exact hv
  · exact h y
theorem tree_rare (D : Dist V) (p : V → Bool) {ε : Rat} (hp : D.Pr p ≤ ε) {v₀ : V} (hv : p v₀ = false) {k : Nat} {c : Rat}
    {f : (T → V) → Rat} (h : Tree k c f) : ∀ l : List T, (∀ F, (∀ x, p (F x) = false) → f F = 0) →
      (prodF (fun _ => D) (fun _ => v₀) l).E f ≤ c * (k * ε) := by
  have e0 : 0 ≤ ε := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) hp
  have up : ∀ {a b : Nat} {c c' : Rat}, a ≤ b → 0 ≤ c → c ≤ c' → c * ((a : Rat) * ε) ≤ c' * ((b : Rat) * ε) := fun h c0 hc =>
    mul_le_mul' hc (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) e0) c0 (Rat.mul_nonneg Rat.natCast_nonneg e0)
  refine Tree.ind (P := fun k c f => ∀ l : List T, (∀ F, (∀ x, p (F x) = false) → f F = 0) →
      (prodF (fun _ => D) (fun _ => v₀) l).E f ≤ c * (k * ε))
    (fun k c x h0 hc l z => ?_) (fun k c c' f g tf tg a b l z => ?_)
    (fun k k' c c' f t a hk hc l z => ?_) (fun k c x g t a l z => ?_) h
  · have : x = 0 := z (fun _ => v₀) fun _ => hv
    subst this
    rw [E_zero]
    exact Rat.mul_nonneg hc (Rat.mul_nonneg Rat.natCast_nonneg e0)
  · have a := a l fun F hF => by have := z F hF; have := (tf.bounds F).1; have := (tg.bounds F).1; grind
    have b := b l fun F hF => by have := z F hF; have := (tf.bounds F).1; have := (tg.bounds F).1; grind
    rw [E_add]
    grind
  · have b := t.bounds fun _ => v₀
    exact Rat.le_trans (a l z) (up hk (Rat.le_trans b.1 b.2) hc)
  · have c0 : 0 ≤ c := have b := (t v₀).bounds fun _ => v₀; Rat.le_trans b.1 b.2
    have ok : ∀ v l, p v = false → (prodF (fun _ => D) (fun _ => v₀) l).E (fun F => g v (setAt F x v)) ≤ c * (k * ε) :=
      fun v l hv => a v l fun F hF => by
        have := z _ (good_set hF x hv)
        simpa only [setAt_self] using this
    by_cases hx : x ∈ l
    · rw [prod_pull _ _ hx]
      simp only [setAt_self]
      have k0 := Rat.mul_nonneg c0 (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) e0)
      refine Rat.le_trans (E_mono _ (g := fun v => c * ind (p v) + c * (k * ε)) fun v => ?_) ?_
      · cases q : p v
        · have := ok v (l.erase x) q; simp only [ind_false]; grind
        · have := E_le_const (prodF (fun _ => D) (fun _ => v₀) (l.erase x)) c0 fun F _ => ((t v).bounds F).2
          simp only [ind_true]; grind
      · have b := E_le_const D (f := fun _ => c * (k * ε)) k0 fun _ _ => Rat.le_refl
        have d := mul_le_l hp c0
        rw [E_add, E_mul_left, Rat.natCast_add]
        unfold Pr at d
        simp only [Rat.natCast_ofNat]
        grind
    · rw [prod_out _ _ hx]
      simp only [setAt_self]
      exact Rat.le_trans (ok v₀ l hv) (up (Nat.le_succ k) c0 Rat.le_refl)
end Threshold.Target
