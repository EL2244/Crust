import Model.Reject.Wick
import Model.Reject.Kappa
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace MuAux
open KapAux

variable {n k p : Nat} {A : Nat → Nat → ℝ}

noncomputable def ps (n k : Nat) (A : Nat → Nat → ℝ) (φ : List Nat → ℝ) (w : List Nat) : ℝ := evenI n w * ab (hat k A φ w)
noncomputable def c2 (k : Nat) (A : Nat → Nat → ℝ) (i : Nat) (φ : List Nat → ℝ) : List Nat → ℝ :=
  contr k (A i) (contr k (A i) φ)
def ins (i c : Nat) (ws : Nat → List Nat) : Nat → List Nat := upd ws c (i :: ws c)
noncomputable def PP (n k : Nat) (A : Nat → Nat → ℝ) (p : Nat) (φ : Nat → List Nat → ℝ) (ws : Nat → List Nat) : ℝ :=
  prodTo p (fun l => ps n k A (φ l) (ws l))
noncomputable def oth (n k : Nat) (A : Nat → Nat → ℝ) (p : Nat) (φ : Nat → List Nat → ℝ) (ws : Nat → List Nat) (l : Nat) : ℝ :=
  prodTo p (upd (fun l' => ps n k A (φ l') (ws l')) l 1)

theorem evenI_nonneg (n : Nat) (w : List Nat) : 0 ≤ evenI n w := by
  rcases parI_01 n (fun _ => 0) w with e | e <;> rw [evenI, e] <;> grind
theorem ps_nonneg (φ : List Nat → ℝ) (w : List Nat) : 0 ≤ ps n k A φ w := mul_nonneg' (evenI_nonneg n w) (ab_nonneg _)
theorem sym_ab {φ : List Nat → ℝ} (h : Sym φ) : Sym (fun w => ab (φ w)) := fun u u' e => by
  show ab (φ u) = ab (φ u'); rw [h u u' e]
theorem sym_ps {φ : List Nat → ℝ} (h : Sym φ) : Sym (ps n k A φ) := (sym_parI n _).mul (sym_ab (h.hat k A))
theorem sym_c2 {φ : List Nat → ℝ} (h : Sym φ) (i : Nat) : Sym (c2 k A i φ) := (h.contr k _).contr k _
theorem sym_erase {H : List Nat → ℝ} (h : Sym H) (i : Nat) : Sym (fun w => H (w.erase i)) :=
  fun _ _ e => h _ _ (e.erase i)
theorem oth_nonneg (φ : Nat → List Nat → ℝ) (ws : Nat → List Nat) (l : Nat) : 0 ≤ oth n k A p φ ws l :=
  prodTo_nonneg (fun j _ => by
    by_cases e : j = l
    · subst e; rw [upd_self]; grind
    · rw [upd_ne _ _ e]; exact ps_nonneg _ _)

theorem upd_twice {α : Type} (y : Nat → α) (l : Nat) (a b : α) : upd (upd y l a) l b = upd y l b := by
  funext j
  by_cases e : j = l
  · subst e; rw [upd_self, upd_self]
  · rw [upd_ne _ _ e, upd_ne _ _ e, upd_ne _ _ e]
theorem upd_same {α : Type} (y : Nat → α) (l : Nat) : upd y l (y l) = y := by
  funext j
  by_cases e : j = l
  · subst e; rw [upd_self]
  · rw [upd_ne _ _ e]
theorem upd_comm {α : Type} (y : Nat → α) {l l' : Nat} (h : l ≠ l') (a b : α) :
    upd (upd y l a) l' b = upd (upd y l' b) l a := by
  funext j
  unfold upd
  by_cases e : j = l <;> by_cases e' : j = l' <;> simp [e, e'] <;> omega
theorem upd_two (rs : Nat → Nat) (l r : Nat) : (fun j => 2 * upd rs l r j) = upd (fun j => 2 * rs j) l (2 * r) := by
  funext j
  by_cases e : j = l
  · subst e; rw [upd_self, upd_self]
  · rw [upd_ne _ _ e, upd_ne _ _ e]
theorem ins_comm (i a c : Nat) (ws : Nat → List Nat) : ins i a (ins i c ws) = ins i c (ins i a ws) := by
  by_cases e : a = c
  · rw [e]
  · unfold ins
    rw [upd_ne _ _ e, upd_ne _ _ (Ne.symm e), upd_comm ws (Ne.symm e)]

theorem PP_upd {l : Nat} (hl : l < p) (φ : Nat → List Nat → ℝ) (φ' : List Nat → ℝ) (ws : Nat → List Nat) (w : List Nat) :
    PP n k A p (upd φ l φ') (upd ws l w) = ps n k A φ' w * oth n k A p φ ws l := by
  rw [PP, prodTo_upd hl, upd_self, upd_self, oth]
  congr 2; funext j
  by_cases e : j = l
  · subst e; rw [upd_self, upd_self]
  · rw [upd_ne _ _ e, upd_ne _ _ e, upd_ne _ _ e, upd_ne _ _ e]
theorem PP_upd' {l : Nat} (hl : l < p) (φ : Nat → List Nat → ℝ) (ws : Nat → List Nat) (w : List Nat) :
    PP n k A p φ (upd ws l w) = ps n k A (φ l) w * oth n k A p φ ws l := by
  rw [← PP_upd hl φ (φ l), upd_same]

theorem half {i : Nat} (hi : i < n) (m : Nat) {φ H : List Nat → ℝ} (hφ : Sym φ) (hH : Sym H) (h0 : ∀ w, 0 ≤ H w) :
    sumVec n (m + 1) (fun w => ps n k A φ (i :: w) * H w)
      ≤ ((m : ℝ) + 1) * sumVec n m (fun w => ps n k A (c2 k A i φ) w * H (i :: w)) := by
  have hs : Sym (fun w => evenI n (w.erase i) * (ab (hat k A (contr k (A i) φ) w) * H w)) :=
    (sym_erase (sym_parI n _) i).mul ((sym_ab ((hφ.contr k _).hat k A)).mul hH)
  have e := sum_count hi m hs
  have e2 : sumVec n m (fun w => evenI n ((i :: w).erase i) * (ab (hat k A (contr k (A i) φ) (i :: w)) * H (i :: w)))
      = sumVec n m (fun w => ps n k A (c2 k A i φ) w * H (i :: w)) :=
    sumVec_congr (fun w _ _ => by rw [List.erase_cons_head, ps, Semiring.mul_assoc]; rfl)
  rw [← e2, ← e]
  apply sumVec_mono; intro w _ _
  have := mul_le_right (mul_nonneg' (ab_nonneg (hat k A (contr k (A i) φ) w)) (h0 w)) (evenI_cons_le hi w)
  show evenI n (i :: w) * ab (hat k A (contr k (A i) φ) w) * H w ≤ _
  grind

theorem peel1 {i : Nat} (hi : i < n) (m : Nat) {φ H : List Nat → ℝ} (hφ : Sym φ) (hH : Sym H) (h0 : ∀ w, 0 ≤ H w) :
    sumVec n (m + 2) (fun w => ps n k A φ w * (((w.count i : Nat) : ℝ) * H (w.erase i)))
      ≤ ((m : ℝ) + 2) * ((m : ℝ) + 1) * sumVec n m (fun w => ps n k A (c2 k A i φ) w * H (i :: w)) := by
  have e := sum_count hi (m + 1) ((sym_ps (n := n) (k := k) (A := A) hφ).mul (sym_erase hH i))
  have e1 : sumVec n (m + 2) (fun w => ps n k A φ w * (((w.count i : Nat) : ℝ) * H (w.erase i)))
      = sumVec n (m + 1 + 1) (fun w => ((w.count i : Nat) : ℝ) * (ps n k A φ w * H (w.erase i))) :=
    sumVec_congr (fun w _ _ => by grind)
  have e2 : sumVec n (m + 1) (fun w => ps n k A φ (i :: w) * H ((i :: w).erase i))
      = sumVec n (m + 1) (fun w => ps n k A φ (i :: w) * H w) :=
    sumVec_congr (fun w _ _ => by rw [List.erase_cons_head])
  rw [e1, e, e2, Noise.cast_add, Noise.cast_one]
  have m0 := Noise.cast_nonneg (K := ℝ) m
  have := mul_le_left (show (0 : ℝ) ≤ (m : ℝ) + 1 + 1 by grind) (half (k := k) (A := A) hi m hφ hH h0)
  grind

theorem peel0 (m : Nat) {φ H : List Nat → ℝ} (hφ : Sym φ) (hH : Sym H) (h0 : ∀ w, 0 ≤ H w) :
    sumVec n (m + 2) (fun w => ps n k A φ w * H w)
      ≤ ((m : ℝ) + 1) * sumTo n (fun i => sumVec n m (fun w => ps n k A (c2 k A i φ) w * H (i :: i :: w))) := by
  rw [sumVec_succ, ← sumTo_mul_left]
  exact sumTo_le (fun i hi => half hi m hφ (hH.cons i) (fun w => h0 _))

def Fair (l : Nat) (G : (Nat → List Nat) → ℝ) : Prop := (∀ ws, 0 ≤ G ws) ∧ ∀ ws, Sym (fun w => G (upd ws l w))

theorem sumWs_le {ms : Nat → Nat} {F G : (Nat → List Nat) → ℝ} (h : ∀ ws, F ws ≤ G ws) : sumWs n p ms F ≤ sumWs n p ms G :=
  (pos_sumWs n p ms).mono F G h

theorem mpeel1 {i l r : Nat} (hi : i < n) (hl : l < p) {rs : Nat → Nat} (hr : rs l = r + 1) {φ : Nat → List Nat → ℝ}
    (hφ : Sym (φ l)) {G : (Nat → List Nat) → ℝ} (hG : Fair l G) :
    sumWs n p (fun j => 2 * rs j)
        (fun ws => PP n k A p φ ws * ((((ws l).count i : Nat) : ℝ) * G (upd ws l ((ws l).erase i))))
      ≤ (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1) * sumWs n p (fun j => 2 * upd rs l r j)
        (fun ws => PP n k A p (upd φ l (c2 k A i (φ l))) ws * G (ins i l ws)) := by
  rw [sumWs_pull hl, upd_two, sumWs_pull hl (upd _ l (2 * r)), upd_twice, upd_self, ← (pos_sumWs n p _).smul]
  apply sumWs_le; intro ws
  have h := peel1 (k := k) (A := A) hi (2 * r) hφ (hG.2 ws) (fun w => hG.1 _)
  have h' := mul_le_left (oth_nonneg (n := n) (k := k) (A := A) (p := p) φ ws l) h
  rw [← sumVec_mul_left, Noise.cast_mul, Noise.cast_lit 2] at h'
  have e1 : sumVec n (2 * rs l) (fun w => PP n k A p φ (upd ws l w) *
        (((upd ws l w l).count i : Nat) * G (upd (upd ws l w) l ((upd ws l w l).erase i))))
      = sumVec n (2 * r + 2) (fun w => oth n k A p φ ws l *
        (ps n k A (φ l) w * (((w.count i : Nat) : ℝ) * G (upd ws l (w.erase i))))) := by
    rw [hr, show 2 * (r + 1) = 2 * r + 2 by omega]
    exact sumVec_congr (fun w _ _ => by rw [PP_upd' hl, upd_self, upd_twice]; grind)
  have e2 : sumVec n (2 * r) (fun w => PP n k A p (upd φ l (c2 k A i (φ l))) (upd ws l w) * G (ins i l (upd ws l w)))
      = oth n k A p φ ws l * sumVec n (2 * r) (fun w => ps n k A (c2 k A i (φ l)) w * G (upd ws l (i :: w))) := by
    rw [← sumVec_mul_left]
    exact sumVec_congr (fun w _ _ => by rw [PP_upd hl, ins, upd_self, upd_twice]; grind)
  show sumVec n (2 * rs l) _ ≤ _ * sumVec n (2 * r) _
  rw [e1, e2]
  grind

theorem mpeel1_zero {i l : Nat} (hl : l < p) {rs : Nat → Nat} (hr : rs l = 0) (φ : Nat → List Nat → ℝ)
    (G : (Nat → List Nat) → ℝ) :
    sumWs n p (fun j => 2 * rs j)
      (fun ws => PP n k A p φ ws * ((((ws l).count i : Nat) : ℝ) * G (upd ws l ((ws l).erase i)))) ≤ 0 := by
  rw [← lin_zero (pos_sumWs n p (fun j => 2 * rs j)).toLinExp]
  apply sumWs_mono; intro ws h _
  have : ws l = [] := List.eq_nil_of_length_eq_zero (by have := (h l hl).1; simp only [hr] at this; omega)
  rw [this, List.count_nil, Noise.cast_zero]; grind

theorem mpeel0 {a r : Nat} (ha : a < p) {rs : Nat → Nat} (hr : rs a = r + 1) {φ : Nat → List Nat → ℝ}
    (hφ : Sym (φ a)) {G : (Nat → List Nat) → ℝ} (hG : Fair a G) :
    sumWs n p (fun j => 2 * rs j) (fun ws => PP n k A p φ ws * G ws)
      ≤ (2 * (r : ℝ) + 1) * sumTo n (fun i => sumWs n p (fun j => 2 * upd rs a r j)
        (fun ws => PP n k A p (upd φ a (c2 k A i (φ a))) ws * G (ins i a (ins i a ws)))) := by
  rw [← lin_sumTo (pos_sumWs n p _).toLinExp, sumWs_pull ha, upd_two, sumWs_pull ha (upd _ a (2 * r)), upd_twice, upd_self,
    ← (pos_sumWs n p _).smul]
  apply sumWs_le; intro ws
  have h := peel0 (n := n) (k := k) (A := A) (2 * r) hφ (hG.2 ws) (fun w => hG.1 _)
  have h' := mul_le_left (oth_nonneg (n := n) (k := k) (A := A) (p := p) φ ws a) h
  rw [← sumVec_mul_left, Noise.cast_mul, Noise.cast_lit 2] at h'
  have e1 : sumVec n (2 * rs a) (fun w => PP n k A p φ (upd ws a w) * G (upd ws a w))
      = sumVec n (2 * r + 2) (fun w => oth n k A p φ ws a * (ps n k A (φ a) w * G (upd ws a w))) := by
    rw [hr, show 2 * (r + 1) = 2 * r + 2 by omega]
    exact sumVec_congr (fun w _ _ => by rw [PP_upd' ha]; grind)
  have e2 : sumVec n (2 * r) (fun w => sumTo n (fun i =>
        PP n k A p (upd φ a (c2 k A i (φ a))) (upd ws a w) * G (ins i a (ins i a (upd ws a w)))))
      = oth n k A p φ ws a * sumTo n (fun i =>
        sumVec n (2 * r) (fun w => ps n k A (c2 k A i (φ a)) w * G (upd ws a (i :: i :: w)))) := by
    rw [lin_sumTo (pos_sumVec n (2 * r)).toLinExp n (fun i w =>
      PP n k A p (upd φ a (c2 k A i (φ a))) (upd ws a w) * G (ins i a (ins i a (upd ws a w)))), ← sumTo_mul_left]
    apply sumTo_congr; intro i _
    rw [← sumVec_mul_left]
    exact sumVec_congr (fun w _ _ => by
      rw [PP_upd ha, ins, ins, upd_self, upd_self, upd_twice, upd_twice]; grind)
  show sumVec n (2 * rs a) _ ≤ _ * sumVec n (2 * r) _
  rw [e1, e2]
  grind

theorem fair_Gam (l : Nat) : Fair l (Gam n p) :=
  ⟨Gam_nonneg n p, fun ws u u' e => Gam_perm (fun j _ => by
    by_cases c : j = l
    · subst c; rw [upd_self, upd_self]; exact e
    · rw [upd_ne _ _ c, upd_ne _ _ c])⟩

theorem fair_ins (i a l : Nat) : Fair l (fun ws => Gam n p (ins i a ws)) :=
  ⟨fun _ => Gam_nonneg n p _, fun ws u u' e => Gam_perm (fun j _ => by
    have h : (upd ws l u j).Perm (upd ws l u' j) := by
      by_cases c : j = l
      · subst c; rw [upd_self, upd_self]; exact e
      · rw [upd_ne _ _ c, upd_ne _ _ c]
    unfold ins
    by_cases c : j = a
    · subst c; rw [upd_self, upd_self]; exact h.cons i
    · rw [upd_ne _ _ c, upd_ne _ _ c]; exact h)⟩

theorem Gam_open {i c a : Nat} (hi : i < n) (hc : c < p) (ha : a < p) (ws : Nat → List Nat) :
    Gam n p (ins i c (ins i a ws)) = (if c = a then 0 else Gam n p ws) + sumTo p (fun l => if l = c then 0 else
      (((ws l).count i : Nat) : ℝ) * Gam n p (ins i a (upd ws l ((ws l).erase i)))) := by
  rw [Gam_rec (ws := ins i c (ins i a ws)) (w := ins i a ws c) hc hi (upd_self _ _ _)]
  have e0 : upd (ins i c (ins i a ws)) c (ins i a ws c) = ins i a ws := upd_upd _ _ _
  rw [e0]
  have e1 : (if c = a then 0 else Gam n p ws) = sumTo p (fun l => if l = a ∧ l ≠ c then Gam n p ws else 0) := by
    rw [sumTo_single p a _ ha (fun j _ hj => if_neg (fun h => hj h.1))]
    by_cases e : c = a
    · rw [if_pos e, if_neg (fun h => h.2 e.symm)]
    · rw [if_neg e, if_pos ⟨rfl, Ne.symm e⟩]
  rw [e1, ← sumTo_add]
  apply sumTo_congr; intro l hl
  by_cases e : l = c
  · rw [if_pos e, if_pos e, if_neg (fun h => h.2 e)]; grind
  rw [if_neg e, if_neg e, show ins i c (ins i a ws) l = ins i a ws l from upd_ne _ _ e]
  by_cases e' : l = a
  · subst e'
    rw [if_pos ⟨rfl, e⟩, show ins i l ws l = i :: ws l from upd_self _ _ _, List.count_cons_self, List.erase_cons_head,
      show upd (ins i l ws) l (ws l) = ws from upd_upd _ _ _, Noise.cast_add, Noise.cast_one]
    by_cases m : i ∈ ws l
    · have : Gam n p (ins i l (upd ws l ((ws l).erase i))) = Gam n p ws := Gam_perm (fun j _ => by
        unfold ins
        by_cases c' : j = l
        · subst c'; rw [upd_self, upd_self]; exact (List.perm_cons_erase m).symm
        · rw [upd_ne _ _ c', upd_ne _ _ c'])
      rw [this]; grind
    · rw [List.count_eq_zero.2 m, Noise.cast_zero]; grind
  · rw [if_neg (fun h => e' h.1), show ins i a ws l = ws l from upd_ne _ _ e']
    have : upd (ins i a ws) l ((ws l).erase i) = ins i a (upd ws l ((ws l).erase i)) := by
      unfold ins
      rw [upd_ne _ _ (Ne.symm e'), upd_comm ws (Ne.symm e')]
    rw [this]; grind

noncomputable def Cl (n k : Nat) (A : Nat → Nat → ℝ) (p : Nat) (rs : Nat → Nat) (φ : Nat → List Nat → ℝ) : ℝ :=
  sumWs n p (fun j => 2 * rs j) (fun ws => PP n k A p φ ws * Gam n p ws)
noncomputable def Op (n k : Nat) (A : Nat → Nat → ℝ) (p : Nat) (rs : Nat → Nat) (φ : Nat → List Nat → ℝ) (i c a : Nat) : ℝ :=
  sumWs n p (fun j => 2 * rs j) (fun ws => PP n k A p φ ws * Gam n p (ins i c (ins i a ws)))

theorem Op_le {i c a : Nat} (hi : i < n) (hc : c < p) (ha : a < p) (rs : Nat → Nat) {φ : Nat → List Nat → ℝ}
    (hφ : ∀ l, l < p → Sym (φ l)) (B : Nat → ℝ) (hB0 : ∀ l, l < p → 0 ≤ B l)
    (hB : ∀ l r, l < p → l ≠ c → rs l = r + 1 → (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1)
      * Op n k A p (upd rs l r) (upd φ l (c2 k A i (φ l))) i l a ≤ B l) :
    Op n k A p rs φ i c a ≤ (if c = a then 0 else Cl n k A p rs φ) + sumTo p (fun l => if l = c then 0 else B l) := by
  have L := (pos_sumWs n p (fun j => 2 * rs j)).toLinExp
  have e : Op n k A p rs φ i c a = (if c = a then 0 else Cl n k A p rs φ) + sumTo p (fun l =>
      sumWs n p (fun j => 2 * rs j) (fun ws => PP n k A p φ ws * (if l = c then 0 else
        (((ws l).count i : Nat) : ℝ) * Gam n p (ins i a (upd ws l ((ws l).erase i)))))) := by
    rw [← lin_sumTo L]
    have e1 : (if c = a then 0 else Cl n k A p rs φ)
        = sumWs n p (fun j => 2 * rs j) (fun ws => PP n k A p φ ws * (if c = a then 0 else Gam n p ws)) := by
      by_cases h : c = a
      · simp only [if_pos h, Semiring.mul_zero]; exact (lin_zero L).symm
      · simp only [if_neg h]; rfl
    rw [e1, ← L.add, Op]
    congr 1; funext ws
    rw [Gam_open hi hc ha, sumTo_mul_left]; grind
  rw [e]
  refine OrderedAdd.add_le_add (Std.le_refl _) (sumTo_le (fun l hl => ?_))
  by_cases h : l = c
  · simp only [if_pos h, Semiring.mul_zero]; rw [lin_zero L]; exact Std.le_refl _
  simp only [if_neg h]
  cases hr : rs l with
  | zero => exact Std.le_trans (mpeel1_zero hl hr φ (fun ws => Gam n p (ins i a ws))) (hB0 l hl)
  | succ r =>
    refine Std.le_trans (mpeel1 hi hl hr (hφ l hl) (fair_ins i a l)) (Std.le_trans (Std.le_of_eq ?_) (hB l r hl h hr))
    unfold Op
    simp only [ins_comm i a l]

theorem sumWs_zero_len {ms : Nat → Nat} (c : ℝ) : ∀ {p : Nat}, (∀ l, l < p → ms l = 0) → sumWs n p ms (fun _ => c) = c
  | 0, _ => rfl
  | p + 1, h => by
    rw [sumWs, h p (by omega)]
    exact sumWs_zero_len c (fun l hl => h l (by omega))

end MuAux
end Rej
