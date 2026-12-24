import Model.Reject.Grid
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

noncomputable def prodHe (p : Nat) (ds : Nat → Nat) (y : ℝ) : ℝ := prodTo p (fun l => He 1 (ds l) y)

open Classical in
noncomputable def gam (p : Nat) (ds : Nat → Nat) : ℝ :=
  if h : ∃ L, IsLim (GSeq.std.S 1 0 (prodHe p ds)) L then Classical.choose h else 0

namespace WickAux

theorem upd_twice {α : Type} (y : Nat → α) (n : Nat) (x x' : α) : upd (upd y n x) n x' = upd y n x' := by
  funext i; unfold upd; split <;> rfl
theorem upd_comm {α : Type} (y : Nat → α) {n m : Nat} (h : n ≠ m) (x x' : α) :
    upd (upd y n x) m x' = upd (upd y m x') n x := by
  funext i; unfold upd
  by_cases h1 : i = m
  · have h2 : ¬ i = n := fun e => h (e.symm.trans h1)
    simp only [if_pos h1, if_neg h2]
  · simp only [if_neg h1]

theorem lin_S (g : GSeq) (v c : ℝ) (N : Nat) : LinExp (fun f : ℝ → ℝ => g.S v c f N) where
  add F G := by
    show g.S v c _ N = g.S v c F N + g.S v c G N
    unfold GSeq.S symSum
    rw [sumTo_congr (g := fun i : Nat => rho v (g.h N * ((((i : Int) - (g.K N : Nat) : Int)) : ℝ) - c)
        * F (g.h N * ((((i : Int) - (g.K N : Nat) : Int)) : ℝ))
      + rho v (g.h N * ((((i : Int) - (g.K N : Nat) : Int)) : ℝ) - c)
        * G (g.h N * ((((i : Int) - (g.K N : Nat) : Int)) : ℝ))) (fun i _ => by grind), sumTo_add]
    simp only [Field.div_eq_mul_inv]
    grind
  smul a F := by
    show g.S v c _ N = a * g.S v c F N
    unfold GSeq.S symSum
    rw [sumTo_congr (g := fun i : Nat => a * (rho v (g.h N * ((((i : Int) - (g.K N : Nat) : Int)) : ℝ) - c)
        * F (g.h N * ((((i : Int) - (g.K N : Nat) : Int)) : ℝ)))) (fun i _ => by grind), sumTo_mul_left]
    simp only [Field.div_eq_mul_inv]
    grind

theorem pd_congr {f f' g g' : ℝ → ℝ} (h : PD f f') (e : ∀ y, f y = g y) (e' : ∀ y, f' y = g' y) : PD g g' := by
  have a : f = g := funext e
  have b : f' = g' := funext e'
  rw [← a, ← b]; exact h

theorem prodHe_congr {p : Nat} {ds ds' : Nat → Nat} (h : ∀ l, l < p → ds l = ds' l) (y : ℝ) :
    prodHe p ds y = prodHe p ds' y := prodTo_congr (fun l hl => by rw [h l hl])

theorem prodHe_succ (p : Nat) (ds : Nat → Nat) (y : ℝ) : prodHe (p + 1) ds y = prodHe p ds y * He 1 (ds p) y := rfl

theorem pd_prodHe (p : Nat) (ds : Nat → Nat) :
    PD (prodHe p ds) (fun y => sumTo p (fun l => (ds l : ℝ) * prodHe p (upd ds l (ds l - 1)) y)) := by
  induction p with
  | zero => exact pd_congr (PD.const 1) (fun _ => rfl) (fun _ => (sumTo_zero _).symm)
  | succ p ih =>
    refine pd_congr (PD.mul ih (PD.He 1 (ds p))) (fun _ => rfl) (fun y => ?_)
    rw [sumTo_succ, prodHe_succ, upd_self, prodHe_congr (ds := upd ds p (ds p - 1)) (ds' := ds)
      (fun l hl => upd_ne _ _ (by omega)), ← sumTo_mul_right,
      sumTo_congr (f := fun l => (ds l : ℝ) * prodHe (p + 1) (upd ds l (ds l - 1)) y)
        (g := fun l => (ds l : ℝ) * prodHe p (upd ds l (ds l - 1)) y * He 1 (ds p) y)
        (fun l hl => by rw [prodHe_succ, upd_ne _ _ (show p ≠ l by omega), Semiring.mul_assoc])]
    grind

theorem prodHe_out {p a : Nat} (ha : a < p) (ds : Nat → Nat) (e : Nat) (y : ℝ) :
    prodHe p (upd ds a e) y = He 1 e y * prodTo p (upd (fun l => He 1 (ds l) y) a 1) := by
  unfold prodHe
  rw [prodTo_upd ha, upd_self]
  congr 1
  apply prodTo_congr; intro l _
  by_cases h : l = a
  · rw [h, upd_self, upd_self]
  · rw [upd_ne _ _ h, upd_ne _ _ h, upd_ne _ _ h]

theorem prodHe_rec {p a d : Nat} {ds : Nat → Nat} (ha : a < p) (h : ds a = d + 1) (y : ℝ) :
    prodHe p ds y = ((y - 0) * prodHe p (upd ds a d) y
        - 1 * sumTo p (fun l => ((upd ds a d l : Nat) : ℝ) * prodHe p (upd (upd ds a d) l (upd ds a d l - 1)) y))
      + sumTo p (fun l => (if l = a then 0 else (ds l : ℝ)) * prodHe p (upd (upd ds a d) l (ds l - 1)) y) := by
  have e0 : prodHe p ds y = prodHe p (upd ds a (d + 1)) y := prodHe_congr (fun l _ => by
    by_cases e : l = a
    · rw [e, upd_self, h]
    · rw [upd_ne _ _ e]) y
  have e1 : sumTo p (fun l => ((upd ds a d l : Nat) : ℝ) * prodHe p (upd (upd ds a d) l (upd ds a d l - 1)) y)
      = sumTo p (fun l => (if l = a then 0 else (ds l : ℝ)) * prodHe p (upd (upd ds a d) l (ds l - 1)) y
        + (if l = a then (d : ℝ) * prodHe p (upd ds a (d - 1)) y else 0)) := sumTo_congr (fun l _ => by
    by_cases e : l = a
    · rw [if_pos e, if_pos e, e, upd_self, upd_twice]; grind
    · rw [if_neg e, if_neg e, upd_ne _ _ e]; grind)
  rw [e1, sumTo_add, sumTo_single p a (fun l => if l = a then (d : ℝ) * prodHe p (upd ds a (d - 1)) y else 0) ha
    (fun i _ hi => if_neg hi), if_pos rfl, e0, prodHe_out ha, prodHe_out ha, prodHe_out ha, He_succ]
  grind

theorem step (g : GSeq) {p a d : Nat} {ds : Nat → Nat} (ha : a < p) (h : ds a = d + 1) (L : Nat → ℝ)
    (hL : ∀ l, l < p → l ≠ a → IsLim (g.S 1 0 (prodHe p (upd (upd ds a d) l (ds l - 1)))) (L l)) :
    IsLim (g.S 1 0 (prodHe p ds)) (sumTo p (fun l => if l = a then 0 else (ds l : ℝ) * L l)) := by
  have s := g.stein (pd_prodHe p (upd ds a d)) (v := 1) (by grind) 0
  have t : IsLim (fun N => sumTo p (fun l => (if l = a then 0 else (ds l : ℝ))
      * g.S 1 0 (prodHe p (upd (upd ds a d) l (ds l - 1))) N)) (sumTo p (fun l => if l = a then 0 else (ds l : ℝ) * L l)) := by
    apply lim_sumTo p (x := fun N l => (if l = a then 0 else (ds l : ℝ))
      * g.S 1 0 (prodHe p (upd (upd ds a d) l (ds l - 1))) N)
    intro l hl
    by_cases e : l = a
    · simp only [if_pos e]
      exact lim_congr (Sm.IsLim.const 0) (ev_of_forall (fun N => (Semiring.zero_mul _).symm))
    · simp only [if_neg e]
      exact Sm.IsLim.smul _ (hL l hl e)
  have u := Sm.IsLim.add s t
  rw [show (0 : ℝ) + sumTo p (fun l => if l = a then 0 else (ds l : ℝ) * L l)
    = sumTo p (fun l => if l = a then 0 else (ds l : ℝ) * L l) by grind] at u
  refine lim_congr u (ev_of_forall (fun N => ?_))
  have lin := lin_S g 1 0 N
  have k := lin.add (fun y => (y - 0) * prodHe p (upd ds a d) y
      - 1 * sumTo p (fun l => ((upd ds a d l : Nat) : ℝ) * prodHe p (upd (upd ds a d) l (upd ds a d l - 1)) y))
    (fun y => sumTo p (fun l => (if l = a then 0 else (ds l : ℝ)) * prodHe p (upd (upd ds a d) l (ds l - 1)) y))
  have k2 := lin_sumTo lin p (fun l y => (if l = a then 0 else (ds l : ℝ)) * prodHe p (upd (upd ds a d) l (ds l - 1)) y)
  have k3 : g.S 1 0 (prodHe p ds) N = g.S 1 0 _ N := congrArg (fun f => g.S 1 0 f N) (funext (prodHe_rec ha h))
  rw [k3, k, k2]
  congr 1
  exact sumTo_congr (fun l _ => (lin.smul _ _).symm)

def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | p + 1, ds => tot p ds + ds p

theorem tot_congr {p : Nat} {ds ds' : Nat → Nat} (h : ∀ l, l < p → ds l = ds' l) : tot p ds = tot p ds' := by
  induction p with
  | zero => rfl
  | succ p ih => rw [tot, tot, ih (fun l hl => h l (by omega)), h p (by omega)]

theorem tot_upd {p a : Nat} (ha : a < p) (ds : Nat → Nat) (e : Nat) : tot p (upd ds a e) + ds a = tot p ds + e := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [tot, tot]
    by_cases h : a = p
    · subst h
      rw [upd_self, tot_congr (ds := upd ds a e) (ds' := ds) (fun l hl => upd_ne _ _ (by omega))]; omega
    · have := ih (by omega)
      rw [upd_ne _ _ (show p ≠ a by omega)]; omega

theorem tot_lt {p a d l : Nat} {ds : Nat → Nat} (ha : a < p) (h : ds a = d + 1) (hl : l < p) (hne : l ≠ a) :
    tot p (upd (upd ds a d) l (ds l - 1)) < tot p ds := by
  have a1 := tot_upd ha ds d
  have a2 := tot_upd hl (upd ds a d) (ds l - 1)
  rw [upd_ne _ _ hne] at a2
  omega

theorem zero_or (p : Nat) (ds : Nat → Nat) : (∀ l, l < p → ds l = 0) ∨ ∃ a d, a < p ∧ ds a = d + 1 := by
  by_cases h : ∃ a, a < p ∧ ds a ≠ 0
  · obtain ⟨a, ha, hd⟩ := h
    exact Or.inr ⟨a, ds a - 1, ha, by omega⟩
  · exact Or.inl (fun l hl => Classical.byContradiction (fun hn => h ⟨l, hl, hn⟩))

theorem prodHe_zero {p : Nat} {ds : Nat → Nat} (h : ∀ l, l < p → ds l = 0) : prodHe p ds = fun _ => 1 := by
  funext y
  unfold prodHe
  rw [prodTo_congr (g := fun _ => (1 : ℝ)) (fun l hl => by rw [h l hl]; rfl), prodTo_one]

theorem exists_lim (p : Nat) : ∀ (s : Nat) (ds : Nat → Nat), tot p ds < s →
    ∃ L, ∀ g : GSeq, IsLim (g.S 1 0 (prodHe p ds)) L := by
  intro s
  induction s with
  | zero => intro ds h; omega
  | succ s ih =>
    intro ds hs
    rcases zero_or p ds with h | ⟨a, d, ha, h⟩
    · exact ⟨1, fun g => by rw [prodHe_zero h]; exact g.lim_mass (by grind) 0⟩
    · have ex : ∀ l, ∃ L, l < p → l ≠ a → ∀ g : GSeq, IsLim (g.S 1 0 (prodHe p (upd (upd ds a d) l (ds l - 1)))) L := fun l => by
        by_cases c : l < p ∧ l ≠ a
        · obtain ⟨L, hL⟩ := ih _ (show tot p (upd (upd ds a d) l (ds l - 1)) < s by have := tot_lt ha h c.1 c.2; omega)
          exact ⟨L, fun _ _ => hL⟩
        · exact ⟨0, fun c1 c2 => absurd ⟨c1, c2⟩ c⟩
      obtain ⟨L, hL⟩ := Classical.axiomOfChoice ex
      exact ⟨_, fun g => step g ha h L (fun l c1 c2 => hL l c1 c2 g)⟩

theorem prodTo_comm (p n : Nat) (F : Nat → Nat → ℝ) :
    prodTo p (fun l => prodTo n (fun i => F l i)) = prodTo n (fun i => prodTo p (fun l => F l i)) := by
  induction p with
  | zero => exact (prodTo_one n).symm
  | succ p ih =>
    rw [prodTo_succ, ih, ← prodTo_mul]
    exact prodTo_congr (fun i _ => (prodTo_succ p (fun l => F l i)).symm)

end WickAux
open WickAux

theorem GSeq.lim_gam (g : GSeq) (p : Nat) (ds : Nat → Nat) : IsLim (g.S 1 0 (prodHe p ds)) (gam p ds) := by
  obtain ⟨L, hL⟩ := exists_lim p _ ds (Nat.lt_succ_self _)
  have ex : ∃ L, IsLim (GSeq.std.S 1 0 (prodHe p ds)) L := ⟨L, hL _⟩
  have e : gam p ds = L := by
    unfold gam; rw [dif_pos ex]
    exact (Classical.choose_spec ex).unique (hL _)
  rw [e]; exact hL g
theorem gam_congr {p : Nat} {ds ds' : Nat → Nat} (h : ∀ l, l < p → ds l = ds' l) : gam p ds = gam p ds' := by
  have a := GSeq.std.lim_gam p ds
  rw [show prodHe p ds = prodHe p ds' from funext (prodHe_congr h)] at a
  exact a.unique (GSeq.std.lim_gam p ds')
theorem gam_zero {p : Nat} {ds : Nat → Nat} (h : ∀ l, l < p → ds l = 0) : gam p ds = 1 := by
  have a := GSeq.std.lim_gam p ds
  rw [prodHe_zero h] at a
  exact a.unique (GSeq.std.lim_mass (by grind) 0)
theorem gam_rec {p a d : Nat} {ds : Nat → Nat} (ha : a < p) (h : ds a = d + 1) :
    gam p ds = sumTo p (fun l => if l = a then 0 else (ds l : ℝ) * gam p (upd (upd ds a d) l (ds l - 1))) :=
  (GSeq.std.lim_gam p ds).unique (step GSeq.std ha h (fun l => gam p (upd (upd ds a d) l (ds l - 1)))
    (fun _ _ _ => GSeq.std.lim_gam p _))
theorem gam_nonneg (p : Nat) (ds : Nat → Nat) : 0 ≤ gam p ds := by
  have key : ∀ (s : Nat) (ds : Nat → Nat), tot p ds < s → 0 ≤ gam p ds := by
    intro s
    induction s with
    | zero => intro ds h; omega
    | succ s ih =>
      intro ds hs
      rcases zero_or p ds with h | ⟨a, d, ha, h⟩
      · rw [gam_zero h]; grind
      · rw [gam_rec ha h]
        apply sumTo_nonneg; intro l hl
        by_cases e : l = a
        · rw [if_pos e]; exact Std.le_refl _
        · rw [if_neg e]
          exact mul_nonneg' (Noise.cast_nonneg _) (ih _ (by have := tot_lt ha h hl e; omega))
  exact key _ ds (Nat.lt_succ_self _)

noncomputable def Gam (n p : Nat) (ws : Nat → List Nat) : ℝ := prodTo n (fun i => gam p (fun l => (ws l).count i))

theorem GSeq.lim_Gam (g : GSeq) (n p : Nat) (ws : Nat → List Nat) :
    IsLim (fun N => g.E n N (fun y => prodTo p (fun l => W 1 n (ws l) y))) (Gam n p ws) := by
  have e : (fun y => prodTo p (fun l => W 1 n (ws l) y))
      = fun y => prodTo n (fun i => prodHe p (fun l => (ws l).count i) (y i)) :=
    funext (fun y => prodTo_comm p n (fun l i => He 1 ((ws l).count i) (y i)))
  rw [e]
  refine lim_congr (lim_prodTo n (x := fun N i => E1 (g.h N) (g.K N)
    (fun a => prodHe p (fun l => (ws l).count i) (g.h N * (a : ℝ)))) (fun i _ => g.lim_E1 (g.lim_gam p _)))
    (ev_of_forall (fun N => ?_))
  exact (g.E_prod n N (fun i => prodHe p (fun l => (ws l).count i))).symm
theorem Gam_nonneg (n p : Nat) (ws : Nat → List Nat) : 0 ≤ Gam n p ws := prodTo_nonneg (fun _ _ => gam_nonneg _ _)
theorem Gam_perm {n p : Nat} {ws ws' : Nat → List Nat} (h : ∀ l, l < p → (ws l).Perm (ws' l)) : Gam n p ws = Gam n p ws' :=
  prodTo_congr (fun i _ => gam_congr (fun l hl => (h l hl).count_eq i))
theorem Gam_nil {n p : Nat} {ws : Nat → List Nat} (h : ∀ l, l < p → ws l = []) : Gam n p ws = 1 := by
  unfold Gam
  rw [prodTo_congr (g := fun _ => (1 : ℝ)) (fun i _ => gam_zero (fun l hl => by rw [h l hl]; rfl)), prodTo_one]
theorem Gam_rec {n p a i : Nat} {ws : Nat → List Nat} {w : List Nat} (ha : a < p) (hi : i < n) (h : ws a = i :: w) :
    Gam n p ws = sumTo p (fun l => if l = a then 0 else
      (((ws l).count i : Nat) : ℝ) * Gam n p (upd (upd ws a w) l ((ws l).erase i))) := by
  unfold Gam
  rw [prodTo_upd hi, gam_rec (d := w.count i) ha (by show (ws a).count i = _; rw [h, List.count_cons_self]),
    ← sumTo_mul_right]
  apply sumTo_congr; intro l hl
  by_cases e : l = a
  · rw [if_pos e, if_pos e, Semiring.zero_mul]
  · rw [if_neg e, if_neg e, prodTo_upd hi (fun i' => gam p (fun l' => (upd (upd ws a w) l ((ws l).erase i) l').count i')),
      Semiring.mul_assoc]
    congr 2
    · apply gam_congr; intro l' _
      by_cases e1 : l' = l
      · rw [e1, upd_self, upd_self, List.count_erase_self]
      · rw [upd_ne _ _ e1, upd_ne _ _ e1]
        by_cases e2 : l' = a
        · rw [e2, upd_self, upd_self]
        · rw [upd_ne _ _ e2, upd_ne _ _ e2]
    · apply prodTo_congr; intro i' _
      by_cases e0 : i' = i
      · rw [e0, upd_self, upd_self]
      · rw [upd_ne _ _ e0, upd_ne _ _ e0]
        apply gam_congr; intro l' _
        by_cases e1 : l' = l
        · rw [e1, upd_self, List.count_erase_of_ne e0]
        · rw [upd_ne _ _ e1]
          by_cases e2 : l' = a
          · rw [e2, upd_self, h, List.count_cons_of_ne (fun c => e0 c.symm)]
          · rw [upd_ne _ _ e2]

end Rej
