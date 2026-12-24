import Model.Reject.Wick1
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
open WickAux

noncomputable def sumWs (n : Nat) : Nat → (Nat → Nat) → ((Nat → List Nat) → ℝ) → ℝ
  | 0, _, F => F (fun _ => [])
  | p + 1, ms, F => sumWs n p ms (fun ws => sumVec n (ms p) (fun w => F (upd ws p w)))
theorem WickAux.sumWs_succ (n p : Nat) (ms : Nat → Nat) (F : (Nat → List Nat) → ℝ) :
    sumWs n (p + 1) ms F = sumWs n p ms (fun ws => sumVec n (ms p) (fun w => F (upd ws p w))) := rfl
theorem pos_sumWs (n p : Nat) (ms : Nat → Nat) : Pos (sumWs n p ms) := by
  induction p with
  | zero => exact { add := fun _ _ => rfl, smul := fun _ _ => rfl, mono := fun _ _ h => h _ }
  | succ p ih =>
    refine { add := fun F G => ?_, smul := fun c F => ?_, mono := fun F G h => ?_ }
    · rw [sumWs_succ, sumWs_succ, sumWs_succ, ← ih.add]
      exact congrArg (sumWs n p ms) (funext fun ws => sumVec_add _ _ _ _)
    · rw [sumWs_succ, sumWs_succ, ← ih.smul]
      exact congrArg (sumWs n p ms) (funext fun ws => sumVec_mul_left _ _ _ _)
    · exact ih.mono _ _ (fun ws => sumVec_le (fun w _ _ => h _))
theorem sumWs_mono {n p : Nat} {ms : Nat → Nat} {F G : (Nat → List Nat) → ℝ}
    (h : ∀ ws, (∀ l, l < p → (ws l).length = ms l ∧ ∀ i ∈ ws l, i < n) → (∀ l, p ≤ l → ws l = []) → F ws ≤ G ws) :
    sumWs n p ms F ≤ sumWs n p ms G := by
  induction p generalizing F G with
  | zero => exact h _ (fun l hl => by omega) (fun _ _ => rfl)
  | succ p ih =>
    rw [sumWs_succ, sumWs_succ]
    refine ih (fun ws h1 h2 => sumVec_le (fun w hw hb => h _ (fun l hl => ?_) (fun l hl => ?_)))
    · by_cases e : l = p
      · rw [e, upd_self]; exact ⟨hw, hb⟩
      · rw [upd_ne _ _ e]; exact h1 l (by omega)
    · rw [upd_ne _ _ (show l ≠ p by omega)]; exact h2 l (by omega)
theorem sumWs_congr_ms {n p : Nat} {ms ms' : Nat → Nat} (h : ∀ l, l < p → ms l = ms' l) (F : (Nat → List Nat) → ℝ) :
    sumWs n p ms F = sumWs n p ms' F := by
  induction p generalizing F with
  | zero => rfl
  | succ p ih => rw [sumWs_succ, sumWs_succ, ih (fun l hl => h l (by omega)), h p (by omega)]
theorem sumWs_pull {n p a : Nat} (ha : a < p) (ms : Nat → Nat) (F : (Nat → List Nat) → ℝ) :
    sumWs n p ms F = sumWs n p (upd ms a 0) (fun ws => sumVec n (ms a) (fun w => F (upd ws a w))) := by
  induction p generalizing F with
  | zero => omega
  | succ p ih =>
    rw [sumWs_succ, sumWs_succ]
    by_cases e : a = p
    · subst e
      rw [upd_self, sumWs_congr_ms (ms := upd ms a 0) (ms' := ms) (fun l hl => upd_ne _ _ (by omega))]
      refine congrArg (sumWs n a ms) (funext fun ws => ?_)
      rw [sumVec_zero]
      exact congrArg (sumVec n (ms a)) (funext fun w => by rw [upd_twice])
    · rw [ih (by omega), upd_ne _ _ (show p ≠ a from fun c => e c.symm)]
      refine congrArg (sumWs n p (upd ms a 0)) (funext fun ws => ?_)
      rw [sumVec_comm]
      exact congrArg (sumVec n (ms p)) (funext fun w' => congrArg (sumVec n (ms a)) (funext fun w => by
        rw [upd_comm ws e]))
theorem WickAux.lin_sumWs {α : Type} {E : (α → ℝ) → ℝ} (h : LinExp E) (n p : Nat) (ms : Nat → Nat) (F : (Nat → List Nat) → α → ℝ) :
    E (fun x => sumWs n p ms (fun ws => F ws x)) = sumWs n p ms (fun ws => E (F ws)) := by
  induction p generalizing F with
  | zero => rfl
  | succ p ih =>
    have := ih (fun ws x => sumVec n (ms p) (fun w => F (upd ws p w) x))
    rw [sumWs_succ]
    refine Eq.trans this (congrArg (sumWs n p ms) (funext fun ws => ?_))
    exact lin_sumVec h n (ms p) (fun w => F (upd ws p w))
theorem WickAux.lim_sumWs (n p : Nat) (ms : Nat → Nat) {x : Nat → (Nat → List Nat) → ℝ} {y : (Nat → List Nat) → ℝ}
    (h : ∀ ws, IsLim (fun N => x N ws) (y ws)) : IsLim (fun N => sumWs n p ms (x N)) (sumWs n p ms y) := by
  induction p generalizing x y with
  | zero => exact h _
  | succ p ih =>
    exact ih (x := fun N ws => sumVec n (ms p) (fun w => x N (upd ws p w)))
      (fun ws => lim_sumVec n (ms p) (x := fun N w => x N (upd ws p w)) (fun w _ _ => h _))

noncomputable def wick (n p : Nat) (ms : Nat → Nat) (ψ : Nat → List Nat → ℝ) : ℝ :=
  sumWs n p ms (fun ws => prodTo p (fun l => ψ l (ws l)) * Gam n p ws)
theorem prod_poly (n p : Nat) (ms : Nat → Nat) (ψ : Nat → List Nat → ℝ) (y : Nat → ℝ) :
    prodTo p (fun l => poly 1 n (ms l) (ψ l) y)
      = sumWs n p ms (fun ws => prodTo p (fun l => ψ l (ws l)) * prodTo p (fun l => W 1 n (ws l) y)) := by
  induction p with
  | zero => show (1 : ℝ) = 1 * 1; grind
  | succ p ih =>
    rw [prodTo_succ, ih, sumWs_succ, ← lin_mul_right (pos_sumWs n p ms).toLinExp]
    refine congrArg (sumWs n p ms) (funext fun ws => ?_)
    unfold poly
    rw [← sumVec_mul_left]
    refine congrArg (sumVec n (ms p)) (funext fun w => ?_)
    rw [prodTo_succ, prodTo_succ, upd_self,
      prodTo_congr (f := fun l => ψ l (upd ws p w l)) (g := fun l => ψ l (ws l))
        (fun l hl => by rw [upd_ne _ _ (show l ≠ p by omega)]),
      prodTo_congr (f := fun l => W 1 n (upd ws p w l) y) (g := fun l => W 1 n (ws l) y)
        (fun l hl => by rw [upd_ne _ _ (show l ≠ p by omega)])]
    grind
theorem GSeq.lim_wick (g : GSeq) (n p : Nat) (ms : Nat → Nat) (ψ : Nat → List Nat → ℝ) :
    IsLim (fun N => g.E n N (fun y => prodTo p (fun l => poly 1 n (ms l) (ψ l) y))) (wick n p ms ψ) := by
  refine lim_congr (lim_sumWs n p ms (x := fun N ws => prodTo p (fun l => ψ l (ws l))
    * g.E n N (fun y => prodTo p (fun l => W 1 n (ws l) y))) (fun ws => Sm.IsLim.smul _ (g.lim_Gam n p ws)))
    (ev_of_forall (fun N => ?_))
  have lin := (g.mean_E n N).toLinExp
  rw [show (fun y => prodTo p (fun l => poly 1 n (ms l) (ψ l) y)) = fun y => sumWs n p ms
    (fun ws => prodTo p (fun l => ψ l (ws l)) * prodTo p (fun l => W 1 n (ws l) y)) from funext (prod_poly n p ms ψ),
    lin_sumWs lin n p ms (fun ws y => prodTo p (fun l => ψ l (ws l)) * prodTo p (fun l => W 1 n (ws l) y))]
  exact congrArg (sumWs n p ms) (funext fun ws => (lin.smul _ _).symm)
theorem wick_le_ab (n p : Nat) (ms : Nat → Nat) (ψ : Nat → List Nat → ℝ) :
    wick n p ms ψ ≤ wick n p ms (fun l w => ab (ψ l w)) :=
  (pos_sumWs n p ms).mono _ _ (fun ws => mul_le_right (Gam_nonneg n p ws) (by
    rw [← ab_prodTo p (fun l => ψ l (ws l))]; exact (le_ab _).1))

namespace WickAux

def two (u w : List Nat) : Nat → List Nat := upd (upd (fun _ => []) 0 u) 1 w
theorem two_zero (u w : List Nat) : two u w 0 = u := rfl
theorem two_one (u w : List Nat) : two u w 1 = w := rfl
theorem Gam_two {n : Nat} {ws : Nat → List Nat} : Gam n 2 ws = Gam n 2 (two (ws 0) (ws 1)) :=
  Gam_perm (fun l hl => by
    have : l = 0 ∨ l = 1 := by omega
    rcases this with rfl | rfl <;> exact List.Perm.refl _)
theorem G2_cons {n i : Nat} (hi : i < n) (u w : List Nat) :
    Gam n 2 (two (i :: u) w) = ((w.count i : Nat) : ℝ) * Gam n 2 (two u (w.erase i)) := by
  rw [Gam_rec (a := 0) (w := u) (by omega) hi (two_zero _ _), sumTo_succ, sumTo_succ, sumTo_zero, if_pos rfl,
    if_neg (by omega), two_one, Gam_two (ws := upd (upd (two (i :: u) w) 0 u) 1 (w.erase i))]
  show 0 + 0 + _ * Gam n 2 (two u (w.erase i)) = _
  grind
theorem G2_nil_cons {n i : Nat} (hi : i < n) (w : List Nat) : Gam n 2 (two [] (i :: w)) = 0 := by
  rw [Gam_rec (a := 1) (w := w) (by omega) hi (two_one _ _), sumTo_succ, sumTo_succ, sumTo_zero, if_pos rfl,
    if_neg (by omega), two_zero, List.count_nil, Noise.cast_zero]
  grind
theorem G2_nil (n : Nat) : Gam n 2 (two [] []) = 1 := Gam_nil (fun l hl => by
  have : l = 0 ∨ l = 1 := by omega
  rcases this with rfl | rfl <;> rfl)

theorem sumVec_eq_zero {n m : Nat} {F : List Nat → ℝ} (h : ∀ w, w.length = m → (∀ i ∈ w, i < n) → F w = 0) :
    sumVec n m F = 0 := by
  rw [sumVec_congr (G := fun _ => (0 : ℝ)) h, sumVec_const]; grind

theorem two_sum (n : Nat) : ∀ (m m' : Nat) (φ ψ : List Nat → ℝ), Sym ψ →
    sumVec n m (fun u => sumVec n m' (fun w => φ u * ψ w * Gam n 2 (two u w)))
      = if m = m' then (fact m : ℝ) * sumVec n m (fun w => φ w * ψ w) else 0 := by
  intro m
  induction m with
  | zero =>
    intro m' φ ψ _
    cases m' with
    | zero =>
      rw [if_pos rfl, sumVec_zero, sumVec_zero, sumVec_zero, G2_nil, show fact 0 = 1 from rfl, Noise.cast_one]; grind
    | succ m' =>
      rw [if_neg (by omega), sumVec_zero]
      apply sumVec_eq_zero; intro w hw hb
      cases w with
      | nil => cases hw
      | cons i w => rw [G2_nil_cons (hb i (List.mem_cons_self ..)), Semiring.mul_zero]
  | succ m ih =>
    intro m' φ ψ hψ
    cases m' with
    | zero =>
      rw [if_neg (by omega)]
      apply sumVec_eq_zero; intro u hu hb
      cases u with
      | nil => cases hu
      | cons i u =>
        rw [sumVec_zero, G2_cons (hb i (List.mem_cons_self ..)), List.count_nil, Noise.cast_zero]; grind
    | succ m' =>
      have inner : ∀ i, i < n → sumVec n m (fun u => sumVec n (m' + 1) (fun w => φ (i :: u) * ψ w * Gam n 2 (two (i :: u) w)))
          = ((m' : ℝ) + 1) * (if m = m' then (fact m : ℝ) * sumVec n m (fun w => φ (i :: w) * ψ (i :: w)) else 0) := by
        intro i hi
        rw [← ih m' (fun u => φ (i :: u)) (fun w => ψ (i :: w)) (hψ.cons i), ← sumVec_mul_left]
        refine congrArg (sumVec n m) (funext fun u => ?_)
        have sy : Sym (fun w => φ (i :: u) * ψ w * Gam n 2 (two u (w.erase i))) := fun w w' hp => by
          show φ (i :: u) * ψ w * Gam n 2 (two u (w.erase i)) = φ (i :: u) * ψ w' * Gam n 2 (two u (w'.erase i))
          rw [hψ w w' hp, Gam_perm (ws := two u (w.erase i)) (ws' := two u (w'.erase i)) (fun l hl => by
            have : l = 0 ∨ l = 1 := by omega
            rcases this with rfl | rfl
            · exact List.Perm.refl _
            · exact hp.erase i)]
        have k := sum_count hi m' sy
        simp only [List.erase_cons_head] at k
        rw [← k]
        refine congrArg (sumVec n (m' + 1)) (funext fun w => ?_)
        rw [G2_cons hi]; grind
      rw [sumVec_succ, sumTo_congr inner, sumTo_mul_left]
      by_cases e : m = m'
      · subst e
        simp only [if_true]
        rw [sumTo_mul_left, sumVec_succ, show fact (m + 1) = (m + 1) * fact m from rfl, Noise.cast_mul, Noise.cast_add,
          Noise.cast_one]
        grind
      · simp only [if_neg e]
        rw [if_neg (by omega), sumTo_zero_fun]; grind

end WickAux

theorem GSeq.lim_two (g : GSeq) (n m m' : Nat) (φ : List Nat → ℝ) {ψ : List Nat → ℝ} (hψ : Sym ψ) :
    IsLim (fun N => g.E n N (fun y => poly 1 n m φ y * poly 1 n m' ψ y))
      (if m = m' then (fact m : ℝ) * sumVec n m (fun w => φ w * ψ w) else 0) := by
  have a := g.lim_wick n 2 (fun l => if l = 0 then m else m') (fun l => if l = 0 then φ else ψ)
  have e1 : wick n 2 (fun l => if l = 0 then m else m') (fun l => if l = 0 then φ else ψ)
      = sumVec n m (fun u => sumVec n m' (fun w => φ u * ψ w * Gam n 2 (two u w))) := by
    show sumVec n m (fun u => sumVec n m' (fun w => 1 * φ u * ψ w * Gam n 2 (two u w))) = _
    simp only [Semiring.one_mul]
  have e2 : (fun y => prodTo 2 (fun l => poly 1 n ((fun l => if l = 0 then m else m') l)
      ((fun l => if l = 0 then φ else ψ) l) y)) = fun y => poly 1 n m φ y * poly 1 n m' ψ y := by
    funext y
    show 1 * poly 1 n m φ y * poly 1 n m' ψ y = _
    rw [Semiring.one_mul]
  rw [e1, e2, two_sum n m m' φ ψ hψ] at a
  exact a
theorem GSeq.lim_one (g : GSeq) (n m : Nat) (φ : List Nat → ℝ) :
    IsLim (fun N => g.E n N (poly 1 n m φ)) (if m = 0 then φ [] else 0) := by
  have a := g.lim_two n m 0 φ (ψ := fun _ => 1) (fun _ _ _ => rfl)
  have e : (fun y => poly 1 n m φ y * poly 1 n 0 (fun _ => 1) y) = poly 1 n m φ := by
    funext y
    rw [show poly 1 n 0 (fun _ => 1) y = 1 * W 1 n [] y from rfl, W_nil]; grind
  rw [e] at a
  by_cases h : m = 0
  · subst h
    rw [if_pos rfl, sumVec_zero, show fact 0 = 1 from rfl, Noise.cast_one, Semiring.one_mul, Semiring.mul_one] at a
    rw [if_pos rfl]; exact a
  · rw [if_neg h] at a ⊢; exact a

def NormEv (g : GSeq) (n q : Nat) (F : Nat → (Nat → ℝ) → ℝ) (a : ℝ) : Prop :=
  ∀ a', a < a' → Ev (fun N => g.E n N (fun y => F N y ^ (2 * q)) ≤ a' ^ (2 * q))

variable {g : GSeq} {n q : Nat} {F F' : Nat → (Nat → ℝ) → ℝ} {a a' : ℝ}

theorem normEv_of_lim (hq : 0 < q) (ha : 0 ≤ a) {L : ℝ} (h : IsLim (fun N => g.E n N (fun y => F N y ^ (2 * q))) L)
    (hL : L ≤ a ^ (2 * q)) : NormEv g n q F a := fun c hc => by
  have := pow_lt_pow_left' ha hc (2 * q - 1)
  rw [show 2 * q - 1 + 1 = 2 * q by omega] at this
  exact lim_ev_le h (by grind)
theorem NormEv.mono (h : NormEv g n q F a) (ha : a ≤ a') : NormEv g n q F a' := fun c hc => h c (by grind)
theorem NormEv.congr (h : NormEv g n q F a) (e : ∀ N y, F N y = F' N y) : NormEv g n q F' a := by
  have : F = F' := funext fun N => funext (e N)
  rw [← this]; exact h
theorem NormEv.add (hq : 0 < q) (ha : 0 ≤ a) (ha' : 0 ≤ a') (h : NormEv g n q F a) (h' : NormEv g n q F' a') :
    NormEv g n q (fun N y => F N y + F' N y) (a + a') := fun c hc => by
  refine ((h (a + (c - a - a') / 2) (by grind)).and (h' (a' + (c - a - a') / 2) (by grind))).mono (fun N hN => ?_)
  have := (Pos.of_mean (g.mean_E n N)).mink q hq (F N) (F' N) (by grind) (by grind) hN.1 hN.2
  rw [show a + (c - a - a') / 2 + (a' + (c - a - a') / 2) = c by grind] at this
  exact this
theorem NormEv.smul (hq : 0 < q) (ha : 0 ≤ a) (c : ℝ) (h : NormEv g n q F a) :
    NormEv g n q (fun N y => c * F N y) (ab c * a) := fun b hb => by
  have _ := hq
  have c0 := ab_nonneg c
  have i0 : 0 < (ab c + 1)⁻¹ := Noise.inv_pos' (by grind)
  have i1 : (ab c + 1) * (ab c + 1)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have d0 : 0 < (b - ab c * a) * (ab c + 1)⁻¹ := mul_pos' (by grind) i0
  refine (h (a + (b - ab c * a) * (ab c + 1)⁻¹) (by grind)).mono (fun N hN => ?_)
  have e : (fun y => (c * F N y) ^ (2 * q)) = fun y => ab c ^ (2 * q) * F N y ^ (2 * q) := by
    funext y
    rw [CommSemiring.mul_pow, Noise.pow_mul' c, Noise.pow_mul' (ab c), Semiring.pow_two, Semiring.pow_two, ab_sq]
  show g.E n N (fun y => (c * F N y) ^ (2 * q)) ≤ _
  rw [e, (g.mean_E n N).smul]
  refine Std.le_trans (mul_le_left (pow_nonneg' c0 _) hN) ?_
  rw [← CommSemiring.mul_pow]
  apply pow_le_pow_left' (mul_nonneg' c0 (by grind))
  generalize (ab c + 1)⁻¹ = j at *
  generalize ab c = u at *
  have : u * ((b - u * a) * j) = (b - u * a) * ((u + 1) * j) - (b - u * a) * j := by grind
  rw [i1] at this
  grind
theorem WickAux.normEv_zero (hq : 0 < q) : NormEv g n q (fun _ _ => 0) 0 := fun c _ => ev_of_forall (fun N => by
  have z : (0 : ℝ) ^ (2 * q) = 0 := by
    rw [show 2 * q = (2 * q - 1) + 1 by omega, Semiring.pow_succ, Semiring.mul_zero]
  show g.E n N (fun _ => (0 : ℝ) ^ (2 * q)) ≤ _
  rw [z, (g.mean_E n N).const]
  exact even_pow_nonneg c q)
theorem normEv_sumTo (hq : 0 < q) (m : Nat) {F : Nat → Nat → (Nat → ℝ) → ℝ} {a : Nat → ℝ} (ha : ∀ i, i < m → 0 ≤ a i)
    (h : ∀ i, i < m → NormEv g n q (F i) (a i)) : NormEv g n q (fun N y => sumTo m (fun i => F i N y)) (sumTo m a) := by
  induction m with
  | zero => rw [sumTo_zero]; exact (normEv_zero hq).congr (fun _ _ => (sumTo_zero _).symm)
  | succ m ih =>
    rw [sumTo_succ]
    exact (NormEv.add hq (sumTo_nonneg (fun i hi => ha i (by omega))) (ha m (by omega))
      (ih (fun i hi => ha i (by omega)) (fun i hi => h i (by omega))) (h m (by omega))).congr
      (fun N y => (sumTo_succ m (fun i => F i N y)).symm)
theorem normEv_sumSub (hq : 0 < q) (n' k : Nat) {F : List Nat → Nat → (Nat → ℝ) → ℝ} (ha : 0 ≤ a)
    (h : ∀ J, IsSub n' k J → NormEv g n q (F J) a) :
    NormEv g n q (fun N y => sumSub n' k (fun J => F J N y)) ((choose n' k : ℝ) * a) := by
  induction n' generalizing k F with
  | zero =>
    cases k with
    | zero =>
      rw [show choose 0 0 = 1 from rfl, Noise.cast_one, Semiring.one_mul]
      exact h [] ⟨rfl, List.nodup_nil, fun _ hj => by cases hj⟩
    | succ k =>
      rw [show choose 0 (k + 1) = 0 from rfl, Noise.cast_zero, Semiring.zero_mul]
      exact normEv_zero hq
  | succ n' ih =>
    cases k with
    | zero =>
      rw [show choose (n' + 1) 0 = 1 from rfl, Noise.cast_one, Semiring.one_mul]
      exact h [] ⟨rfl, List.nodup_nil, fun _ hj => by cases hj⟩
    | succ k =>
      have h1 := ih (k + 1) (F := F) (fun J hJ => h J ⟨hJ.1, hJ.2.1, fun j hj => by have := hJ.2.2 j hj; omega⟩)
      have h2 := ih k (F := fun J => F (n' :: J)) (fun J hJ => h (n' :: J) ⟨by rw [List.length_cons, hJ.1],
        List.nodup_cons.2 ⟨fun c => by have := hJ.2.2 n' c; omega, hJ.2.1⟩, fun j hj => by
          rcases List.mem_cons.1 hj with rfl | hj
          · omega
          · have := hJ.2.2 j hj; omega⟩)
      have h3 := NormEv.add hq (mul_nonneg' (Noise.cast_nonneg _) ha) (mul_nonneg' (Noise.cast_nonneg _) ha) h1 h2
      rw [show choose (n' + 1) (k + 1) = choose n' k + choose n' (k + 1) from rfl, Noise.cast_add,
        show ((choose n' k : ℝ) + (choose n' (k + 1) : ℝ)) * a = (choose n' (k + 1) : ℝ) * a + (choose n' k : ℝ) * a by grind]
      exact h3

end Rej
