import Model.Reject.Mu1
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

noncomputable def mu (x : ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => 0
  | R + 2 => 2 * ((R : ℝ) + 1) * x * (mu x R + mu x (R + 1))

theorem mu_nonneg {x : ℝ} (hx : 0 ≤ x) (R : Nat) : 0 ≤ mu x R := by
  have : ∀ R, 0 ≤ mu x R ∧ 0 ≤ mu x (R + 1) := fun R => by
    induction R with
    | zero => rw [mu, mu]; grind
    | succ R ih =>
      refine ⟨ih.2, ?_⟩
      have := Noise.cast_nonneg (K := ℝ) R
      rw [mu]
      exact mul_nonneg' (mul_nonneg' (by grind) hx) (by grind)
  exact (this R).1

theorem mu_succ (x : ℝ) (R : Nat) : mu x (R + 1) = 2 * (R : ℝ) * x * (mu x (R - 1) + mu x R) := by
  cases R with
  | zero => rw [Noise.cast_zero, show mu x (0 + 1) = 0 from rfl]; grind
  | succ R => rw [mu, Noise.cast_add, Noise.cast_one, Nat.add_sub_cancel]

namespace MuAux
open KapAux

variable {n k p : Nat} {A : Nat → Nat → ℝ} {x : ℝ}

def Ok (k p : Nat) (rs : Nat → Nat) (φ : Nat → List Nat → ℝ) (s : Nat → ℝ) : Prop :=
  ∀ l, l < p → Sym (φ l) ∧ 0 ≤ s l ∧ nsq k (2 * rs l) (φ l) ≤ s l * s l
noncomputable def DF (p : Nat) (rs : Nat → Nat) (s : Nat → ℝ) : ℝ := prodTo p (fun l => (dfact (rs l) : ℝ) * s l)

theorem Ok.upd {rs : Nat → Nat} {φ : Nat → List Nat → ℝ} {s : Nat → ℝ} (h : Ok k p rs φ s) (l r : Nat)
    {φ' : List Nat → ℝ} {s' : ℝ} (h1 : Sym φ') (h2 : 0 ≤ s') (h3 : nsq k (2 * r) φ' ≤ s' * s') :
    Ok k p (upd rs l r) (upd φ l φ') (upd s l s') := fun j hj => by
  by_cases e : j = l
  · subst e; rw [upd_self, upd_self, upd_self]; exact ⟨h1, h2, h3⟩
  · rw [upd_ne _ _ e, upd_ne _ _ e, upd_ne _ _ e]; exact h j hj

theorem DF_nonneg {rs : Nat → Nat} {s : Nat → ℝ} (h : ∀ l, l < p → 0 ≤ s l) : 0 ≤ DF p rs s :=
  prodTo_nonneg (fun l hl => mul_nonneg' (Noise.cast_nonneg _) (h l hl))

theorem DF_upd {l : Nat} (hl : l < p) (rs : Nat → Nat) (s : Nat → ℝ) (r : Nat) (t : ℝ) :
    DF p (upd rs l r) (upd s l t) = (dfact r : ℝ) * t * DF p (upd rs l 0) (upd s l 1) := by
  rw [DF, DF, prodTo_upd hl, prodTo_upd hl (fun j => (dfact (upd rs l 0 j) : ℝ) * upd s l 1 j)]
  simp only [upd_self]
  have : upd (fun j => (dfact (upd rs l r j) : ℝ) * upd s l t j) l 1
      = upd (fun j => (dfact (upd rs l 0 j) : ℝ) * upd s l 1 j) l 1 := by
    funext j
    by_cases e : j = l
    · subst e; rw [upd_self, upd_self]
    · simp only [upd_ne _ _ e]
  rw [this, dfact, Noise.cast_one]; grind

theorem cast_dfact (r : Nat) : ((dfact (r + 1) : Nat) : ℝ) = (2 * (r : ℝ) + 1) * (dfact r : ℝ) := by
  rw [dfact, Noise.cast_mul, Noise.cast_add, Noise.cast_mul, Noise.cast_one, Noise.cast_lit 2]

theorem DF_step {l r : Nat} (hl : l < p) {rs : Nat → Nat} (hr : rs l = r + 1) (s : Nat → ℝ) :
    DF p rs s = (2 * (r : ℝ) + 1) * (dfact r : ℝ) * s l * DF p (upd rs l 0) (upd s l 1) := by
  have := DF_upd hl rs s (rs l) (s l)
  rwa [upd_same, upd_same, hr, cast_dfact] at this

theorem nsq_c2 (hx : Rows n k A x) {i : Nat} (hi : i < n) (m : Nat) (φ : List Nat → ℝ) :
    nsq k m (c2 k A i φ) ≤ x * nsq k (m + 1) (contr k (A i) φ) :=
  Std.le_trans (nsq_contr k m (A i) _) (mul_le_right (nsq_nonneg _ _ _) (hx i hi))

theorem nsq_c2_sup (hx : Rows n k A x) (hx0 : 0 ≤ x) {i : Nat} (hi : i < n) (m : Nat) {φ : List Nat → ℝ} {s : ℝ}
    (h : nsq k (m + 2) φ ≤ s * s) : nsq k m (c2 k A i φ) ≤ x * s * (x * s) := by
  have a := nsq_c2 hx hi m φ
  have b := mul_le_left hx0 (Std.le_trans (nsq_contr k (m + 1) (A i) φ) (mul_le_right (nsq_nonneg _ _ _) (hx i hi)))
  have c := mul_le_left (mul_nonneg' hx0 hx0) h
  grind

theorem nsq_c2_sum (hA : Orth n k A) (hx : Rows n k A x) (hx0 : 0 ≤ x) (m : Nat) {φ : List Nat → ℝ} {s : ℝ}
    (h : nsq k (m + 2) φ ≤ s * s) :
    sumTo n (fun i => sqrt (nsq k m (c2 k A i φ)) * sqrt (nsq k m (c2 k A i φ))) ≤ sqrt x * s * (sqrt x * s) := by
  have a : sumTo n (fun i => sqrt (nsq k m (c2 k A i φ)) * sqrt (nsq k m (c2 k A i φ)))
      ≤ sumTo n (fun i => x * nsq k (m + 1) (contr k (A i) φ)) :=
    sumTo_le (fun i hi => by rw [(sqrt_spec (nsq_nonneg _ _ _)).2]; exact nsq_c2 hx hi m φ)
  rw [sumTo_mul_left, nsq_contr_sum hA] at a
  have b := mul_le_left hx0 h
  have c := (sqrt_spec hx0).2
  generalize sqrt x = z at *
  rw [← c] at b a
  grind

theorem Cl_zero {rs : Nat → Nat} {φ : Nat → List Nat → ℝ} {s : Nat → ℝ} (h : Ok k p rs φ s) (hR : sumTo p rs = 0) :
    Cl n k A p rs φ ≤ DF p rs s := by
  have z : ∀ l, l < p → rs l = 0 := fun l hl => by have := nsum_term hl rs; omega
  rw [← sumWs_zero_len (n := n) (p := p) (ms := fun j => 2 * rs j) (DF p rs s) (fun l hl => by simp only [z l hl])]
  apply sumWs_mono; intro ws hw _
  have e : ∀ l, l < p → ws l = [] := fun l hl =>
    List.eq_nil_of_length_eq_zero (by have := (hw l hl).1; simp only [z l hl] at this; omega)
  rw [Gam_nil e, Semiring.mul_one]
  apply prodTo_le (fun _ _ => ps_nonneg _ _); intro l hl
  obtain ⟨_, h2, h3⟩ := h l hl
  rw [z l hl, nsq, sumVec_zero, ← ab_sq] at h3
  have a := Sig.RealForm.le_of_sq_le h2 h3
  have b : evenI n [] ≤ 1 := by rcases parI_01 n (fun _ => 0) [] with e | e <;> rw [evenI, e] <;> grind
  have c := mul_le_right (ab_nonneg (φ l [])) b
  rw [e l hl, z l hl, dfact, Noise.cast_one]
  show evenI n [] * ab (φ l []) ≤ _
  grind

theorem cast_sum_le (p c : Nat) (rs : Nat → Nat) {y : ℝ} (hy : 0 ≤ y) :
    sumTo p (fun l => if l = c then 0 else ((rs l : Nat) : ℝ) * y) ≤ ((sumTo p rs : Nat) : ℝ) * y := by
  rw [cast_nsum, ← sumTo_mul_right]
  apply sumTo_le; intro l _
  split
  · exact mul_nonneg' (Noise.cast_nonneg _) hy
  · exact Std.le_refl _

def OpB (n k : Nat) (A : Nat → Nat → ℝ) (p : Nat) (x : ℝ) (R : Nat) : Prop :=
  ∀ rs φ s, Ok k p rs φ s → sumTo p rs = R → ∀ i c a, i < n → c < p → a < p →
    Op n k A p rs φ i c a ≤ DF p rs s * (mu x R + mu x (R + 1))

theorem Cl_step (hA : Orth n k A) (hx : Rows n k A x) (hx0 : 0 ≤ x) {R : Nat} (ih : ∀ R', R' < R → OpB n k A p x R')
    {rs : Nat → Nat} {φ : Nat → List Nat → ℝ} {s : Nat → ℝ} (h : Ok k p rs φ s) (hR : sumTo p rs = R) :
    Cl n k A p rs φ ≤ DF p rs s * mu x R := by
  cases R with
  | zero => rw [mu, Semiring.mul_one]; exact Cl_zero h hR
  | succ R =>
    obtain ⟨a, ha, hpos⟩ := nsum_pos (n := p) (f := rs) (by omega)
    obtain ⟨r, hr⟩ : ∃ r, rs a = r + 1 := ⟨rs a - 1, by omega⟩
    obtain ⟨a1, a2, a3⟩ := h a ha
    rw [hr, show 2 * (r + 1) = 2 * r + 2 by omega] at a3
    have s0 : ∀ l, l < p → 0 ≤ s l := fun l hl => (h l hl).2.1
    have r0 := Noise.cast_nonneg (K := ℝ) r
    have m0 : 0 ≤ mu x (R - 1) + mu x R := by have := mu_nonneg hx0 (R - 1); have := mu_nonneg hx0 R; grind
    have hsum : sumTo p (upd rs a r) = R := by have := nsum_upd ha rs r; omega
    let sa : Nat → ℝ := fun i => sqrt (nsq k (2 * r) (c2 k A i (φ a)))
    let sl : Nat → Nat → ℝ := fun l i => sqrt (nsq k (2 * (rs l - 1)) (c2 k A i (φ l)))
    let Z : Nat → ℝ := fun l => DF p (upd (upd rs a 0) l 0) (upd (upd s a 1) l 1)
    let C : Nat → ℝ := fun l => ((rs l : Nat) : ℝ) * (2 * (dfact r : ℝ) * (dfact (rs l) : ℝ) * Z l * (mu x (R - 1) + mu x R))
    have Z0 : ∀ l, 0 ≤ Z l := fun l => DF_nonneg (fun j hj => by
      by_cases e : j = l
      · subst e; rw [upd_self]; grind
      · rw [upd_ne _ _ e]
        by_cases e' : j = a
        · subst e'; rw [upd_self]; grind
        · rw [upd_ne _ _ e']; exact s0 j hj)
    have C0 : ∀ l, 0 ≤ C l := fun l => mul_nonneg' (Noise.cast_nonneg _) (mul_nonneg' (mul_nonneg' (mul_nonneg'
      (mul_nonneg' (by grind) (Noise.cast_nonneg _)) (Noise.cast_nonneg _)) (Z0 l)) m0)
    have sa0 : ∀ i, 0 ≤ sa i := fun i => (sqrt_spec (nsq_nonneg _ _ _)).1
    have sl0 : ∀ l i, 0 ≤ sl l i := fun l i => (sqrt_spec (nsq_nonneg _ _ _)).1
    have step : ∀ i, i < n → Op n k A p (upd rs a r) (upd φ a (c2 k A i (φ a))) i a a
        ≤ sumTo p (fun l => if l = a then 0 else C l * (sa i * sl l i)) := fun i hi => by
      have ok1 : Ok k p (upd rs a r) (upd φ a (c2 k A i (φ a))) (upd s a (sa i)) :=
        h.upd a r (sym_c2 a1 i) (sa0 i) (Std.le_of_eq (sqrt_spec (nsq_nonneg _ _ _)).2.symm)
      have := Op_le (n := n) (k := k) (A := A) hi ha ha (upd rs a r) (fun l hl => (ok1 l hl).1)
        (fun l => C l * (sa i * sl l i)) (fun l _ => mul_nonneg' (C0 l) (mul_nonneg' (sa0 i) (sl0 l i)))
        (fun l r' hl hla hr' => by
          rw [upd_ne _ _ hla] at hr'
          rw [upd_ne φ _ hla]
          have e' : rs l - 1 = r' := by omega
          have ok2 := ok1.upd l r' (φ' := c2 k A i (φ l)) (s' := sl l i) (sym_c2 (h l hl).1 i) (sl0 l i)
            (by simp only [sl, e']; exact Std.le_of_eq (sqrt_spec (nsq_nonneg _ _ _)).2.symm)
          have hs2 : sumTo p (upd (upd rs a r) l r') = R - 1 := by
            have := nsum_upd hl (upd rs a r) r'
            rw [upd_ne _ _ hla] at this; omega
          have hR1 : R - 1 + 1 = R := by
            have := nsum_term hl (upd rs a r)
            rw [upd_ne _ _ hla] at this; omega
          have b := ih (R - 1) (by omega) _ _ _ ok2 hs2 i l a hi hl ha
          rw [hR1, DF_upd hl, upd_comm rs (Ne.symm hla) r 0, upd_comm s (Ne.symm hla) (sa i) 1, DF_upd ha,
            upd_comm rs hla 0 0, upd_comm s hla 1 1] at b
          have r0' := Noise.cast_nonneg (K := ℝ) r'
          have b' := mul_le_left (mul_nonneg' (show (0 : ℝ) ≤ 2 * (r' : ℝ) + 2 by grind)
            (show (0 : ℝ) ≤ 2 * (r' : ℝ) + 1 by grind)) b
          refine Std.le_trans b' (Std.le_of_eq ?_)
          simp only [C, Z, hr', cast_dfact, Noise.cast_add, Noise.cast_one]
          grind)
      rw [if_pos rfl] at this
      grind
    have tot := sumTo_le step
    rw [sumTo_comm] at tot
    have per : ∀ l, l < p → (2 * (r : ℝ) + 1) * sumTo n (fun i => if l = a then 0 else C l * (sa i * sl l i))
        ≤ (if l = a then 0 else ((upd rs a r l : Nat) : ℝ) * (2 * x * DF p rs s * (mu x (R - 1) + mu x R))) := fun l hl => by
      by_cases e : l = a
      · simp only [if_pos e]; rw [sumTo_zero_fun]; grind
      simp only [if_neg e]
      rw [upd_ne _ _ e, sumTo_mul_left]
      cases hr' : rs l with
      | zero => simp only [C, hr', Noise.cast_zero]; grind
      | succ r' =>
        obtain ⟨_, l2, l3⟩ := h l hl
        rw [hr', show 2 * (r' + 1) = 2 * r' + 2 by omega] at l3
        have sx := (sqrt_spec hx0)
        have cs := (pos_sumTo n).cs sa (sl l) (mul_nonneg' sx.1 a2) (mul_nonneg' sx.1 l2)
          (nsq_c2_sum hA hx hx0 (2 * r) a3)
          (by simp only [sl, hr', Nat.add_sub_cancel]; exact nsq_c2_sum hA hx hx0 (2 * r') l3)
        have cs' := Std.le_trans (le_ab _).1 cs
        have d := mul_le_left (mul_nonneg' (show (0 : ℝ) ≤ 2 * (r : ℝ) + 1 by grind) (C0 l)) cs'
        have e1 := DF_step ha hr s
        have e2 := DF_step (rs := upd rs a 0) hl (by rw [upd_ne _ _ e]; exact hr') (upd s a 1)
        rw [upd_ne _ _ e] at e2
        rw [e1, e2]
        refine Std.le_trans (Std.le_of_eq (by grind)) (Std.le_trans d (Std.le_of_eq ?_))
        simp only [C, Z, hr', cast_dfact]
        have q := sx.2
        generalize sqrt x = z at *
        rw [← q]; grind
    have tot2 := sumTo_le per
    rw [sumTo_mul_left] at tot2
    have fin := cast_sum_le p a (upd rs a r)
      (mul_nonneg' (mul_nonneg' (mul_nonneg' (show (0 : ℝ) ≤ 2 by grind) hx0) (DF_nonneg (rs := rs) s0)) m0)
    rw [hsum] at fin
    have first := mpeel0 (n := n) (k := k) (A := A) ha hr a1 (fair_Gam (n := n) (p := p) a)
    have mid := mul_le_left (show (0 : ℝ) ≤ 2 * (r : ℝ) + 1 by grind) tot
    rw [mu_succ]
    refine Std.le_trans first (Std.le_trans mid (Std.le_trans tot2 (Std.le_trans fin (Std.le_of_eq (by grind)))))

theorem opB (hA : Orth n k A) (hx : Rows n k A x) (hx0 : 0 ≤ x) (R : Nat) : OpB n k A p x R := by
  induction R using Nat.strongRecOn with
  | _ R ih =>
    intro rs φ s h hR i c a hi hc ha
    have s0 : ∀ l, l < p → 0 ≤ s l := fun l hl => (h l hl).2.1
    have D0 := DF_nonneg (rs := rs) s0
    have m0 : 0 ≤ mu x (R - 1) + mu x R := by have := mu_nonneg hx0 (R - 1); have := mu_nonneg hx0 R; grind
    have y0 := mul_nonneg' (mul_nonneg' (mul_nonneg' (show (0 : ℝ) ≤ 2 by grind) hx0) D0) m0
    have cl := Cl_step hA hx hx0 ih h hR
    have := Op_le (n := n) (k := k) (A := A) hi hc ha rs (fun l hl => (h l hl).1)
      (fun l => ((rs l : Nat) : ℝ) * (2 * x * DF p rs s * (mu x (R - 1) + mu x R)))
      (fun l _ => mul_nonneg' (Noise.cast_nonneg _) y0)
      (fun l r hl _ hr => by
        obtain ⟨l1, l2, l3⟩ := h l hl
        rw [hr, show 2 * (r + 1) = 2 * r + 2 by omega] at l3
        have ok := h.upd l r (sym_c2 (k := k) (A := A) l1 i) (mul_nonneg' hx0 l2) (nsq_c2_sup hx hx0 hi (2 * r) l3)
        have hs : sumTo p (upd rs l r) = R - 1 := by have := nsum_upd hl rs r; omega
        have hR1 : R - 1 + 1 = R := by have := nsum_term hl rs; omega
        have b := ih (R - 1) (by omega) _ _ _ ok hs i l a hi hl ha
        rw [hR1, DF_upd hl] at b
        have r0 := Noise.cast_nonneg (K := ℝ) r
        have b' := mul_le_left (mul_nonneg' (show (0 : ℝ) ≤ 2 * (r : ℝ) + 2 by grind)
          (show (0 : ℝ) ≤ 2 * (r : ℝ) + 1 by grind)) b
        refine Std.le_trans b' (Std.le_of_eq ?_)
        rw [DF_step hl hr s, hr, Noise.cast_add, Noise.cast_one]
        grind)
    have fin := cast_sum_le p c rs y0
    rw [hR] at fin
    have c0 : (if c = a then 0 else Cl n k A p rs φ) ≤ DF p rs s * mu x R := by
      split
      · exact mul_nonneg' D0 (mu_nonneg hx0 R)
      · exact cl
    rw [mu_succ]
    grind

end MuAux

theorem wick_even_le {n k : Nat} {A : Nat → Nat → ℝ} {x : ℝ} (hA : Orth n k A) (hx : Rows n k A x) (hx0 : 0 ≤ x)
    (p : Nat) (rs : Nat → Nat) (φ : Nat → List Nat → ℝ) (s : Nat → ℝ) (hφ : ∀ l, l < p → Sym (φ l))
    (hs0 : ∀ l, l < p → 0 ≤ s l) (hs : ∀ l, l < p → nsq k (2 * rs l) (φ l) ≤ s l * s l) :
    wick n p (fun l => 2 * rs l) (fun l w => evenI n w * ab (hat k A (φ l) w))
      ≤ prodTo p (fun l => (dfact (rs l) : ℝ) * s l) * mu x (sumTo p rs) :=
  MuAux.Cl_step hA hx hx0 (fun R' _ => MuAux.opB hA hx hx0 R') (fun l hl => ⟨hφ l hl, hs0 l hl, hs l hl⟩) rfl

theorem normEv_even {n k : Nat} {A : Nat → Nat → ℝ} {x : ℝ} (hA : Orth n k A) (hx : Rows n k A x) (hx0 : 0 ≤ x)
    (g : GSeq) {q : Nat} (hq : 0 < q) (r : Nat) {φ : List Nat → ℝ} (hφ : Sym φ) {a : ℝ} (ha : 0 ≤ a)
    (h : ((dfact r : ℝ) * (dfact r : ℝ) * nsq k (2 * r) φ) ^ q * mu x (2 * q * r) ≤ a ^ (2 * q)) :
    NormEv g n q (fun _ => poly 1 n (2 * r) (fun w => evenI n w * hat k A φ w)) a := by
  have l := g.lim_wick n (2 * q) (fun _ => 2 * r) (fun _ w => evenI n w * hat k A φ w)
  simp only [prodTo_const] at l
  refine normEv_of_lim hq ha l (Std.le_trans (wick_le_ab _ _ _ _) ?_)
  have sp := sqrt_spec (nsq_nonneg k (2 * r) φ)
  have b := wick_even_le hA hx hx0 (2 * q) (fun _ => r) (fun _ => φ) (fun _ => sqrt (nsq k (2 * r) φ)) (fun _ _ => hφ)
    (fun _ _ => sp.1) (fun _ _ => Std.le_of_eq sp.2.symm)
  have e : (fun (_ : Nat) w => ab (evenI n w * hat k A φ w)) = fun (_ : Nat) w => evenI n w * ab (hat k A φ w) := by
    funext _ w; rw [ab_mul, ab_of_nonneg (MuAux.evenI_nonneg n w)]
  rw [prodTo_const, KapAux.nsum_const, Noise.pow_mul'] at b
  rw [e]
  refine Std.le_trans b (Std.le_trans (Std.le_of_eq ?_) h)
  have q2 := sp.2
  generalize sqrt (nsq k (2 * r) φ) = z at q2 ⊢
  rw [show ((dfact r : ℝ) * z) ^ 2 = (dfact r : ℝ) * (dfact r : ℝ) * nsq k (2 * r) φ by rw [← q2]; grind]

def muGo (a c : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, u, _ => u
  | t + 1, R, u, v => muGo a c t (R + 1) v (2 * (R + 1) * a * (c * u + v))
def muN (a c R : Nat) : Nat := muGo a c R 0 1 0

theorem muGo_eq {a c : Nat} {x : ℝ} (hx : x * (c : ℝ) = (a : ℝ)) : ∀ (t R u v : Nat), (u : ℝ) = mu x R * (c : ℝ) ^ R →
    (v : ℝ) = mu x (R + 1) * (c : ℝ) ^ (R + 1) → ((muGo a c t R u v : Nat) : ℝ) = mu x (R + t) * (c : ℝ) ^ (R + t)
  | 0, _, _, _, hu, _ => hu
  | t + 1, R, u, v, hu, hv => by
    rw [muGo, muGo_eq hx t (R + 1) v _ hv, show R + 1 + t = R + (t + 1) by omega]
    rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Noise.cast_add, Noise.cast_add, Noise.cast_mul, Noise.cast_one,
      Noise.cast_lit 2, hu, hv, ← hx, show mu x (R + 1 + 1) = 2 * ((R : ℝ) + 1) * x * (mu x R + mu x (R + 1)) from rfl,
      Semiring.pow_succ _ (R + 1), Semiring.pow_succ _ R]
    grind

theorem muN_eq {a c : Nat} {x : ℝ} (hx : x * (c : ℝ) = (a : ℝ)) (R : Nat) : ((muN a c R : Nat) : ℝ) = mu x R * (c : ℝ) ^ R := by
  have := muGo_eq hx R 0 1 0 (by rw [mu, Noise.cast_one, Semiring.pow_zero]; grind)
    (by rw [show mu x (0 + 1) = 0 from rfl, Noise.cast_zero]; grind)
  rwa [Nat.zero_add] at this

end Rej
