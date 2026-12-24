import Model.Reject.Hidden2
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

namespace HidAux
open ModelAux

def fl (j : Nat) (x : Nat → Int) : Nat → Int := fun i => if i / 2816 = j then -x i else x i

theorem blockR_fl (j : Nat) (F : (Nat → Int) → ℝ) : blockR (fun x => F (fl j x)) = blockR F := by
  rw [blockR_eq, blockR_eq]
  congr 1; funext e
  rw [← sgnE_flip 𝐧 (fun i => if i / 2816 = j then -1 else 1) (fun i => by unfold IsSign; split <;> simp)
    (fun o => F (xBlock o e))]
  congr 1; funext o
  congr 1; funext i
  unfold fl xBlock
  split <;> grind

theorem xh_fl (j k t : Nat) (ht : t < 2816) (x : Nat → Int) :
    xh (fl k x) (2816 * j + t) = if j = k then -xh x (2816 * j + t) else xh x (2816 * j + t) := by
  rw [xh, xh, fl, show (2816 * j + t) / 2816 = j by omega]
  split
  · rw [Ring.intCast_neg, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  · rfl

theorem Xc_fl_self (ν : Nat → Int) (j : Nat) (c : ℝ) (x : Nat → Int) : Xc ν j c (fl j x) = Xc ν j (-c) x := by
  have : ipb j (xh (fl j x)) (dh ν) = -ipb j (xh x) (dh ν) := by
    rw [ipb, ipb, ← sumTo_neg]
    exact sumTo_congr (fun t ht => by rw [xh_fl j j t ht, if_pos rfl]; grind)
  rw [Xc, Xc, this]; congr 1; grind

theorem cX_fl_ne (ν : Nat → Int) (α : Nat → Nat → ℝ) {j k : Nat} (h : j ≠ k) (x : Nat → Int) : cX ν α j (fl k x) = cX ν α j x := by
  have : ipb j (xh (fl k x)) (dh ν) = ipb j (xh x) (dh ν) :=
    sumTo_congr (fun t ht => by rw [xh_fl j k t ht, if_neg h])
  exact sumTo_congr (fun t _ => by rw [Xc, Xc, this])

theorem Kb_fl_ne (h : ℝ) (K : Nat) {j k : Nat} (hj : j ≠ k) (y : Nat → ℝ) (x : Nat → Int) :
    Kb h K j y (xh (fl k x)) = Kb h K j y (xh x) :=
  prodTo_congr (fun t ht => by rw [xh_fl j k t ht, if_neg hj])

theorem flip_step {k : Nat} (hk : k < 4) (P Q : Nat → (Nat → Int) → ℝ) (h1 : ∀ j x, j ≠ k → P j (fl k x) = P j x)
    (h2 : ∀ j x, j ≠ k → Q j x = P j x) (h3 : ∀ x, Q k x = (P k x + P k (fl k x)) / 2) :
    blockR (fun x => prodTo 4 (fun j => P j x)) = blockR (fun x => prodTo 4 (fun j => Q j x)) := by
  have a := blockR_fl k (fun x => prodTo 4 (fun j => P j x))
  have b : ∀ x, prodTo 4 (fun j => Q j x)
      = 1 / 2 * (prodTo 4 (fun j => P j x) + prodTo 4 (fun j => P j (fl k x))) := fun x => by
    have e1 : prodTo 4 (upd (fun j => Q j x) k 1) = prodTo 4 (upd (fun j => P j x) k 1) :=
      prodTo_congr (fun j _ => by unfold upd; split; rfl; next hj => exact h2 j x hj)
    have e2 : prodTo 4 (upd (fun j => P j (fl k x)) k 1) = prodTo 4 (upd (fun j => P j x) k 1) :=
      prodTo_congr (fun j _ => by unfold upd; split; rfl; next hj => exact h1 j x hj)
    rw [prodTo_upd hk, prodTo_upd hk (fun j => P j x), prodTo_upd hk (fun j => P j (fl k x)), e1, e2, h3]
    grind
  rw [funext b, mean_block.smul, mean_block.add, a]; grind

theorem iv_forall (n : Nat) (p : Nat → Prop) [∀ i, Decidable (p i)] [d : Decidable (∀ i, i < n → p i)] :
    (iv (∀ i, i < n → p i) : ℝ) = prodTo n (fun i => iv (p i)) := by
  by_cases h : ∀ i, i < n → p i
  · rw [iv_true h, prodTo_congr (g := fun _ => 1) (fun i hi => iv_true (h i hi)), prodTo_one]
  · rw [iv_false h]
    obtain ⟨i, hi⟩ := Classical.not_forall.1 h
    obtain ⟨h1, h2⟩ := Classical.not_imp.1 hi
    exact (prodTo_eq_zero h1 (iv_false h2)).symm

theorem prod_vis (h : ℝ) (K : Nat) (b : Nat → Bool) (y c : Nat → ℝ) :
    prodTo 4 (fun j => if b j then Kb h K j y c else 1) = prodTo 𝐧 (fun i => if vis b i then ker h K (y i) (c i) else 1) := by
  rw [show 11264 = 4 * 2816 from rfl, prodTo_mul_index]
  apply prodTo_congr; intro j _
  have e : ∀ t, t < 2816 → vis b (2816 * j + t) = b j := fun t ht => by rw [vis, show (2816 * j + t) / 2816 = j by omega]
  split
  · next hb => exact prodTo_congr (fun t ht => by rw [e t ht, if_pos hb])
  · next hb => rw [prodTo_congr (g := fun _ => 1) (fun t ht => by rw [e t ht, if_neg hb]), prodTo_one]

theorem E1_ker_le {h : ℝ} (hh : 0 < h) (K : Nat) (c : Int) : E1 h K (fun a => ker h K (h * (a : ℝ)) (h * (c : ℝ))) ≤ 1 := by
  have ht := bb_div_pos hh
  refine Std.le_trans (Std.le_of_eq ?_) ((DG_hasSum ht (0 + (c : ℝ))).ub.symSum_le K)
  rw [E1, symSum, symSum, Field.div_eq_mul_inv, ← sumTo_mul_right]
  apply sumTo_congr; intro i _
  generalize (i : Int) - (K : Int) = a
  have := DG_shift ht 0 (a - c) c
  rw [show a - c + c = a by omega] at this
  rw [this, ← weight_ker hh K a c, Field.div_eq_mul_inv]
  grind

theorem h_shift (N : Nat) (ν : Int) :
    gr.h N * ((ν * (16476570255361 * 92) * ((N : Int) + 1) : Int) : ℝ) = d1 ν :=
  congrFun (pt_shI N (fun _ => ν) (fun _ => true)) 0

open Classical in
theorem ev_in {e c : ℝ} (he : 0 < e) (hc : -553 ≤ c ∧ c ≤ 553) {ν : Int} (hν : ν.natAbs ≤ 40000) :
    Ev (fun N => 1 - e ≤ E1 (gr.h N) (gr.K N) (fun a =>
      iv ((a - ν * (16476570255361 * 92) * ((N : Int) + 1)).natAbs ≤ gr.K N) * ker (gr.h N) (gr.K N) (gr.h N * (a : ℝ)) c)) := by
  have p : 0 < 4 / e := dpos (by grind) he
  have q : 4 / e * e = 4 := Field.div_mul_cancel (by grind)
  generalize 4 / e = w at *
  have sm : ∀ z : ℝ, z ≤ -w → exp z ≤ e / 4 := fun z hz => by
    have a := add_one_le_exp (-z)
    have b := exp_mul_exp_neg z
    have c0 := exp_pos z
    have d := mul_le_left (Std.le_of_lt c0) (show w ≤ exp (-z) by grind)
    have f := mul_le_right (Std.le_of_lt he) d
    have : exp z * w * e = exp z * (w * e) := by grind
    rw [b, this, q] at f
    grind
  have l := lim_sub (lim_sub (lim_ker_exp gr c 0 0) (lim_ker_exp gr c 1 (-(554 + w)))) (lim_ker_exp gr c (-1) (-(554 + w)))
  have a1 := sm (1 * c + 1 * 1 * bb / 2 + -(554 + w)) (by unfold bb; grind)
  have a2 := sm (-1 * c + -1 * -1 * bb / 2 + -(554 + w)) (by unfold bb; grind)
  have a0 : exp (0 * c + 0 * 0 * bb / 2 + 0) = 1 := by rw [← exp_zero]; congr 1; grind
  refine ((lim_ev_ge l (c := 1 - e) (by grind)).and (gr.wide (555 + w))).mono (fun N hN => Std.le_trans hN.1 ?_)
  rw [← (mean_E1 _ _).sub, ← (mean_E1 _ _).sub]
  apply (mean_E1 _ _).mono; intro a
  have k0 := ker_pos (gr.pos N) (gr.K N) (gr.h N * (a : ℝ)) c
  have hs := h_shift N ν
  have hd := d1_bound hν
  have hw := hN.2
  have hp := gr.pos N
  have u1 := mul_pos' k0 (exp_pos (1 * (gr.h N * (a : ℝ)) + -(554 + w)))
  have u2 := mul_pos' k0 (exp_pos (-1 * (gr.h N * (a : ℝ)) + -(554 + w)))
  rw [show 0 * (gr.h N * (a : ℝ)) + 0 = 0 by grind, exp_zero]
  generalize ν * (16476570255361 * 92) * ((N : Int) + 1) = s at *
  by_cases hi : (a - s).natAbs ≤ gr.K N
  · rw [iv_true hi]; grind
  · rw [iv_false hi]
    rcases (show (0 : Int) ≤ a - s - gr.K N ∨ (0 : Int) ≤ s - a - gr.K N by omega) with h | h
    · have c1 : (0 : ℝ) ≤ ((a - s - gr.K N : Int) : ℝ) := OrderedRing.nonneg_intCast_of_nonneg _ h
      rw [Ring.intCast_sub, Ring.intCast_sub, Ring.intCast_natCast] at c1
      have c2 := mul_nonneg' (Std.le_of_lt hp) c1
      have c3 := add_one_le_exp (1 * (gr.h N * (a : ℝ)) + -(554 + w))
      have c4 := mul_le_left (Std.le_of_lt k0) (show 1 ≤ exp (1 * (gr.h N * (a : ℝ)) + -(554 + w)) by grind)
      grind
    · have c1 : (0 : ℝ) ≤ ((s - a - gr.K N : Int) : ℝ) := OrderedRing.nonneg_intCast_of_nonneg _ h
      rw [Ring.intCast_sub, Ring.intCast_sub, Ring.intCast_natCast] at c1
      have c2 := mul_nonneg' (Std.le_of_lt hp) c1
      have c3 := add_one_le_exp (-1 * (gr.h N * (a : ℝ)) + -(554 + w))
      have c4 := mul_le_left (Std.le_of_lt k0) (show 1 ≤ exp (-1 * (gr.h N * (a : ℝ)) + -(554 + w)) by grind)
      grind

theorem ctr_bound {x ν : Int} (hx : x.natAbs ≤ 381207552) (hν : ν.natAbs ≤ 40000) {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) :
    -553 ≤ x1 x + θ * (r2 * d1 ν) ∧ x1 x + θ * (r2 * d1 ν) ≤ 553 := by
  have a := x1_bound hx
  have b := d1_bound hν
  rcases hθ with e | e <;> rw [e] <;> unfold r2 <;> constructor <;> grind

structure PwN (e : ℝ) : Prop where
  le : (1 + e) ^ 𝐧 - 1 ≤ 1 / 2

theorem ev_moment (s : Nat) : Ev (fun N => ∀ ν b, Adm ν → gr.E 𝐧 N (fun y => Mv 𝐧 (shR ν b) y ^ (s + 1))
    ≤ 3 / 2 * exp (((s : ℝ) + 1) * (s : ℝ) * (2 * Bh2))) := by
  obtain ⟨e, he, hp⟩ : ∃ e, 0 < e ∧ PwN e := (small_pow 𝐧 (ε := 1 / 2) (by grind)).elim (fun e h => ⟨e, h.1, ⟨h.2⟩⟩)
  have s0 := Noise.cast_nonneg (K := ℝ) s
  refine (ev_forall_int 40000 (fun ν _ => ev_rel (L := exp (((s : ℝ) + 1) * (s : ℝ) / 2 * (d1 ν * d1 ν)))
    (lim_fun (lim_plain_exp gr (-(((s : ℝ) + 1) * d1 ν)) (-(((s : ℝ) + 1) * (d1 ν * d1 ν) / 2))) (fun _ => rfl)
      (by congr 1; grind)) (exp_pos _) he)).mono (fun N hN ν b hν => ?_)
  have e0 : ∀ i, shR ν b i = d1 (if vis b i then ν i else 0) := fun i => by
    unfold shR; split
    · rfl
    · rw [d1, Ring.intCast_zero, Field.div_eq_mul_inv]; grind
  have e1 : ∀ y, Mv 𝐧 (shR ν b) y ^ (s + 1) = prodTo 𝐧 (fun i =>
      exp (-(((s : ℝ) + 1) * shR ν b i) * y i + -(((s : ℝ) + 1) * (shR ν b i * shR ν b i) / 2))) := fun y => by
    rw [Mv, ← exp_nat_mul, prodTo_exp, Noise.cast_add, Noise.cast_one, Field.div_eq_mul_inv, ← sumTo_mul_right, ← sumTo_neg,
      ← sumTo_sub, ← sumTo_mul_left]
    congr 1; apply sumTo_congr; intro i _; grind
  rw [funext e1, gr.E_prod 𝐧 N (fun i y => exp (-(((s : ℝ) + 1) * shR ν b i) * y + -(((s : ℝ) + 1) * (shR ν b i * shR ν b i) / 2)))]
  have r := prod_rel 𝐧 _ (fun i => exp (((s : ℝ) + 1) * (s : ℝ) / 2 * (shR ν b i * shR ν b i))) (Std.le_of_lt he) hp.le
    (fun _ _ => Std.le_of_lt (exp_pos _)) (fun i _ => by
      rw [e0 i]; exact hN _ (by split; exact hν.1.2 i; decide))
  have r1 := Std.le_trans (le_ab _).1 r
  rw [prodTo_exp, sumTo_mul_left] at r1
  have m := exp_le_exp (Std.le_trans (mul_le_left (c := ((s : ℝ) + 1) * (s : ℝ) / 2)
    (by have := mul_nonneg' (show 0 ≤ (s : ℝ) + 1 by grind) s0; grind) (shR_sq hν b))
    (show _ ≤ ((s : ℝ) + 1) * (s : ℝ) * (2 * Bh2) by grind))
  grind

open Classical in
theorem cut_pow {M l : ℝ} (hM : 0 < M) (hl : 0 ≤ l) (r p : Nat) : iv (l < M) * M ^ r * l ^ p ≤ M ^ (r + p) := by
  have a := pow_nonneg' (Std.le_of_lt hM) r
  by_cases h : l < M
  · rw [iv_true h, Semiring.one_mul, Semiring.pow_add]
    exact mul_le_left a (pow_le_pow_left' hl (Std.le_of_lt h) p)
  · rw [iv_false h, Semiring.zero_mul, Semiring.zero_mul]
    exact pow_nonneg' (Std.le_of_lt hM) _

open Classical in
theorem tail_le {E : ((Nat → ℝ) → ℝ) → ℝ} (hE : Mean E) {M : (Nat → ℝ) → ℝ} (hM : ∀ y, 0 < M y) {l B D : ℝ} (hl : 0 < l)
    (hD : 0 < D) (r p : Nat) (h : E (fun y => M y ^ (r + p)) ≤ B) (hB : B * D ≤ l ^ p) :
    E (fun y => iv (l < M y) * M y ^ r) ≤ 1 / D := by
  have a := hE.mono _ _ (fun y => cut_pow (hM y) (Std.le_of_lt hl) r p)
  rw [lin_mul_right hE.toLinExp] at a
  have lp := Noise.pow_pos' hl p
  have q : 1 / D * D = 1 := Field.div_mul_cancel (by grind)
  have b := mul_le_right (Std.le_of_lt hD) (Std.le_trans a h)
  generalize E _ = X at *
  generalize l ^ p = L at *
  apply Noise.le_of_mul_le (mul_pos' lp hD)
  have : L * D * (1 / D) = L * (1 / D * D) := by grind
  rw [this, q]; grind

end HidAux
open HidAux ModelAux

theorem LH_flip (h : ℝ) (K : Nat) (ν : Nat → Int) (b : Nat → Bool) (s : Nat → ℝ) (α : Nat → Nat → ℝ) (y : Nat → ℝ)
    (hα : ∀ j, α j 3 = 0 ∧ α j 4 = 0) :
    LH h K ν b s α y = LH h K ν b s (fun j t => if t = 1 ∨ t = 2 then (α j 1 + α j 2) / 2 else α j t) y := by
  have step : ∀ m, m ≤ 4 → LH h K ν b s α y = LH h K ν b s
      (fun j t => if j < m then (if t = 1 ∨ t = 2 then (α j 1 + α j 2) / 2 else α j t) else α j t) y := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.not_lt_zero, if_false]
    | succ m ih =>
      intro hm
      rw [ih (by omega), LH, LH]
      have same : ∀ j x, j ≠ m → cX ν (fun j t => if j < m + 1 then (if t = 1 ∨ t = 2 then (α j 1 + α j 2) / 2 else α j t) else α j t) j x
          = cX ν (fun j t => if j < m then (if t = 1 ∨ t = 2 then (α j 1 + α j 2) / 2 else α j t) else α j t) j x :=
        fun j x hj => sumTo_congr (fun t _ => by simp only [show j < m + 1 ↔ j < m by omega])
      cases hb : b m with
      | true =>
        congr 1; funext x
        apply prodTo_congr; intro j _
        by_cases hj : j = m
        · rw [hj, hb, if_pos rfl, if_pos rfl]
        · rw [same j x hj]
      | false =>
        apply flip_step (k := m) (by omega)
        · intro j x hj; rw [Kb_fl_ne h K hj, cX_fl_ne ν _ hj]
        · intro j x hj; rw [same j x hj]
        · intro x
          simp only [hb, Bool.false_eq_true, if_false, cX, five, Xc_fl_self, Nat.lt_irrefl, Nat.lt_succ_self, if_true,
            (hα m).1, (hα m).2, show cs 0 = 0 from rfl, show cs 1 = 1 from rfl, show cs 2 = -1 from rfl]
          rw [show -(0 : ℝ) = 0 by grind, show -(-1 : ℝ) = 1 by grind]
          simp only [true_or, or_true, if_true, show ¬ (0 = 1 ∨ 0 = 2) by omega, show ¬ (3 = 1 ∨ 3 = 2) by omega,
            show ¬ (4 = 1 ∨ 4 = 2) by omega, if_false]
          grind
  rw [step 4 (Nat.le_refl _), LH, LH]
  congr 1; funext x
  apply prodTo_congr; intro j hj
  rw [cX, cX]; simp only [hj, if_true]

open Classical in
noncomputable def inI (N : Nat) (ν : Nat → Int) (b : Nat → Bool) (k : Nat → Int) : ℝ :=
  iv (∀ i, i < 𝐧 → (k i - shI N ν b i).natAbs ≤ gr.K N)
theorem masses {ε : ℝ} (hε : 0 < ε) : Ev (fun N => ∀ ν b x (θ : ℝ), Adm ν → Bdd 𝐧 381207552 x → θ = 0 ∨ θ = 1 →
    1 - ε ≤ EA (gr.h N) (gr.K N) 𝐧 (fun k => inI N ν b k * prodTo 4 (fun j =>
      if b j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) (fun i => xh x i + θ * (r2 * dh ν i)) else 1)) ∧
    gr.E 𝐧 N (fun y => prodTo 4 (fun j =>
      if b j then Kb (gr.h N) (gr.K N) j y (fun i => xh x i + θ * (r2 * dh ν i)) else 1)) ≤ 1) := by
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ 11264 * e ≤ ε := by
    rcases Std.le_total (a := ε) (b := 1) with h | h
    · exact ⟨ε / 11264, by grind, by grind, by grind⟩
    · exact ⟨1 / 11264, by grind, by grind, by grind⟩
  have a : ∀ θ : ℝ, θ = 0 ∨ θ = 1 → _ := fun θ hθ => ev_forall_int 381207552 (fun x hx => ev_forall_int 40000
    (fun ν hν => ev_in he (ctr_bound hx hν hθ) hν))
  refine ((a 0 (Or.inl rfl)).and (a 1 (Or.inr rfl))).mono (fun N hN ν b x θ hν hx hθ => ⟨?_, ?_⟩)
  · have e1 := EA_prod (gr.h N) (gr.K N) 𝐧 (fun i a => iv ((a - shI N ν b i).natAbs ≤ gr.K N) *
      (if vis b i then ker (gr.h N) (gr.K N) (gr.h N * (a : ℝ)) (xh x i + θ * (r2 * dh ν i)) else 1))
    refine Std.le_trans ?_ (Std.le_of_eq (e1.symm.trans (congrArg (EA (gr.h N) (gr.K N) 𝐧) (funext fun k => by
      rw [inI, iv_forall, prod_vis, ← prodTo_mul]; rfl))))
    have p := one_sub_pow_ge (Std.le_of_lt he) he1 𝐧
    rw [Noise.cast_lit, ← prodTo_const] at p
    refine Std.le_trans (by grind) (Std.le_trans p (prodTo_le (fun _ _ => by grind) (fun i _ => ?_)))
    unfold shI
    split
    · rcases hθ with e | e <;> rw [e]
      · exact hN.1 _ (hx.2 i) _ (hν.1.2 i)
      · exact hN.2 _ (hx.2 i) _ (hν.1.2 i)
    · have := E1_mono_supp (gr.h N) (gr.K N) (fun _ => 1) (fun a => iv ((a - 0).natAbs ≤ gr.K N) * 1) (fun a ha => by
        rw [iv_true (by omega)]; grind)
      rw [(mean_E1 _ _).const] at this
      grind
  · rw [funext (fun y => prod_vis _ _ b y _), gr.E_prod 𝐧 N (fun i y =>
      if vis b i then ker (gr.h N) (gr.K N) y (xh x i + θ * (r2 * dh ν i)) else 1)]
    refine Std.le_trans (prodTo_le (g := fun _ => 1) ?_ ?_) (Std.le_of_eq (prodTo_one _))
    · intro i _
      apply (Pos.of_mean (mean_E1 _ _)).nonneg; intro a
      split
      · exact Std.le_of_lt (ker_pos (gr.pos N) _ _ _)
      · grind
    · intro i _
      split
      · rcases hθ with e | e <;> rw [e]
        · rw [show xh x i + 0 * (r2 * dh ν i) = xh x i by grind, xh_grid N]; exact E1_ker_le (gr.pos N) _ _
        · rw [show xh x i + 1 * (r2 * dh ν i) = ctr ν x i by unfold ctr; grind, ctr_grid N]; exact E1_ker_le (gr.pos N) _ _
      · rw [(mean_E1 _ _).const]; exact Std.le_refl _

open Classical in
theorem M_tails : Ev (fun N => ∀ ν b, Adm ν →
    gr.E 𝐧 N (fun y => iv (8 < Mv 𝐧 (shR ν b) y) * Mv 𝐧 (shR ν b) y) ≤ 1 / 2 ^ 279 ∧
    gr.E 𝐧 N (fun y => iv (8 < Mv 𝐧 (shR ν b) y) * (Mv 𝐧 (shR ν b) y * Mv 𝐧 (shR ν b) y)) ≤ 1 / 2 ^ 276 ∧
    gr.E 𝐧 N (fun y => iv (3 < Mv 𝐧 (shR ν b) y) * Mv 𝐧 (shR ν b) y) ≤ 1 / 2 ^ 77) := by
  have h8 : (0 : ℝ) < 8 := by grind
  have h3 : (0 : ℝ) < 3 := by grind
  have h32 : (0 : ℝ) ≤ 3 / 2 := by grind
  have n3 : (3 / 2 * 2 ^ 79 : ℝ) * 2 ^ 77 ≤ 3 ^ 99 := by grind
  have two : ∀ n : Nat, (0 : ℝ) < 2 ^ n := Noise.pow_pos' (by grind)
  have e8 : ∀ n : Nat, (8 : ℝ) ^ n = 2 ^ (3 * n) := fun n => by rw [Noise.pow_mul']; congr 1; grind
  have n1 : ∀ c a : Nat, (3 / 2 * 2 ^ c : ℝ) * 2 ^ a ≤ 2 ^ (c + a + 1) := fun c a => by
    rw [Semiring.pow_succ, Semiring.pow_add]
    have := mul_pos' (two c) (two a)
    generalize (2 : ℝ) ^ c = u at *
    generalize (2 : ℝ) ^ a = w at *
    grind
  have y2 : (((99 : Nat) : ℝ) + 1) * ((99 : Nat) : ℝ) * (2 * Bh2) ≤ ((79 : Nat) : ℝ) * (693 / 1000) := by
    rw [Noise.cast_lit, Noise.cast_lit 79]; unfold Bh2; grind
  have x1 := exp_le_pow (y := (((188 : Nat) : ℝ) + 1) * ((188 : Nat) : ℝ) * (2 * Bh2)) 284 (by
    rw [Noise.cast_lit, Noise.cast_lit 284]; unfold Bh2; grind)
  have x2 := exp_le_pow 79 y2
  refine ((ev_moment 188).and (ev_moment 99)).mono (fun N hN ν b hν => ?_)
  have m1 := Std.le_trans (hN.1 ν b hν) (mul_le_left h32 x1)
  have m2 := Std.le_trans (hN.2 ν b hν) (mul_le_left h32 x2)
  have pos : ∀ y, 0 < Mv 𝐧 (shR ν b) y := fun y => exp_pos _
  have t1 := tail_le (gr.mean_E 𝐧 N) pos h8 (two 279) 1 188 m1 (by rw [e8]; exact n1 284 279)
  have t2 := tail_le (gr.mean_E 𝐧 N) pos h8 (two 276) 2 187 m1 (by rw [e8]; exact n1 284 276)
  have t3 := tail_le (gr.mean_E 𝐧 N) pos h3 (two 77) 1 99 m2 n3
  simp only [Semiring.pow_one, Semiring.pow_two] at t1 t2 t3
  exact ⟨t1, t2, t3⟩

end Rej
