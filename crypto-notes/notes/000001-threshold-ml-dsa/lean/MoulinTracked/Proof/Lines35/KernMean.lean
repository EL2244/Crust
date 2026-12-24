import MoulinTracked.Proof.Lines35.KernDig
import MoulinTracked.Proof.Lines35.KernGen
import MoulinTracked.Proof.Lines35.KernLow

open Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines35.Kern

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Lines35.High MoulinTracked.Proof.Lines35.Zero

noncomputable def sS : ℝ := 2 * √2575222

lemma sS_sq : sS ^ 2 = 10300888 := by rw [sS, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma sS_pos : 0 < sS := by unfold sS; positivity

def wl (a : Fin H) (x : Fin 89) : ℕ := Zero.wt (lineType a) x

lemma zl_val (a : Fin H) (l : Fin 4 → Bool) (m : Fin 89 → Bool) (e1 e2 : Bool) : zl a (Fin.append l m, e1, e2) =
    ((if e1 then 40 else -40) + ∑ x, sgn l x) * ((if e2 then 21 else -21) + ∑ x, wl a x * sgn m x) / sS := by
  have hG := typ a
  have h1 : ∑ x : Fin (4 + 89), (if x.val < 4 then (if Fin.append l m x = true then (1 : ℝ) else -1) else 0) = ∑ x, sgn l x := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd, add_lt_iff_neg_left, not_lt_zero,
      if_false, sum_const_zero, add_zero, sgn]
  have h2 : ∑ x : Fin (4 + 89), (if x.val < 4 then 0 else (lines.w a x : ℝ) * (if Fin.append l m x = true then (1 : ℝ) else -1)) =
      ∑ x : Fin 89, wl a x * sgn m x := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_right, Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd, add_lt_iff_neg_left, not_lt_zero,
      if_false, sum_const_zero, zero_add, hG.w, sgn, Int.cast_natCast, wl]
  unfold zl PLines.tl
  rw [hG.σ, hG.low, hG.h, ← h1, ← h2, sS]
  cases e1 <;> cases e2 <;> simp <;> ring

lemma ssum_add {n : ℕ} (w : Fin n → ℕ) (ζ σ : Fin n → Bool) :
    ∑ x, (w x : ℝ) * sgn σ x = ssum w ζ σ true + ssum w ζ σ false := by
  simp only [ssum, Int.cast_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold sgn; cases ζ x <;> cases σ x <;> simp

lemma ssum_sub {n : ℕ} (w : Fin n → ℕ) (ζ σ : Fin n → Bool) :
    ∑ x, (w x : ℝ) * sgn (fun x => σ x == ζ x) x = ssum w ζ σ true - ssum w ζ σ false := by
  simp only [ssum, Int.cast_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by unfold sgn; cases h : ζ x <;> cases h' : σ x <;> simp [h, h']

lemma off_add (c : ℤ) (e : Bool × Bool) : (if e.1 then (c : ℝ) else -c) = off c e true + off c e false ∧
    (if e.2 then (c : ℝ) else -c) = off c e true - off c e false := by
  obtain ⟨_ | _, _ | _⟩ := e <;> simp [off]

theorem mean_eq (F : ℝ → ℝ → ℝ) (a : Fin H) (ζl : Fin 4 → Bool) (ζh : Fin 89 → Bool) :
    mean (fun ω ω' => F (zl a ω) (zl a ω')) (Fin.append ζl ζh) = (∑ ω : Low, ∑ e : Bool × Bool,
      sg2 (side (wl a) ζh true) (side (wl a) ζh false) (fun p q => F ((lA ζl ω true + lA ζl ω false) * (p + q) / sS)
        ((lA ζl ω true - lA ζl ω false) * (p - q) / sS)) (off 21 e true) (off 21 e false)) / 2 ^ 97 := by
  unfold mean
  refine congrArg (· / (2 : ℝ) ^ 97) ?_
  rw [← (Fin.appendEquiv 4 89).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  simp only [sg2, ← sum_signs]
  have hm : ∀ m, mulS (Fin.appendEquiv 4 89 (l, m)) (Fin.append ζl ζh) =
      Fin.append (fun x => l x == ζl x) fun x => m x == ζh x := fun m => funext fun x => by
    refine Fin.addCases (m := 4) (n := 89) (fun i => ?_) (fun i => ?_) x <;> simp [mulS, Fin.appendEquiv]
  have key : ∀ (m : Fin 89 → Bool) (e1 e2 e1' e2' : Bool),
      F (zl a (Fin.appendEquiv 4 89 (l, m), e1, e2)) (zl a (mulS (Fin.appendEquiv 4 89 (l, m)) (Fin.append ζl ζh), e1', e2')) =
      F ((lA ζl (l, e1, e1') true + lA ζl (l, e1, e1') false) * (((off 21 (e2, e2') true + ssum (wl a) ζh m true : ℤ) : ℝ) +
          ((off 21 (e2, e2') false + ssum (wl a) ζh m false : ℤ) : ℝ)) / sS)
        ((lA ζl (l, e1, e1') true - lA ζl (l, e1, e1') false) * (((off 21 (e2, e2') true + ssum (wl a) ζh m true : ℤ) : ℝ) -
          ((off 21 (e2, e2') false + ssum (wl a) ζh m false : ℤ) : ℝ)) / sS) := fun m e1 e2 e1' e2' => by
    have l1 := ssum_add (fun _ => 1) ζl l
    have l2 := ssum_sub (fun _ => 1) ζl l
    have o1 := off_add 40 (e1, e1')
    have o2 := off_add 21 (e2, e2')
    simp only [Nat.cast_one, one_mul, Int.cast_ofNat] at l1 l2 o1 o2
    rw [hm, show Fin.appendEquiv 4 89 (l, m) = Fin.append l m from rfl, zl_val, zl_val, l1, l2, o1.1, o1.2, o2.1, o2.2,
      ssum_add (wl a) ζh m, ssum_sub (wl a) ζh m]
    simp only [lA]
    push_cast
    congr 2 <;> ring
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, key, sum_add_distrib]
  ring

noncomputable def al : ℝ := 24 / 49 / 10300888
noncomputable def be : ℝ := 24 / 10300888

lemma Kc_fE (A B p q : ℝ) : Kc (24 / 25) ((A + B) * (p + q) / sS) ((A - B) * (p - q) / sS) =
    (√(1 - (24 / 25) ^ 2))⁻¹ * Real.exp (fE al be A B p q) := by
  unfold Kc
  rw [← add_div _ _ sS, ← sub_div _ _ sS, div_pow _ sS, div_pow _ sS, sS_sq]
  congr 2
  unfold fE al be
  ring

lemma expand_sum (k : ℕ) (s : ℤ) (g : ℤ × ℤ → ℝ) : ((expand k s).map g).sum =
    ((pairs k).map fun x => (x.1 : ℝ) * g (x.2.1, s * ((x.2.2 : ℤ) - 4))).sum := by
  unfold expand
  induction pairs k with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons]

lemma low_eq (ζ : Fin 4 → Bool) (p q : ℤ) : ∑ ω : Low, Real.exp (fE al be (lA ζ ω true) (lA ζ ω false) p q) =
    2 * (low al be (k0 ζ) p.natAbs q.natAbs + low al be (4 - k0 ζ) q.natAbs p.natAbs) := by
  obtain ⟨s, hs, h1, h2⟩ : ∃ s ∈ [(1 : ℤ), -1], (∀ a b : ℝ, fE al be a (s * b) p q = fE al be a b p.natAbs q.natAbs) ∧
      ∀ a b : ℝ, fE al be (s * b) a p q = fE al be a b q.natAbs p.natAbs := by
    simp only [Nat.cast_natAbs, Int.cast_abs]
    rcases le_total (0 : ℝ) p with hp | hp <;> rcases le_total (0 : ℝ) q with hq | hq
    · exact ⟨1, by simp, by simp only [abs_of_nonneg hp, abs_of_nonneg hq, fE]; constructor <;> intros <;> push_cast <;> ring⟩
    · exact ⟨-1, by simp, by simp only [abs_of_nonneg hp, abs_of_nonpos hq, fE]; constructor <;> intros <;> push_cast <;> ring⟩
    · exact ⟨-1, by simp, by simp only [abs_of_nonpos hp, abs_of_nonneg hq, fE]; constructor <;> intros <;> push_cast <;> ring⟩
    · exact ⟨1, by simp, by simp only [abs_of_nonpos hp, abs_of_nonpos hq, fE]; constructor <;> intros <;> push_cast <;> ring⟩
  have hneg : ∀ a b : ℝ, fE al be (-a) (-b) p q = fE al be a b p q := fun a b => by unfold fE; ring
  have := congrArg (fun M => (M.map fun x : ℤ × ℤ => Real.exp (fE al be x.1 x.2 p q)).sum) (low_ms ζ s hs)
  simp only [Multiset.map_map, Multiset.map_coe, Multiset.sum_coe, List.map_append, List.sum_append, List.map_map,
    expand_sum, Function.comp, Prod.swap, Int.cast_neg, hneg, Int.cast_mul, h1, h2, Int.cast_sub, Int.cast_natCast,
    Int.cast_ofNat] at this
  rw [Finset.sum, this, low, low]
  ring

lemma sg_even {M : Type} [AddCommMonoid M] (l : List ℕ) (f : ℕ → M) (x : ℤ) :
    sg l (fun y => f y.natAbs) (-x) = sg l (fun y => f y.natAbs) x := by
  induction l generalizing x with
  | nil => simp [sg]
  | cons w l ih => rw [sg, sg, show -x + w = -(x - w) by ring, show -x - w = -(x + w) by ring, ih, ih, add_comm]

lemma sg2_comm {M : Type} [AddCommMonoid M] (l l' : List ℕ) (F : ℤ → ℤ → M) (x y : ℤ) :
    sg2 l l' F x y = sg2 l' l (fun q p => F p q) y x := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih =>
    have : sg2 (w :: l) l' F x y = sg2 l l' F (x + w) y + sg2 l l' F (x - w) y := rfl
    rw [this, ih, ih]
    exact (sg_add l' _ _ y).symm

lemma sg2_off (l l' : List ℕ) (f : ℕ → ℕ → ℝ) : ∑ e : Bool × Bool, sg2 l l' (fun p q => f p.natAbs q.natAbs) (off 21 e true)
    (off 21 e false) = 2 * (sg2 l l' (fun p q => f p.natAbs q.natAbs) 21 0 + sg2 l l' (fun p q => f p.natAbs q.natAbs) 0 21) := by
  have h1 : sg2 l l' (fun p q => f p.natAbs q.natAbs) (-21) 0 = sg2 l l' (fun p q => f p.natAbs q.natAbs) 21 0 :=
    sg_even l (fun p => sg l' (fun q => f p q.natAbs) 0) 21
  have h2 : sg2 l l' (fun p q => f p.natAbs q.natAbs) 0 (-21) = sg2 l l' (fun p q => f p.natAbs q.natAbs) 0 21 :=
    congrArg (sg l · 0) (funext fun p => sg_even l' (f p.natAbs) 21)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, off]
  simp [h1, h2]
  ring

lemma sg2_lin {κ : Type} (s : Finset κ) (l l' : List ℕ) (c : ℝ) (F : κ → ℤ → ℤ → ℝ) (x y : ℤ) :
    ∑ i ∈ s, sg2 l l' (fun p q => c * F i p q) x y = c * sg2 l l' (fun p q => ∑ i ∈ s, F i p q) x y := by
  have e : ∀ (l : List ℕ) (φ : ℤ → ℝ) x, c * sg l φ x = sg l (fun y => c * φ y) x := fun l φ x =>
    (sg_map (AddMonoidHom.mulLeft c) l φ x).symm
  simp only [sg2, e, mul_sum, sg_sum]

lemma sg2_zero (l l' : List ℕ) (k k' : ℕ) (F : ℤ → ℤ → ℝ) (x y : ℤ) :
    sg2 (l ++ List.replicate k 0) (l' ++ List.replicate k' 0) F x y = 2 ^ (k + k') * sg2 l l' F x y := by
  have e : ∀ (c : ℝ) (l : List ℕ) (φ : ℤ → ℝ) x, sg l (fun y => c * φ y) x = c * sg l φ x := fun c l φ x =>
    sg_map (AddMonoidHom.mulLeft c) l φ x
  have z : ∀ (k : ℕ) (φ : ℤ → ℝ), sg (List.replicate k 0) φ = fun x => 2 ^ k * φ x := fun k φ =>
    funext fun x => by rw [sg_zero]; simp
  simp only [sg2, sg_append, z, e]
  ring

theorem mean_Kc (a : Fin H) (ζl : Fin 4 → Bool) (ζh : Fin 89 → Bool) {l l' : List ℕ} {k k' : ℕ}
    (h1 : (side (wl a) ζh true).Perm (l ++ List.replicate k 0)) (h2 : (side (wl a) ζh false).Perm (l' ++ List.replicate k' 0)) :
    mean (fun ω ω' => Kc (24 / 25) (zl a ω) (zl a ω')) (Fin.append ζl ζh) = (√(1 - (24 / 25) ^ 2))⁻¹ * 2 ^ (k + k') * 4 *
      (sg2 l l' (fun p q => low al be (k0 ζl) p.natAbs q.natAbs) 21 0 + sg2 l l' (fun p q => low al be (k0 ζl) p.natAbs q.natAbs) 0 21 +
      (sg2 l' l (fun p q => low al be (4 - k0 ζl) p.natAbs q.natAbs) 21 0 +
        sg2 l' l (fun p q => low al be (4 - k0 ζl) p.natAbs q.natAbs) 0 21)) / 2 ^ 97 := by
  have hp : ∀ (F : ℤ → ℤ → ℝ) x y, sg2 (side (wl a) ζh true) (side (wl a) ζh false) F x y = 2 ^ (k + k') * sg2 l l' F x y := fun F x y => by
    rw [← sg2_zero, sg2, sg2, sg_perm h1]
    exact congrArg (sg _ · x) (funext fun p => sg_perm h2 _ y)
  have ha : ∀ (F G : ℤ → ℤ → ℝ) x y, sg2 l l' (fun p q => 2 * (F p q + G p q)) x y = 2 * (sg2 l l' F x y + sg2 l l' G x y) :=
    fun F G x y => by simp only [sg2, two_mul, sg_add]
  rw [mean_eq, sum_comm]
  simp only [Kc_fE, sg2_lin, low_eq, hp, ha, ← mul_sum, sum_add_distrib]
  rw [sg2_off l l' fun p q => low al be (k0 ζl) p q, sg2_off l l' fun p q => low al be (4 - k0 ζl) q p,
    sg2_comm l' l _ 21 0, sg2_comm l' l _ 0 21]
  ring

end MoulinTracked.Proof.Lines35.Kern
