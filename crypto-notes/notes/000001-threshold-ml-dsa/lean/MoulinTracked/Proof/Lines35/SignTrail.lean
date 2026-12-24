import MoulinTracked.Proof.Lines35.SignWalk
open MoulinTracked.Proof.Signs35.Names

open Finset
open scoped Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sign

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

def haf (n : ℕ) : ℕ := if Even n then (n - 1)‼ else 0

lemma haf_step (n : ℕ) : haf (n + 2) = (n + 1) * haf n := by
  unfold haf
  by_cases h : Even n
  · rw [if_pos h, if_pos (by simpa [Nat.even_add] using h)]
    exact Nat.doubleFactorial_add_one n
  · rw [if_neg h, if_neg (by simpa [Nat.even_add] using h), mul_zero]

noncomputable def lw (ψ : ι × Fin XS → ℝ) (a : ι) (T : Finset (Fin XS)) : ℝ := haf T.card * ∏ x ∈ T, ψ (a, x)

def cnt (c : ι × Fin XS → ℕ) (S : Names.Sub ι XS) : ℕ := ∑ e ∈ inc S, c e

noncomputable def ZH (G : PLines ι Pt XS) (c : ι × Fin XS → ℕ) (ψ : ι × Fin XS → ℝ) (n : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ S ∈ Ev G n, pw (lw ψ) S * h (cnt c S)

variable {G : PLines ι Pt XS} {D : ℕ} {c : ι × Fin XS → ℕ} {ψ : ι × Fin XS → ℝ}

lemma pw_nn (h : ∀ e, 0 ≤ ψ e) (S : Names.Sub ι XS) : 0 ≤ pw (lw ψ) S :=
  prod_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => h _)

lemma ZH_nn (hψ : ∀ e, 0 ≤ ψ e) (n) {h : ℕ → ℝ} (hh : ∀ t, 0 ≤ h t) : 0 ≤ ZH G c ψ n h :=
  sum_nonneg fun S _ => mul_nonneg (pw_nn hψ S) (hh _)

lemma lw_peel (a : ι) {T : Finset (Fin XS)} {x : Fin XS} (hx : x ∈ T) :
    lw ψ a T = ∑ y ∈ T.erase x, ψ (a, x) * ψ (a, y) * lw ψ a ((T.erase x).erase y) := by
  have hc := card_erase_add_one hx
  rcases hn : (T.erase x).card with _ | n
  · rw [card_eq_zero.1 hn, sum_empty, lw, show T.card = 1 by omega]; simp [haf]
  · rw [sum_congr rfl (g := fun _ => (haf n : ℝ) * ∏ z ∈ T, ψ (a, z)) fun y hy => ?_, sum_const, hn, lw,
      show T.card = n + 2 by omega, haf_step]
    · simp [mul_assoc]
    · have := card_erase_add_one hy
      rw [lw, show ((T.erase x).erase y).card = n by omega, ← mul_prod_erase T _ hx, ← mul_prod_erase _ _ hy]; ring

lemma cnt_rm {S : Names.Sub ι XS} {b : ι} {x y : Fin XS} (hx : x ∈ S b) (hy : y ∈ (S b).erase x) :
    cnt c S = cnt c (rm S b x y) + c (b, y) + c (b, x) := by
  have h1 : (b, x) ∈ inc S := mem_inc.2 hx
  have h2 : (b, y) ∈ (inc S).erase (b, x) :=
    mem_erase.2 ⟨fun e => (mem_erase.1 hy).1 (Prod.mk.inj e).2, mem_inc.2 (mem_erase.1 hy).2⟩
  rw [cnt, cnt, inc_rm, ← sum_erase_add _ _ h1, ← sum_erase_add _ _ h2]

lemma peel (hψ : ∀ e, 0 ≤ ψ e) {h : ℕ → ℝ} (hh : ∀ t, 0 ≤ h t) (F : Finset (Names.Sub ι XS)) (b : ι) (x : Fin XS)
    (B : Fin XS → Finset (Names.Sub ι XS)) (hx : ∀ S ∈ F, x ∈ S b) (hB : ∀ S ∈ F, ∀ y ∈ (S b).erase x, rm S b x y ∈ B y) :
    ∑ S ∈ F, pw (lw ψ) S * h (cnt c S) ≤ ψ (b, x) * ∑ y ∈ univ.erase x, ψ (b, y) *
      ∑ S ∈ B y, pw (lw ψ) S * h (cnt c S + c (b, y) + c (b, x)) := by
  let f : Fin XS → Names.Sub ι XS → ℝ := fun y S => pw (lw ψ) S * h (cnt c S + c (b, y) + c (b, x))
  have e : ∀ S ∈ F, pw (lw ψ) S * h (cnt c S) =
      ∑ y ∈ univ.erase x, if y ∈ (S b).erase x then ψ (b, x) * (ψ (b, y) * f y (rm S b x y)) else 0 := fun S hS => by
    rw [← sum_filter, show (univ.erase x).filter (· ∈ (S b).erase x) = (S b).erase x by
      ext y; simp only [mem_filter, mem_erase, mem_univ]; tauto, pw, ← mul_prod_erase univ _ (mem_univ b),
      lw_peel b (hx S hS), sum_mul, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have p : ∏ a ∈ univ.erase b, lw ψ a (rm S b x y a) = ∏ a ∈ univ.erase b, lw ψ a (S a) :=
      prod_congr rfl fun a ha => by simp [rm, Function.update_of_ne (ne_of_mem_erase ha)]
    simp only [f, pw]
    rw [← cnt_rm (hx S hS) hy, ← mul_prod_erase univ _ (mem_univ b), p, show rm S b x y b = ((S b).erase x).erase y by simp [rm]]
    ring
  rw [sum_congr rfl e, sum_comm, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter, ← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hψ _)) (hψ _)
  rw [← sum_image (s := F.filter fun S => y ∈ (S b).erase x) (g := fun S => rm S b x y) (f := f y)
    (fun S hS S' hS' h => rm_inj (hx S (mem_filter.1 hS).1) (mem_filter.1 hS).2
      (hx S' (mem_filter.1 hS').1) (mem_filter.1 hS').2 h)]
  refine sum_le_sum_of_subset_of_nonneg (fun S' hS' => ?_) fun S' _ _ => mul_nonneg (pw_nn hψ S') (hh _)
  obtain ⟨S, hS, rfl⟩ := mem_image.1 hS'
  exact hB S (mem_filter.1 hS).1 y (mem_filter.1 hS).2

lemma sum_line (a : ι) (x : Fin XS) (f : ι × Fin XS → ℝ) :
    ∑ e, St G true (a, x) e * f e = ∑ y ∈ univ.erase x, f (a, y) := by
  rw [Fintype.sum_prod_type, sum_eq_single a (fun b _ hb => by simp [St, Step, hb]) (by simp), ← filter_ne', sum_filter]
  exact sum_congr rfl fun y _ => by by_cases h : y = x <;> simp [St, Step, h]

lemma sum_point (a : ι) (x : Fin XS) (f : ι × Fin XS → ℝ) :
    ∑ e, St G false (a, x) e * f e = ∑ b ∈ nb G a x, f (b, x) := by
  rw [Fintype.sum_prod_type, nb, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single x (fun y _ hy => by simp [St, Step, hy]) (by simp)]
  by_cases h : b ≠ a ∧ G.pt b x = G.pt a x <;> simp [St, Step, h]

lemma Cl_pass (ws a x r g) : Cl G c (ψ :: ψ :: ws) false (a, x) r g = ∑ b ∈ nb G a x, ψ (b, x) * ∑ y ∈ univ.erase x,
    ψ (b, y) * Cl G c ws false (b, y) r fun u => g (u + c (b, y) + c (b, x)) := by
  rw [Cl_cons, sum_point]
  exact sum_congr rfl fun b _ => by rw [Bool.not_false, Cl_cons, sum_line]; rfl

theorem fam (hG : Geo8 G D) (hψ : ∀ e, 0 ≤ ψ e) (a1 : ι) (x0 : Fin XS) : ∀ (n : ℕ) (a : ι) (x : Fin XS) {h : ℕ → ℝ},
    (∀ t, 0 ≤ h t) → G.pt a x ≠ G.pt a1 x0 → ∑ S ∈ Fam G a1 x0 a x n, pw (lw ψ) S * h (cnt c S) ≤ ∑ j ∈ range n,
      Cl G c (List.replicate (2 * j + 2) ψ) false (a, x) (a1, x0) fun u => ZH G c ψ (n - 1 - j) fun t => h (t + u) := by
  intro n
  induction n with
  | zero =>
    intro a x h _ hne
    rw [sum_eq_zero, sum_range_zero]
    intro S hS
    obtain ⟨b, -, hb⟩ := exists_nb hG hne hS
    have h0 := (mem_filter.1 hS).2.1
    have := card_pos.2 ⟨_, mem_inc.2 hb⟩
    omega
  | succ n ih =>
    intro a x h hh hne
    let B : ι → Fin XS → Finset (Names.Sub ι XS) := fun b y =>
      if G.pt b y = G.pt a1 x0 then (if b ≠ a1 then Ev G n else ∅) else Fam G a1 x0 b y n
    have h1 : ∑ S ∈ Fam G a1 x0 a x (n + 1), pw (lw ψ) S * h (cnt c S) ≤ ∑ b ∈ nb G a x,
        ∑ S ∈ (Fam G a1 x0 a x (n + 1)).filter (fun S => x ∈ S b), pw (lw ψ) S * h (cnt c S) := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun S hS => ?_
      obtain ⟨b, hb, hx⟩ := exists_nb hG hne hS
      have := single_le_sum (f := fun b => if x ∈ S b then pw (lw ψ) S * h (cnt c S) else 0)
        (fun c _ => by split_ifs; exacts [mul_nonneg (pw_nn hψ S) (hh _), le_rfl]) hb
      simpa [hx] using this
    have h2 : ∀ b ∈ nb G a x, ∀ S ∈ (Fam G a1 x0 a x (n + 1)).filter (fun S => x ∈ S b), ∀ y ∈ (S b).erase x,
        rm S b x y ∈ B b y := by
      intro b hb S hS y hy
      have hbx := (mem_filter.1 hb).2.2
      obtain ⟨hS, hx⟩ := mem_filter.1 hS
      obtain ⟨c1, -, c3, c4⟩ := (mem_filter.1 hS).2
      have hc := card_rm hx hy
      have hd := dg_rm G hx hy
      simp only [B]
      split_ifs with e1 e2
      · refine mem_filter.2 ⟨mem_univ _, fun p => ?_, by omega⟩
        have := c4 p; have := hd p
        rw [hbx, e1] at this
        show Even (dg G (rm S b x y) p)
        rw [Nat.even_iff] at *
        omega
      · exfalso
        obtain rfl : b = a1 := not_not.1 e2
        obtain rfl : y = x0 := hG.pos _ _ _ _ e1
        exact c3 (mem_erase.1 hy).2
      · refine mem_filter.2 ⟨mem_univ _, by omega, by simp [rm], fun h => c3 (rm_sub S b x y a1 h), fun p => ?_⟩
        have := c4 p; have := hd p
        rw [hbx] at this
        rw [Nat.even_iff] at *
        omega
    have h3 : ∀ b y {g : ℕ → ℝ}, (∀ t, 0 ≤ g t) → ∑ S ∈ B b y, pw (lw ψ) S * g (cnt c S) ≤
        St G false (b, y) (a1, x0) * ZH G c ψ n g + ∑ j ∈ range n, Cl G c (List.replicate (2 * j + 2) ψ) false (b, y)
          (a1, x0) fun u => ZH G c ψ (n - 1 - j) fun t => g (t + u) := by
      intro b y g hg
      have hs := sum_nonneg (s := range n) fun j _ => Cl_nn (G := G) (c := c) (pos_rep hψ (2 * j + 2)) false (b, y) (a1, x0)
        (g := fun u => ZH G c ψ (n - 1 - j) fun t => g (t + u)) fun u => ZH_nn hψ _ fun _ => hg _
      have hz := mul_nonneg (St_nn (G := G) false (b, y) (a1, x0)) (ZH_nn (G := G) (c := c) hψ n hg)
      simp only [B]
      split_ifs with e1 e2
      · rw [St, if_pos ⟨e2.symm, hG.pos _ _ _ _ e1.symm, e1.symm⟩, one_mul]
        exact le_add_of_nonneg_right hs
      · rw [sum_empty]; exact add_nonneg hz hs
      · exact (ih b y hg e1).trans (le_add_of_nonneg_left hz)
    refine h1.trans ((sum_le_sum fun b hb => (peel hψ hh _ b x (B b) (fun S hS => (mem_filter.1 hS).2) (h2 b hb)).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (h3 b y (g := fun t => h (t + c (b, y) + c (b, x))) fun _ => hh _) (hψ _)) (hψ _))).trans (le_of_eq ?_))
    rw [sum_range_succ', add_comm]
    simp only [List.replicate_succ (n := 2 * _ + 2 + 1),
      List.replicate_succ (n := 2 * _ + 2), mul_add, sum_add_distrib, mul_sum]
    congr 1
    · rw [show List.replicate (2 * 0 + 2) ψ = [ψ, ψ] from rfl, Cl_pass]
      simp only [mul_sum, Cl, Wm, fl, List.length_nil, zero_add, add_assoc, Nat.add_sub_cancel, Nat.sub_zero]
    · simp only [Cl_pass, mul_sum, add_assoc, show ∀ j, n + 1 - 1 - (j + 1) = n - 1 - j from fun j => by omega]
      rw [sum_comm (s := range n)]
      exact sum_congr rfl fun b _ => sum_comm

theorem root (hG : Geo8 G D) (hψ : ∀ e, 0 ≤ ψ e) (n : ℕ) (e : ι × Fin XS) {h : ℕ → ℝ} (hh : ∀ t, 0 ≤ h t) :
    ∑ S ∈ (Ev G (n + 1)).filter (fun S => e ∈ inc S), pw (lw ψ) S * h (cnt c S) ≤ ∑ l ∈ Icc 4 (n + 1), ψ e *
      Cl G c (List.replicate (2 * l - 1) ψ) true e e fun u => ZH G c ψ (n + 1 - l) fun t => h (t + u + c e) := by
  obtain ⟨a1, x0⟩ := e
  refine (peel hψ hh _ a1 x0 (fun y => Fam G a1 x0 a1 y n) (fun S hS => mem_inc.1 (mem_filter.1 hS).2)
    fun S hS y hy => ?_).trans ?_
  · obtain ⟨hS, hx⟩ := mem_filter.1 hS
    obtain ⟨c1, c2⟩ := (mem_filter.1 hS).2
    have hc := card_rm (mem_inc.1 hx) hy
    refine mem_filter.2 ⟨mem_univ _, by omega, by simp [rm], by simp [rm], fun p => ?_⟩
    have h3 : Even (dg G S p) := c1 p
    have := dg_rm G (mem_inc.1 hx) hy p
    rw [Nat.even_iff] at *
    omega
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
    (fam hG hψ a1 x0 n a1 y (h := fun t => h (t + c (a1, y) + c (a1, x0))) (fun _ => hh _)
      fun h => (mem_erase.1 hy).1 (hG.pos _ _ _ _ h)) (hψ _)).trans (le_of_eq ?_)) (hψ _)
  let f : ℕ → ℝ := fun l => Cl G c (List.replicate (2 * l - 1) ψ) true (a1, x0) (a1, x0)
    fun u => ZH G c ψ (n + 1 - l) fun t => h (t + u + c (a1, x0))
  have e1 : ∀ j, f (j + 2) = ∑ y ∈ univ.erase x0, ψ (a1, y) * Cl G c (List.replicate (2 * j + 2) ψ) false (a1, y) (a1, x0)
      fun u => ZH G c ψ (n - 1 - j) fun t => h (t + u + c (a1, y) + c (a1, x0)) := fun j => by
    simp only [f]
    rw [show 2 * (j + 2) - 1 = 2 * j + 2 + 1 by omega, List.replicate_succ, Cl_cons, sum_line,
      show n + 1 - (j + 2) = n - 1 - j by omega]
    simp only [add_assoc, Bool.not_true]
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl fun j _ => (e1 j).symm, range_eq_Ico, sum_Ico_add' f 0 n 2]
  refine (sum_subset (fun l hl => ?_) fun l hl hl' => by_contra fun h0 => ?_).symm
  · simp only [mem_Icc, mem_Ico] at hl ⊢; omega
  · have r := reach_of_ne h0
    rw [List.length_replicate] at r
    simp only [mem_Icc, mem_Ico] at hl hl'
    obtain rfl | rfl : l = 2 ∨ l = 3 := by omega
    exacts [not_reach3 hG _ r, not_reach5 hG _ r]

end MoulinTracked.Proof.Lines35.Sign
