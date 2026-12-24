import MoulinTracked.Proof.Lines35.LibNamesTrA

open Finset
open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

noncomputable def Fam (G : PLines ι Pt XS) (a1 : ι) (x0 : Fin XS) (a : ι) (x : Fin XS) (n : ℕ) : Finset (Sub ι XS) :=
  univ.filter fun S => (inc S).card = 2 * n ∧ x ∉ S a ∧ x0 ∉ S a1 ∧
    ∀ p, Even (dg G S p + (if G.pt a x = p then 1 else 0) + (if G.pt a1 x0 = p then 1 else 0))

noncomputable def Ev (G : PLines ι Pt XS) (n : ℕ) : Finset (Sub ι XS) :=
  univ.filter fun S : Sub ι XS => EvenS G S ∧ (inc S).card = 2 * n

lemma ZW_eq (G : PLines ι Pt XS) (W : ι → Finset (Fin XS) → ℝ) (n : ℕ) : ZW G W n = ∑ S ∈ Ev G n, pw W S := rfl

noncomputable def nb (G : PLines ι Pt XS) (a : ι) (x : Fin XS) : Finset ι :=
  univ.filter fun b => b ≠ a ∧ G.pt b x = G.pt a x

noncomputable def cw (G : PLines ι Pt XS) (om : ι → Fin XS → Fin XS → ℝ) (a1 : ι) (x0 : Fin XS) :
    ℕ → ι → Fin XS → ℝ
  | 0, a, x => ∑ b ∈ nb G a x, ∑ y ∈ univ.erase x, om b x y * if G.pt b y = G.pt a1 x0 ∧ b ≠ a1 then 1 else 0
  | j + 1, a, x => ∑ b ∈ nb G a x, ∑ y ∈ univ.erase x, om b x y * cw G om a1 x0 j b y

variable {W : ι → Finset (Fin XS) → ℝ} {om : ι → Fin XS → Fin XS → ℝ} {M cl : Fin XS → Fin XS → ℝ}
  {G : PLines ι Pt XS} {D : ℕ}

lemma cw_nonneg (hP : Peel W om M cl) (a1 : ι) (x0 : Fin XS) : ∀ j a x, 0 ≤ cw G om a1 x0 j a x
  | 0, _, x => sum_nonneg fun b _ => sum_nonneg fun y _ => mul_nonneg (hP.omn b x y) (by split_ifs <;> norm_num)
  | j + 1, _, x => sum_nonneg fun b _ => sum_nonneg fun y _ => mul_nonneg (hP.omn b x y) (cw_nonneg hP a1 x0 j b y)

lemma ZW_nonneg (hP : Peel W om M cl) (n : ℕ) : 0 ≤ ZW G W n := sum_nonneg fun S _ => pw_nonneg hP S

lemma rm_sub (S : Sub ι XS) (b : ι) (x y : Fin XS) (a : ι) {z : Fin XS} (h : z ∈ rm S b x y a) : z ∈ S a := by
  by_cases ha : a = b
  · subst ha; simp only [rm, Function.update_self, mem_erase] at h; exact h.2.2
  · simpa [rm, Function.update_of_ne ha] using h

lemma exists_nb (hG : Geo8 G D) {a1 a : ι} {x0 x : Fin XS} {n : ℕ} (hne : G.pt a x ≠ G.pt a1 x0) {S : Sub ι XS}
    (hS : S ∈ Fam G a1 x0 a x n) : ∃ b ∈ nb G a x, x ∈ S b := by
  obtain ⟨-, h2, -, h4⟩ := (mem_filter.1 hS).2
  have h := h4 (G.pt a x)
  rw [if_pos rfl, if_neg (Ne.symm hne), Nat.even_iff] at h
  have hp : 0 < dg G S (G.pt a x) := by omega
  obtain ⟨⟨b, y⟩, he⟩ := card_pos.1 hp
  obtain ⟨he1, he2⟩ := mem_filter.1 he
  obtain rfl : y = x := hG.pos b a y x he2
  exact ⟨b, mem_filter.2 ⟨mem_univ _, fun h => h2 (h ▸ mem_inc.1 he1), he2⟩, mem_inc.1 he1⟩

theorem fam_le (hG : Geo8 G D) (hP : Peel W om M cl) (a1 : ι) (x0 : Fin XS) : ∀ (n : ℕ) (a : ι) (x : Fin XS),
    G.pt a x ≠ G.pt a1 x0 →
    ∑ S ∈ Fam G a1 x0 a x n, pw W S ≤ ∑ j ∈ range n, cw G om a1 x0 j a x * ZW G W (n - 1 - j) := by
  intro n
  induction n with
  | zero =>
    intro a x hne
    rw [sum_eq_zero, sum_range_zero]
    intro S hS
    obtain ⟨b, -, hb⟩ := exists_nb hG hne hS
    have h0 := (mem_filter.1 hS).2.1
    have := card_pos.2 ⟨_, mem_inc.2 hb⟩
    omega
  | succ n ih =>
    intro a x hne
    let B : ι → Fin XS → Finset (Sub ι XS) := fun b y =>
      if G.pt b y = G.pt a1 x0 then (if b ≠ a1 then Ev G n else ∅) else Fam G a1 x0 b y n
    have h1 : ∑ S ∈ Fam G a1 x0 a x (n + 1), pw W S ≤
        ∑ b ∈ nb G a x, ∑ S ∈ (Fam G a1 x0 a x (n + 1)).filter (fun S => x ∈ S b), pw W S := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun S hS => ?_
      obtain ⟨b, hb, hx⟩ := exists_nb hG hne hS
      have := single_le_sum (f := fun b => if x ∈ S b then pw W S else 0)
        (fun c _ => by split_ifs; exacts [pw_nonneg hP S, le_rfl]) hb
      simpa [hx] using this
    have h2 : ∀ b ∈ nb G a x, ∑ S ∈ (Fam G a1 x0 a x (n + 1)).filter (fun S => x ∈ S b), pw W S ≤
        ∑ y ∈ univ.erase x, om b x y * ∑ S' ∈ B b y, pw W S' := by
      intro b hb
      have hbx := (mem_filter.1 hb).2.2
      refine fam_peel hP _ b x (B b) (fun S hS => (mem_filter.1 hS).2) fun S hS y hy => ?_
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
    have h3 : ∀ b y, ∑ S' ∈ B b y, pw W S' ≤ (if G.pt b y = G.pt a1 x0 ∧ b ≠ a1 then 1 else 0) * ZW G W n +
        ∑ j ∈ range n, cw G om a1 x0 j b y * ZW G W (n - 1 - j) := by
      intro b y
      have hs : 0 ≤ ∑ j ∈ range n, cw G om a1 x0 j b y * ZW G W (n - 1 - j) :=
        sum_nonneg fun j _ => mul_nonneg (cw_nonneg hP a1 x0 j b y) (ZW_nonneg hP _)
      simp only [B]
      by_cases e1 : G.pt b y = G.pt a1 x0
      · by_cases e2 : b ≠ a1
        · rw [if_pos e1, if_pos e2, if_pos ⟨e1, e2⟩, one_mul, ZW_eq]; rw [← ZW_eq]; linarith
        · rw [if_pos e1, if_neg e2, if_neg (fun h => e2 h.2), sum_empty]; linarith
      · rw [if_neg e1, if_neg (fun h => e1 h.1)]; linarith [ih b y e1]
    refine h1.trans ((sum_le_sum h2).trans ?_)
    refine (sum_le_sum fun b _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h3 b y) (hP.omn b x y)).trans
      (le_of_eq ?_)
    rw [sum_range_succ']
    simp only [cw, mul_add, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [add_comm]
    congr 1
    rw [sum_comm (s := range n)]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
    rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega]

end MoulinTracked.Proof.Signs35.Names
