import MoulinTracked.Proof.Lines35.LibNamesL2A
import MoulinTracked.Proof.Lines35.LibNamesTrC

open Finset
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma other_line {G : PLines ι Pt XS} {D : ℕ} (hG : Geo8 G D) {S : Sub ι XS} (hS : EvenS G S) {a : ι} {x : Fin XS}
    (hx : x ∈ S a) : ∃ b, b ≠ a ∧ x ∈ S b ∧ G.pt b x = G.pt a x := by
  have he := hS (G.pt a x)
  have hin : (a, x) ∈ (inc S).filter fun e => G.pt e.1 e.2 = G.pt a x := mem_filter.2 ⟨mem_inc.2 hx, rfl⟩
  have h2 : 1 < ((inc S).filter fun e => G.pt e.1 e.2 = G.pt a x).card := by
    have := card_pos.2 ⟨_, hin⟩; obtain ⟨j, hj⟩ := he; omega
  obtain ⟨⟨b, y⟩, hb, hne⟩ := exists_mem_ne h2 (a, x)
  obtain ⟨b1, b2⟩ := mem_filter.1 hb
  obtain rfl : y = x := hG.pos _ _ _ _ b2
  exact ⟨b, fun h => hne (by rw [h]), mem_inc.1 b1, b2⟩

lemma lines_ge {G : PLines ι Pt XS} {D : ℕ} (hG : Geo8 G D) {S : Sub ι XS} (hS : EvenS G S)
    (h2 : ∀ a ∈ lns S, Even (S a).card) {a : ι} (ha : a ∈ lns S) : (S a).card + 1 ≤ ((lns S).erase a).card := by
  have : Nonempty ι := ⟨a⟩
  have ml : ∀ {b x}, x ∈ S b → b ∈ lns S := fun {b x} h => mem_filter.2 ⟨mem_univ _, x, h⟩
  choose! g g1 g2 g3 using fun x (hx : x ∈ S a) => other_line hG hS hx
  obtain ⟨x, hx⟩ := (mem_filter.1 ha).2
  have h1 : 1 < (S (g x)).card := by
    have := card_pos.2 ⟨_, g2 x hx⟩; obtain ⟨j, hj⟩ := h2 _ (ml (g2 x hx)); omega
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne h1 x
  obtain ⟨c, c1, c2, c3⟩ := other_line hG hS hy
  have hca : c ≠ a := fun h => g1 x hx (hG.once _ _ x y hyx.symm (g3 x hx) (h ▸ c3.symm))
  have hcg : c ∉ (S a).image g := fun h => by
    obtain ⟨x', hx', e⟩ := mem_image.1 h
    exact hyx (hG.tri a (g x) c x y x' (g1 x hx).symm c1.symm hca.symm (g3 x hx).symm c3.symm (e ▸ g3 x' hx')).symm
  have hinj : Set.InjOn g (S a) := fun x hx x' hx' h => by
    by_contra hne
    exact g1 x hx (hG.once _ _ x x' hne (g3 x hx) (h ▸ g3 x' hx'))
  rw [← card_image_of_injOn hinj, ← card_insert_of_notMem hcg]
  refine card_le_card fun b hb => ?_
  rcases mem_insert.1 hb with rfl | hb
  · exact mem_erase.2 ⟨hca, ml c2⟩
  · obtain ⟨x', hx', rfl⟩ := mem_image.1 hb
    exact mem_erase.2 ⟨g1 x' hx', ml (g2 x' hx')⟩

theorem zd_le {G : PLines ι Pt XS} {D : ℕ} (hG : Geo8 G D) (ρ : ℝ) {z : ℝ} (hz : 0 ≤ z) (K : ℕ)
    {W : ι → Finset (Fin XS) → ℝ} (hW0 : ∀ a, W a ∅ = 1)
    (hW : ∀ a T, T.Nonempty → ∑ k ∈ range (K - T.card), lc G ρ a T k ^ 2 * z ^ k ≤ W a T) (L : ℕ) :
    Zd G ρ (2 * L) K * z ^ K ≤ ZW G W L := by
  rw [Zd, ZW, sum_mul]
  refine sum_le_sum fun S hS => ?_
  have hE := (mem_filter.1 hS).2.1
  let f : ι → ℕ → ℝ := fun a k => lc G ρ a (S a) k ^ 2 * z ^ k
  have f0 : ∀ a k, 0 ≤ f a k := fun a k => mul_nonneg (sq_nonneg _) (pow_nonneg hz _)
  have h1 : wS G ρ S K * z ^ K ≤ ∑ m ∈ Fintype.piFinset (fun a => if a ∈ lns S then range (K - (S a).card) else {0}),
      ∏ a ∈ lns S, f a (m a) := by
    have e : wS G ρ S K * z ^ K = ∑ m ∈ piAntidiag (lns S) K, ∏ a ∈ lns S, f a (m a) := by
      rw [wS, sum_mul]
      refine sum_congr rfl fun m hm => ?_
      simp only [f]
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, show ∑ b ∈ lns S, m b = K from (mem_piAntidiag.1 hm).1]
    rw [e, ← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => prod_nonneg fun a _ => f0 a _
    obtain ⟨hm, h0⟩ := mem_filter.1 hm
    have hn : ∀ a ∈ lns S, lc G ρ a (S a) (m a) ≠ 0 := fun a ha h => h0 (prod_eq_zero ha (by simp only [f]; rw [h]; simp))
    have h2 : ∀ a ∈ lns S, m a ≠ 0 := fun a ha h => hn a ha (by rw [h, lc_zero, if_neg (mem_filter.1 ha).2.ne_empty])
    have h3 : ∀ a ∈ lns S, Even (S a).card := fun a ha => Nat.not_odd_iff_even.1 fun ho => hn a ha (lc_odd G ρ a ho _)
    refine Fintype.mem_piFinset.2 fun a => ?_
    split_ifs with ha
    · have hc := lines_ge hG hE h3 ha
      have hs : ((lns S).erase a).card ≤ ∑ b ∈ (lns S).erase a, m b := by
        rw [card_eq_sum_ones]; exact sum_le_sum fun b hb => Nat.one_le_iff_ne_zero.2 (h2 b (mem_erase.1 hb).2)
      have := add_sum_erase _ m ha
      have hK : ∑ b ∈ lns S, m b = K := (mem_piAntidiag.1 hm).1
      exact mem_range.2 (by omega)
    · exact mem_singleton.2 (by_contra fun h => ha ((mem_piAntidiag.1 hm).2 a h))
  refine h1.trans ?_
  have e2 : ∀ m : ι → ℕ, ∏ a ∈ lns S, f a (m a) = ∏ a, (fun a k => if a ∈ lns S then f a k else 1) a (m a) := fun m => by
    rw [← prod_filter]; congr 1; ext a; simp
  rw [sum_congr rfl fun m _ => e2 m, ← prod_univ_sum _ (fun a k => if a ∈ lns S then f a k else 1)]
  refine prod_le_prod₀ (fun a _ => sum_nonneg fun k _ => by split_ifs; exacts [f0 a k, zero_le_one]) fun a _ => ?_
  by_cases ha : a ∈ lns S
  · simp only [if_pos ha]; exact hW a _ (mem_filter.1 ha).2
  · simp only [if_neg ha]; rw [S_empty ha, hW0]; simp

lemma ZW_le {G : PLines ι Pt XS} {D : ℕ} {W : ι → Finset (Fin XS) → ℝ} {om : ι → Fin XS → Fin XS → ℝ}
    {M cl : Fin XS → Fin XS → ℝ} (hD : 1 ≤ D) (hG : Geo8 G D) (hP : Peel W om M cl) {R Z : ℕ → ℝ} {N : ℕ}
    (hR : ∀ l, 4 ≤ l → l ≤ N → Rl (Fintype.card ι) D M cl l ≤ R l) (hR0 : ∀ l, 0 ≤ R l) (h0 : 1 ≤ Z 0)
    (hZ : ∀ L, 1 ≤ L → L ≤ N → ∑ l ∈ Icc 4 L, R l * Z (L - l) ≤ 2 * L * Z L) : ∀ L, L ≤ N → ZW G W L ≤ Z L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro hL
    rcases Nat.eq_zero_or_pos L with rfl | hp
    · refine le_trans (le_of_eq ?_) h0
      rw [ZW, sum_eq_single_of_mem (fun _ => ∅ : Sub ι XS) (mem_filter.2 ⟨mem_univ _, fun p => by simp [inc], by simp [inc]⟩)]
      · exact prod_eq_one fun a _ => hP.W0 a
      · intro S hS hne
        exact absurd (funext fun a => eq_empty_of_forall_notMem fun x hx => by
          have := card_pos.2 ⟨_, (mem_inc (S := S)).2 hx⟩
          have := (mem_filter.1 hS).2.2
          omega) hne
    · have h := (trailBound G D W om M cl hD hG hP L).trans ((sum_le_sum fun l hl =>
        mul_le_mul (hR l (mem_Icc.1 hl).1 ((mem_Icc.1 hl).2.trans hL))
          (ih (L - l) (by have := mem_Icc.1 hl; omega) (by omega)) (ZW_nonneg hP _) (hR0 l)).trans (hZ L hp hL))
      exact le_of_mul_le_mul_left h (by positivity)

lemma Rl_le (H D : ℕ) (hD : 1 ≤ D) (cs : Fin XS → Bool) (o : Fin XS → ℝ) (ho : ∀ x, 0 ≤ o x) (π c : Bool → Bool → ℝ)
    (hπ : ∀ s t, 0 ≤ π s t) (hc : ∀ s t, 0 ≤ c s t) (q : Bool → ℝ)
    (hq : ∀ s, ∑ x, (if cs x = s then o x ^ 2 else 0) ≤ q s) (N : ℕ → Bool → Bool → ℝ) (n : ℕ)
    (hN1 : ∀ s t, π s t ≤ N 1 s t) (hN : ∀ j, 1 ≤ j → j < n → ∀ s t, ∑ u, π s u * q u * N j u t ≤ N (j + 1) s t)
    (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ n) :
    Rl H D (fun x y => π (cs x) (cs y) * o x * o y) (fun x y => c (cs x) (cs y) * o x * o y) (j + 2) ≤
      H * ((D : ℝ) - 1) ^ j * ∑ s, ∑ t, N j s t * c s t * q s * q t := by
  have grp : ∀ f : Bool → ℝ, (∀ s, 0 ≤ f s) → ∑ x, f (cs x) * o x ^ 2 ≤ ∑ s, f s * q s := fun f hf => by
    have e : ∑ x, f (cs x) * o x ^ 2 = ∑ s, f s * ∑ x, (if cs x = s then o x ^ 2 else 0) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by simp
    rw [e]; exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hq s) (hf s)
  have q0 : ∀ s, 0 ≤ q s := fun s => (sum_nonneg fun x _ => by split_ifs <;> positivity).trans (hq s)
  set M : Matrix (Fin XS) (Fin XS) ℝ := Matrix.of fun x y => π (cs x) (cs y) * o x * o y with hM
  have key : ∀ j, 1 ≤ j → j ≤ n → (∀ s t, 0 ≤ N j s t) ∧ ∀ x y, (M ^ j) x y ≤ N j (cs x) (cs y) * o x * o y := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base =>
      exact fun _ => ⟨fun s t => (hπ s t).trans (hN1 s t), fun x y => by
        rw [pow_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN1 _ _) (ho x)) (ho y)⟩
    | succ j h1 ih =>
      intro hj
      obtain ⟨i0, i1⟩ := ih (by omega)
      refine ⟨fun s t => (sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hπ s u) (q0 u)) (i0 u t)).trans
        (hN j h1 (by omega) s t), fun x y => ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      calc _ ≤ ∑ z, (π (cs x) (cs z) * N j (cs z) (cs y)) * o z ^ 2 * (o x * o y) := sum_le_sum fun z _ =>
            (mul_le_mul_of_nonneg_left (i1 z y) (mul_nonneg (mul_nonneg (hπ _ _) (ho x)) (ho z))).trans (le_of_eq (by ring))
        _ ≤ (∑ u, π (cs x) u * N j u (cs y) * q u) * (o x * o y) := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (grp (fun u => π (cs x) u * N j u (cs y))
              fun u => mul_nonneg (hπ _ _) (i0 _ _)) (mul_nonneg (ho x) (ho y))
        _ ≤ _ := by
            rw [mul_assoc (N _ _ _)]
            refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (hN j h1 (by omega) _ _)) (mul_nonneg (ho x) (ho y))
            exact sum_congr rfl fun u _ => by ring
  obtain ⟨n0, n1⟩ := key j h1 hj
  rw [Rl, Nat.add_sub_cancel]
  have hD' : (0 : ℝ) ≤ (D : ℝ) - 1 := by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
                                         linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∑ x, (∑ y, (N j (cs x) (cs y) * c (cs x) (cs y)) * o y ^ 2) * o x ^ 2 := sum_le_sum fun x _ => by
        rw [sum_mul]
        exact sum_le_sum fun y _ => (mul_le_mul_of_nonneg_right (n1 x y)
          (mul_nonneg (mul_nonneg (hc _ _) (ho x)) (ho y))).trans (le_of_eq (by ring))
    _ ≤ ∑ x, (∑ t, N j (cs x) t * c (cs x) t * q t) * o x ^ 2 := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (grp (fun t => N j (cs x) t * c (cs x) t) fun t => mul_nonneg (n0 _ _) (hc _ _)) (sq_nonneg _)
    _ ≤ ∑ s, (∑ t, N j s t * c s t * q t) * q s :=
        grp (fun s => ∑ t, N j s t * c s t * q t) fun s => sum_nonneg fun t _ => mul_nonneg (mul_nonneg (n0 _ _) (hc _ _)) (q0 t)
    _ = _ := sum_congr rfl fun s _ => by rw [sum_mul]; exact sum_congr rfl fun t _ => by ring

end MoulinTracked.Proof.Signs35.Names
