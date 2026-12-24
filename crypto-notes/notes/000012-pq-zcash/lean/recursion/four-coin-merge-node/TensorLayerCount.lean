import Mathlib
import CountConstants
open Polynomial Finset
namespace ShortnessTest

/-- One tensor layer: n indices, coin degree < D, fixed signs eps (per index), sg (per index and power). -/
structure Layer where
  n : ℕ
  D : ℕ
  eps : Fin n → ℤˣ
  sg : Fin n → Fin D → ℤˣ

/-- eps * sum_t sg_t d_t T^t -/
noncomputable def Layer.poly (l : Layer) (j : Fin l.n) (d : Fin l.D → ℤ) : ℤ[X] :=
  C (l.eps j : ℤ) * ∑ t, C ((l.sg j t : ℤ) * d t) * X ^ (t : ℕ)

def bit (b : Bool) : ℤ := if b then 1 else 0

/-- the coin polynomial a_(l,j) from its bits -/
noncomputable def Layer.a (l : Layer) (j : Fin l.n) (b : Fin l.D → Bool) : ℤ[X] :=
  l.poly j (fun t => bit (b t))

/-- Layers are listed outermost first: head = layer mu, last = layer 1. -/
def Idx : List Layer → Type
  | [] => Unit
  | l :: L => Fin l.n × Idx L

def Coin : List Layer → Type
  | [] => Unit
  | l :: L => (Fin l.n → Fin l.D → Bool) × Coin L

instance idxF : ∀ L, Fintype (Idx L)
  | [] => inferInstanceAs (Fintype Unit)
  | l :: L => haveI := idxF L; inferInstanceAs (Fintype (Fin l.n × Idx L))

instance coinF : ∀ L, Fintype (Coin L)
  | [] => inferInstanceAs (Fintype Unit)
  | l :: L => haveI := coinF L; inferInstanceAs (Fintype ((Fin l.n → Fin l.D → Bool) × Coin L))

/-- a_(mu,i_mu) ... a_(1,i_1) -/
noncomputable def wt : ∀ L, Coin L → Idx L → ℤ[X]
  | [], _, _ => 1
  | l :: L, c, i => l.a i.1 (c.1 i.1) * wt L c.2 i.2

/-- p_0 = 0, p_l = 2^-D_l + (1/2)(3/2)^D_l p_(l-1) -/
noncomputable def pr : List Layer → ℝ
  | [] => 0
  | l :: L => 1 / 2 ^ l.D + (1 / 2) * (3 / 2) ^ l.D * pr L

section
variable {M : Type*} [AddCommGroup M] [Module ℤ[X] M]

/-- y = sum_i a_(1,i_1)..a_(mu,i_mu) s_i, unreduced -/
noncomputable def yv (L : List Layer) (c : Coin L) (s : Idx L → M) : M := ∑ i, wt L c i • s i

lemma yv_cons (l : Layer) (L : List Layer) (b : Fin l.n → Fin l.D → Bool) (c : Coin L)
    (s : Idx (l :: L) → M) :
    yv (l :: L) (b, c) s = ∑ j, l.a j (b j) • yv L c (fun i => s (j, i)) := by
  unfold yv
  have := Fintype.sum_prod_type (fun i : Fin l.n × Idx L => wt (l :: L) (b, c) i • s i)
  refine this.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wt, mul_smul]

lemma yv_smul (L : List Layer) (c : Coin L) (s : Idx L → M) (d : ℤ[X]) :
    yv L c (fun i => d • s i) = d • yv L c s := by
  unfold yv
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
end

lemma poly_sub (l : Layer) (j) (d e : Fin l.D → ℤ) :
    l.poly j (d - e) = l.poly j d - l.poly j e := by
  unfold Layer.poly
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.sub_apply, mul_sub, C_sub, sub_mul]

lemma poly_coeff (l : Layer) (j) (d : Fin l.D → ℤ) (k : ℕ) :
    (l.poly j d).coeff k =
      if h : k < l.D then (l.eps j : ℤ) * ((l.sg j ⟨k, h⟩ : ℤ) * d ⟨k, h⟩) else 0 := by
  unfold Layer.poly
  rw [coeff_C_mul, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · congr 1
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro t _ ht
      rw [if_neg]
      intro e; exact ht (Fin.ext e.symm)
    · simp
  · rw [Finset.sum_eq_zero, mul_zero]
    intro t _
    rw [if_neg]
    intro e; exact h (e ▸ t.2)

/-- nonzero ternary vectors -/
def TV (D : ℕ) : Finset (Fin D → ℤ) := (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).erase 0

lemma TV_card (D : ℕ) : ((TV D).card : ℝ) ≤ 3 ^ D := by
  have : (TV D).card ≤ 3 ^ D := by
    refine card_erase_le.trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]
    simp
  exact_mod_cast this

lemma poly_tern (l : Layer) (j) (d : Fin l.D → ℤ) (hd : d ∈ TV l.D) : Tern (l.poly j d) := by
  simp only [TV, mem_erase, Fintype.mem_piFinset, mem_insert, mem_singleton] at hd
  obtain ⟨h0, h1⟩ := hd
  constructor
  · intro h
    apply h0
    funext t
    have := poly_coeff l j d t
    rw [h, dif_pos t.2] at this
    simpa using this
  · intro k
    rw [poly_coeff]
    split_ifs with h
    · rcases Int.units_eq_one_or (l.eps j) with e | e <;>
      rcases Int.units_eq_one_or (l.sg j ⟨k, h⟩) with f | f <;>
      rcases h1 ⟨k, h⟩ with g | g | g <;> simp [e, f, g]
    · simp

def dif {D : ℕ} (b b' : Fin D → Bool) : Fin D → ℤ := (fun t => bit (b t)) - (fun t => bit (b' t))

lemma dif_mem {D : ℕ} (b b' : Fin D → Bool) (h : b ≠ b') : dif b b' ∈ TV D := by
  simp only [TV, mem_erase, Fintype.mem_piFinset, mem_insert, mem_singleton]
  constructor
  · intro e; apply h; funext t
    have := congrFun e t
    revert this
    simp only [dif, Pi.sub_apply, Pi.zero_apply]
    cases b t <;> cases b' t <;> simp [bit]
  · intro t
    simp only [dif, Pi.sub_apply]
    cases b t <;> cases b' t <;> simp [bit]

section
variable {M : Type*} [AddCommGroup M] [Module ℤ[X] M] (Le : M → ℝ → Prop)

open Classical in
/-- N <= 1 + (1/2) #(passing differences) -/
lemma step_core (hsub : ∀ x y a b, Le x a → Le y b → Le (x - y) (a + b))
    (l : Layer) (j) (w r : M) (E : ℝ) :
    (((univ.filter fun b => Le (l.a j b • w + r) E).card : ℝ)) ≤
      1 + (1 / 2) * ((TV l.D).filter fun d => Le (l.poly j d • w) (2 * E)).card := by
  set P := univ.filter fun b => Le (l.a j b • w + r) E
  set G := (TV l.D).filter fun d => Le (l.poly j d • w) (2 * E)
  rcases P.eq_empty_or_nonempty with h | ⟨b0, hb0⟩
  · rw [h]; simp; positivity
  have key : ∀ b b', b ∈ P → b' ∈ P → b ≠ b' → dif b b' ∈ G := by
    intro b b' hb hb' hne
    refine mem_filter.2 ⟨dif_mem _ _ hne, ?_⟩
    have := hsub _ _ _ _ (mem_filter.1 hb).2 (mem_filter.1 hb').2
    rw [dif, poly_sub, sub_smul, two_mul]
    convert this using 1
    simp [Layer.a]
  have hc : ((P.erase b0) ×ˢ (univ : Finset Bool)).card ≤ G.card := by
    refine card_le_card_of_injOn (fun x => if x.2 then dif x.1 b0 else dif b0 x.1) ?_ ?_
    · rintro ⟨b, e⟩ hx
      have hb : b ∈ P.erase b0 := (mem_product.1 (mem_coe.1 hx)).1
      obtain ⟨h1, h2⟩ := mem_erase.1 hb
      cases e
      · exact mem_coe.2 (key _ _ hb0 h2 h1.symm)
      · exact mem_coe.2 (key _ _ h2 hb0 h1)
    · rintro ⟨b, e⟩ hx ⟨b', e'⟩ hx' h
      have h1 := (mem_erase.1 (mem_product.1 (mem_coe.1 hx)).1).1
      simp only at h1
      have ht : ∀ t, (if e then bit (b t) - bit (b0 t) else bit (b0 t) - bit (b t)) =
          (if e' then bit (b' t) - bit (b0 t) else bit (b0 t) - bit (b' t)) := by
        intro t
        have := congrFun h t
        cases e <;> cases e' <;> simpa [dif] using this
      have hee : e = e' := by
        by_contra hne
        apply h1; funext t
        have := ht t
        revert this hne
        cases e <;> cases e' <;> cases b t <;> cases b' t <;> cases b0 t <;> simp [bit]
      subst hee
      congr 1
      funext t
      have := ht t
      revert this
      cases e <;> cases b t <;> cases b' t <;> cases b0 t <;> simp [bit]
  rw [card_product, card_erase_of_mem hb0] at hc
  have hp : 1 ≤ P.card := card_pos.2 ⟨b0, hb0⟩
  simp only [card_univ, Fintype.card_bool] at hc
  have : ((P.card - 1 : ℕ) : ℝ) * 2 ≤ G.card := by exact_mod_cast hc
  rw [Nat.cast_sub hp] at this
  push_cast at this
  linarith
end

lemma sum_update {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (j : α) (f : (α → β) → ℝ) :
    (Fintype.card β : ℝ) * ∑ b, f b = ∑ b, ∑ x, f (Function.update b j x) := by
  have inv : Function.Involutive (fun p : (α → β) × β => (Function.update p.1 j p.2, p.1 j)) := by
    rintro ⟨b, x⟩; simp
  have := Equiv.sum_comp inv.toPerm (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
  simp only [Function.Involutive.coe_toPerm] at this
  rw [this, Finset.mul_sum]
  simp

lemma pr_nonneg : ∀ L, 0 ≤ pr L
  | [] => le_rfl
  | l :: L => by have := pr_nonneg L; unfold pr; positivity

open Classical in
/-- Induction, counting form, with any fixed offset g (a mask fixed before the coins). -/
theorem test_pass_count_off {M : Type*} [AddCommGroup M] [Module ℤ[X] M] (Le : M → ℝ → Prop)
    (hsub : ∀ x y a b, Le x a → Le y b → Le (x - y) (a + b)) :
    ∀ (L : List Layer) (s : Idx L → M) (i : Idx L) (η : ℝ) (g : M), (L = [] → g = 0) →
      (∀ Δ : List ℤ[X], Δ.length = L.length → (∀ p ∈ Δ, Tern p) →
        ¬ Le (Δ.prod • s i) (2 ^ L.length * η)) →
      ((univ.filter fun c : Coin L => Le (yv L c s + g) η).card : ℝ) ≤ pr L * Fintype.card (Coin L)
  | [], s, i, η, g, hg, h => by
    rw [hg rfl]; simp only [add_zero]
    have h0 := h [] rfl (by simp)
    have : (univ.filter fun c : Coin [] => Le (yv [] c s) η) = ∅ := by
      refine filter_eq_empty_iff.2 fun c _ => ?_
      have : yv [] c s = s i := by
        unfold yv
        rw [Finset.sum_eq_single i]
        · simp [wt]
        · intro b _ hb; exact absurd rfl hb
        · simp
      rw [this]; simpa using h0
    rw [this]; simp [pr]
  | l :: L, s, (j, i), η, g, _, h => by
    set B := Fin l.D → Bool
    have hB : (Fintype.card B : ℝ) = 2 ^ l.D := by simp [B]
    set K : ℝ := (Fintype.card (Fin l.n → B) : ℝ)
    set CL : ℝ := (Fintype.card (Coin L) : ℝ)
    have hK : 0 ≤ K := Nat.cast_nonneg _
    have hCL : 0 ≤ CL := Nat.cast_nonneg _
    have hcard : (Fintype.card (Coin (l :: L)) : ℝ) = K * CL := by
      have := Fintype.card_prod (Fin l.n → B) (Coin L)
      rw [← Nat.cast_mul, ← this]; rfl
    let w : Coin L → M := fun c => yv L c (fun i => s (j, i))
    have ih : ∀ d ∈ TV l.D,
        (∑ c : Coin L, if Le (l.poly j d • w c) (2 * η) then (1 : ℝ) else 0) ≤ pr L * CL := by
      intro d hd
      have := test_pass_count_off Le hsub L (fun i => l.poly j d • s (j, i)) i (2 * η) 0 (fun _ => rfl) (by
        intro Δ h1 h2
        have := h (l.poly j d :: Δ) (by simp [h1]) (by
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact poly_tern l j d hd
          · exact h2 p hp)
        rw [List.prod_cons, mul_comm, mul_smul, List.length_cons, pow_succ, mul_assoc] at this
        exact this)
      simp only [yv_smul, add_zero] at this
      rw [Finset.sum_boole]
      exact this
    have hc : ∀ c : Coin L, (2 : ℝ) ^ l.D *
        (∑ b : Fin l.n → B, if Le (yv (l :: L) (b, c) s + g) η then (1 : ℝ) else 0) ≤
        K * (1 + (1 / 2) * ∑ d ∈ TV l.D, if Le (l.poly j d • w c) (2 * η) then (1 : ℝ) else 0) := by
      intro c
      rw [← hB, sum_update j]
      refine (Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (by rw [nsmul_eq_mul]; rfl))
      intro b _
      have := step_core Le hsub l j (w c)
        (∑ k ∈ univ.erase j, l.a k (b k) • yv L c (fun i => s (k, i)) + g) η
      rw [Finset.sum_boole, Finset.sum_boole]
      refine le_trans (le_of_eq ?_) this
      congr 2
      refine filter_congr fun x _ => ?_
      rw [yv_cons, ← Finset.add_sum_erase _ _ (mem_univ j), Function.update_self, add_assoc]
      rw [Finset.sum_congr rfl (fun k hk => by
        rw [Function.update_of_ne (mem_erase.1 hk).1])]
    have hsum : ((univ.filter fun c : Coin (l :: L) => Le (yv (l :: L) c s + g) η).card : ℝ) =
        ∑ c : Coin L, ∑ b : Fin l.n → B, if Le (yv (l :: L) (b, c) s + g) η then (1 : ℝ) else 0 := by
      rw [← Finset.sum_boole]
      exact Fintype.sum_prod_type_right
        (fun c : (Fin l.n → B) × Coin L => if Le (yv (l :: L) c s + g) η then (1 : ℝ) else 0)
    have h2 : (0 : ℝ) < 2 ^ l.D := by positivity
    have htot := Finset.sum_le_sum (s := univ) fun c _ => hc c
    rw [← Finset.mul_sum, ← hsum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_comm] at htot
    have h3 := Finset.sum_le_card_nsmul _ _ _ ih
    rw [nsmul_eq_mul] at h3
    have h4 : ((TV l.D).card : ℝ) * (pr L * CL) ≤ 3 ^ l.D * (pr L * CL) :=
      mul_le_mul_of_nonneg_right (TV_card _) (mul_nonneg (pr_nonneg L) hCL)
    have h5 : ∑ _c : Coin L, (1 : ℝ) = CL := by simp [CL]
    rw [h5] at htot
    rw [hcard]
    refine le_of_mul_le_mul_left (htot.trans ?_) h2
    have h6 : (2 : ℝ) ^ l.D * (pr (l :: L) * (K * CL)) =
        K * (CL + 1 / 2 * (3 ^ l.D * (pr L * CL))) := by
      simp only [pr, div_pow]; field_simp
    rw [h6]
    gcongr
    exact h3.trans h4

open Classical in
/-- Counting form (no offset). -/
theorem test_pass_count {M : Type*} [AddCommGroup M] [Module ℤ[X] M] (Le : M → ℝ → Prop)
    (hsub : ∀ x y a b, Le x a → Le y b → Le (x - y) (a + b))
    (L : List Layer) (s : Idx L → M) (i : Idx L) (η : ℝ)
    (h : ∀ Δ : List ℤ[X], Δ.length = L.length → (∀ p ∈ Δ, Tern p) →
        ¬ Le (Δ.prod • s i) (2 ^ L.length * η)) :
    ((univ.filter fun c : Coin L => Le (yv L c s) η).card : ℝ) ≤ pr L * Fintype.card (Coin L) := by
  simpa using test_pass_count_off Le hsub L s i η 0 (fun _ => rfl) h

instance coinN : ∀ L, Nonempty (Coin L)
  | [] => ⟨()⟩
  | _ :: L => (coinN L).elim fun c => ⟨(fun _ _ => false, c)⟩

open Classical in
/-- The bound given the conclusion of fact_all: Pr over uniform independent bits. -/
theorem test_pass_bound {M : Type*} [AddCommGroup M] [Module ℤ[X] M] (Le : M → ℝ → Prop)
    (hsub : ∀ x y a b, Le x a → Le y b → Le (x - y) (a + b))
    (L : List Layer) (s : Idx L → M) (i : Idx L) (η : ℝ)
    (hFact : ∀ Δ : List ℤ[X], Δ.length = L.length → (∀ p ∈ Δ, Tern p) →
        ¬ Le (Δ.prod • s i) (2 ^ L.length * η)) :
    ((univ.filter fun c : Coin L => Le (yv L c s) η).card : ℝ) / Fintype.card (Coin L) ≤ pr L := by
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact test_pass_count Le hsub L s i η hFact

open Classical in
lemma wt_zero : ∀ (L : List Layer) (i : Idx L) (l : Layer), l ∈ L →
    Fintype.card (Coin L) ≤ 2 ^ l.D * (univ.filter fun c : Coin L => wt L c i = 0).card
  | [], _, _, h => by simp at h
  | l' :: L, (j, i), l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · have : (univ : Finset (Coin (l :: L))).card ≤
          ((univ : Finset (Fin l.D → Bool)) ×ˢ
            (univ.filter fun c : Coin (l :: L) => wt (l :: L) c (j, i) = 0)).card := by
        refine card_le_card_of_injOn
          (fun c => (c.1 j, (Function.update c.1 j (fun _ => false), c.2))) ?_ ?_
        · intro c _
          refine mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
          simp [wt, Layer.a, Layer.poly, bit]
        · rintro ⟨b, c⟩ _ ⟨b', c'⟩ _ e
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          obtain ⟨e2, e3⟩ := Prod.mk.inj e2
          simp only at e1 e2 e3
          refine Prod.ext (funext fun k => ?_) e3
          by_cases hk : k = j
          · rw [hk]; exact e1
          · simpa [Function.update_of_ne hk] using congrFun e2 k
      simpa using this
    · have ih := wt_zero L i l h
      have h1 : Fintype.card (Coin (l' :: L)) =
          Fintype.card (Fin l'.n → Fin l'.D → Bool) * Fintype.card (Coin L) :=
        Fintype.card_prod (Fin l'.n → Fin l'.D → Bool) (Coin L)
      have h2 : ((univ : Finset (Fin l'.n → Fin l'.D → Bool)) ×ˢ
          (univ.filter fun c : Coin L => wt L c i = 0)).card ≤
          (univ.filter fun c : Coin (l' :: L) => wt (l' :: L) c (j, i) = 0).card := by
        refine card_le_card fun c hc => mem_filter.2 ⟨mem_univ (α := Coin (l' :: L)) c, ?_⟩
        have := (mem_filter.1 (mem_product.1 hc).2).2
        simp [wt, this]
      rw [card_product, card_univ] at h2
      rw [h1]
      refine (Nat.mul_le_mul_left _ ih).trans ?_
      rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h2

open Classical in
/-- A single entry v of any size passes any test that accepts 0 with probability at least 2^-D_l, for every layer l. -/
theorem coin_pass_single {M : Type*} [AddCommGroup M] [Module ℤ[X] M] (Acc : M → Prop) (h0 : Acc 0)
    (L : List Layer) (i : Idx L) (v : M) (l : Layer) (hl : l ∈ L) :
    Fintype.card (Coin L) ≤
      2 ^ l.D * (univ.filter fun c : Coin L => Acc (yv L c (Pi.single i v))).card := by
  refine (wt_zero L i l hl).trans (Nat.mul_le_mul_left _ (card_le_card fun c hc => ?_))
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have : yv L c (Pi.single i v) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · rw [hk, (mem_filter.1 hc).2, zero_smul]
    · rw [Pi.single_eq_of_ne hk, smul_zero]
  rwa [this]

/-- numbers: mu=2, D=(213,134): p <= 1.327 * 2^-134 < 2^-133.59 -/
theorem num2 (l1 l2 : Layer) (h1 : l1.D = 213) (h2 : l2.D = 134) :
    pr [l2, l1] ≤ 1327 / 1000 / 2 ^ 134 := by
  simp only [pr, h1, h2]; norm_num

set_option exponentiation.threshold 500 in
/-- mu=2, D=(415,262): p <= 1.6 * 2^-262 < 2^-261.3 -/
theorem num2' (l1 l2 : Layer) (h1 : l1.D = 415) (h2 : l2.D = 262) :
    pr [l2, l1] ≤ 16 / 10 / 2 ^ 262 := by
  simp only [pr, h1, h2]; norm_num

set_option exponentiation.threshold 400 in
/-- mu=3, D=(337,213,134): p <= 1.58 * 2^-134 = 2^-133.34 -/
theorem num3 (l1 l2 l3 : Layer) (h1 : l1.D = 337) (h2 : l2.D = 213) (h3 : l3.D = 134) :
    pr [l3, l2, l1] ≤ 158 / 100 / 2 ^ 134 := by
  simp only [pr, h1, h2, h3]; norm_num

end ShortnessTest
#print axioms ShortnessTest.test_pass_bound
#print axioms ShortnessTest.test_pass_count_off
#print axioms ShortnessTest.num2
#print axioms ShortnessTest.num2'
#print axioms ShortnessTest.num3
#print axioms ShortnessTest.coin_pass_single
