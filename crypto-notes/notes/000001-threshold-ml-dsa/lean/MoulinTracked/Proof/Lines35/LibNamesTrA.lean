import MoulinTracked.Proof.Lines35.LibNamesDefs

open Finset
open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

def dg (G : PLines ι Pt XS) (S : Sub ι XS) (p : Pt) : ℕ := ((inc S).filter fun e => G.pt e.1 e.2 = p).card

def rm (S : Sub ι XS) (b : ι) (x y : Fin XS) : Sub ι XS := Function.update S b (((S b).erase x).erase y)

lemma mem_inc {S : Sub ι XS} {a : ι} {x : Fin XS} : (a, x) ∈ inc S ↔ x ∈ S a := by simp [inc]

lemma inc_rm (S : Sub ι XS) (b : ι) (x y : Fin XS) : inc (rm S b x y) = ((inc S).erase (b, x)).erase (b, y) := by
  ext ⟨a, z⟩
  simp only [mem_inc, mem_erase, rm, ne_eq, Prod.mk.injEq]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

lemma card_rm {S : Sub ι XS} {b : ι} {x y : Fin XS} (hx : x ∈ S b) (hy : y ∈ (S b).erase x) :
    (inc (rm S b x y)).card + 2 = (inc S).card := by
  have h1 : (b, x) ∈ inc S := mem_inc.2 hx
  have h2 : (b, y) ∈ (inc S).erase (b, x) :=
    mem_erase.2 ⟨fun h => (mem_erase.1 hy).1 (Prod.mk.inj h).2, mem_inc.2 (mem_erase.1 hy).2⟩
  rw [inc_rm, card_erase_of_mem h2, card_erase_of_mem h1]
  have := card_pos.2 ⟨_, h2⟩
  rw [card_erase_of_mem h1] at this
  omega

lemma dg_erase (G : PLines ι Pt XS) (E : Finset (ι × Fin XS)) {e : ι × Fin XS} (he : e ∈ E) (p : Pt) :
    ((E.erase e).filter fun e' => G.pt e'.1 e'.2 = p).card + (if G.pt e.1 e.2 = p then 1 else 0) =
      (E.filter fun e' => G.pt e'.1 e'.2 = p).card := by
  rw [filter_erase]
  split_ifs with h
  · have : e ∈ E.filter fun e' => G.pt e'.1 e'.2 = p := mem_filter.2 ⟨he, h⟩
    rw [card_erase_of_mem this]; have := card_pos.2 ⟨_, this⟩; omega
  · have : e ∉ E.filter fun e' => G.pt e'.1 e'.2 = p := fun h' => h (mem_filter.1 h').2
    rw [erase_eq_of_notMem this]; simp

lemma dg_rm (G : PLines ι Pt XS) {S : Sub ι XS} {b : ι} {x y : Fin XS} (hx : x ∈ S b) (hy : y ∈ (S b).erase x)
    (p : Pt) : dg G (rm S b x y) p + (if G.pt b x = p then 1 else 0) + (if G.pt b y = p then 1 else 0) =
      dg G S p := by
  have h1 : (b, x) ∈ inc S := mem_inc.2 hx
  have h2 : (b, y) ∈ (inc S).erase (b, x) :=
    mem_erase.2 ⟨fun h => (mem_erase.1 hy).1 (Prod.mk.inj h).2, mem_inc.2 (mem_erase.1 hy).2⟩
  have e1 := dg_erase G (inc S) h1 p
  have e2 := dg_erase G _ h2 p
  unfold dg; rw [inc_rm]
  simp only at e1 e2
  omega

lemma rm_inj {S S' : Sub ι XS} {b : ι} {x y : Fin XS} (hx : x ∈ S b) (hy : y ∈ (S b).erase x)
    (hx' : x ∈ S' b) (hy' : y ∈ (S' b).erase x) (h : rm S b x y = rm S' b x y) : S = S' := by
  funext a
  by_cases ha : a = b
  · subst ha
    have e : ((S a).erase x).erase y = ((S' a).erase x).erase y := by
      have := congrFun h a; simpa [rm] using this
    rw [← insert_erase hx, ← insert_erase hy, e, insert_erase hy', insert_erase hx']
  · have := congrFun h a; simpa [rm, Function.update_of_ne ha] using this

noncomputable def pw (W : ι → Finset (Fin XS) → ℝ) (S : Sub ι XS) : ℝ := ∏ a, W a (S a)

variable {W : ι → Finset (Fin XS) → ℝ} {om : ι → Fin XS → Fin XS → ℝ} {M cl : Fin XS → Fin XS → ℝ}

lemma pw_nonneg (hP : Peel W om M cl) (S : Sub ι XS) : 0 ≤ pw W S := prod_nonneg fun a _ => hP.Wn a _

lemma pw_peel (hP : Peel W om M cl) {S : Sub ι XS} {b : ι} {x : Fin XS} (hx : x ∈ S b) :
    pw W S ≤ ∑ y ∈ (S b).erase x, om b x y * pw W (rm S b x y) := by
  have e : ∀ y, pw W (rm S b x y) = W b (((S b).erase x).erase y) * ∏ a ∈ univ.erase b, W a (S a) := by
    intro y
    unfold pw
    rw [← mul_prod_erase univ _ (mem_univ b)]
    congr 1
    · simp [rm]
    · exact prod_congr rfl fun a ha => by simp [rm, Function.update_of_ne (ne_of_mem_erase ha)]
  unfold pw
  rw [← mul_prod_erase univ _ (mem_univ b)]
  simp only [show ∀ y, ∏ a, W a (rm S b x y a) = _ from e, ← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hP.peel b _ x hx) (prod_nonneg fun a _ => hP.Wn a _)

lemma fam_peel (hP : Peel W om M cl) (F : Finset (Sub ι XS)) (b : ι) (x : Fin XS) (B : Fin XS → Finset (Sub ι XS))
    (hx : ∀ S ∈ F, x ∈ S b) (hB : ∀ S ∈ F, ∀ y ∈ (S b).erase x, rm S b x y ∈ B y) :
    ∑ S ∈ F, pw W S ≤ ∑ y ∈ univ.erase x, om b x y * ∑ S' ∈ B y, pw W S' := by
  calc ∑ S ∈ F, pw W S ≤ ∑ S ∈ F, ∑ y ∈ (S b).erase x, om b x y * pw W (rm S b x y) :=
        sum_le_sum fun S hS => pw_peel hP (hx S hS)
    _ = ∑ S ∈ F, ∑ y ∈ univ.erase x, if y ∈ (S b).erase x then om b x y * pw W (rm S b x y) else 0 := by
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_filter]; congr 1; ext y; simp only [mem_filter, mem_erase, mem_univ]; tauto
    _ = ∑ y ∈ univ.erase x, ∑ S ∈ F.filter (fun S => y ∈ (S b).erase x), om b x y * pw W (rm S b x y) := by
        rw [sum_comm]; exact sum_congr rfl fun y _ => (sum_filter _ _).symm
    _ ≤ _ := by
        refine sum_le_sum fun y _ => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hP.omn b x y)
        rw [← sum_image (s := F.filter fun S => y ∈ (S b).erase x) (g := fun S => rm S b x y) (f := pw W)
          (fun S hS S' hS' h => rm_inj (hx S (mem_filter.1 hS).1) (mem_filter.1 hS).2
            (hx S' (mem_filter.1 hS').1) (mem_filter.1 hS').2 h)]
        refine sum_le_sum_of_subset_of_nonneg (fun S' hS' => ?_) fun S' _ _ => pw_nonneg hP S'
        obtain ⟨S, hS, rfl⟩ := mem_image.1 hS'
        exact hB S (mem_filter.1 hS).1 y (mem_filter.1 hS).2

end MoulinTracked.Proof.Signs35.Names
