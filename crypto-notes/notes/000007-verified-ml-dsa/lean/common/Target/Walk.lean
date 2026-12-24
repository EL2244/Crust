import Target.ShuffleDef
import Target.ThinSym
import Target.WalkA
/-! Walks through dead points turn a uniform injection into a uniform injection into the live points. -/
namespace MlDsa.Target
open Skel Classical
open Problems (unifT)
open FinSum (FinT univ card)
variable {T V : Type} {live band : V → Bool} {e : T → V} {D : List V} {w : Nat}

/-- Dead points lie in the band, the starts e t lie outside, and D lists both. -/
structure Lanes (live band : V → Bool) (e : T → V) (D : List V) : Prop where
  dead : ∀ v, live v = false → band v = true
  out : ∀ t, band (e t) = false
  one : ∀ t t', e t = e t' → t = t'
  nodup : D.Nodup
  starts : ∀ t, e t ∈ D
  bands : ∀ v, band v = true → v ∈ D
namespace Wk
open Skel.Dist
theorem near (h : Lanes live band e D) {π π' : V → V} (a : ∀ x ∈ D, π x = π' x) {x : V} (hx : x ∈ D) :
    walk live π w x = walk live π' w x := by
  induction w generalizing x with
  | zero => exact a x hx
  | succ w ih =>
    simp only [walk, ← a x hx]
    split
    · rfl
    · next z => exact ih (h.bands _ (h.dead _ (Bool.eq_false_iff.2 z)))
/-- A path from x to y through k dead points. -/
def Reach (live : V → Bool) (π : V → V) : Nat → V → V → Prop
  | 0, x, y => π x = y
  | k + 1, x, y => live (π x) = false ∧ Reach live π k (π x) y
theorem reach (π : V → V) (w : Nat) (x : V) : ∃ k ≤ w, Reach live π k x (walk live π w x) := by
  induction w generalizing x with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ w ih =>
    simp only [walk]
    split
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · next z =>
      obtain ⟨k, l, r⟩ := ih (π x)
      exact ⟨k + 1, Nat.succ_le_succ l, Bool.eq_false_iff.2 z, r⟩
section
variable (h : Lanes live band e D) {π : V → V} (hπ : ∀ x ∈ D, ∀ x' ∈ D, π x = π x' → x = x')
include h hπ
theorem same {k : Nat} {x x' y : V} (hx : x ∈ D) (hx' : x' ∈ D) (a : Reach live π k x y) (b : Reach live π k x' y) : x = x' := by
  induction k generalizing x x' with
  | zero => exact hπ x hx x' hx' (a.trans b.symm)
  | succ k ih => exact hπ x hx x' hx' (ih (h.bands _ (h.dead _ a.1)) (h.bands _ (h.dead _ b.1)) a.2 b.2)
theorem longer {k k' : Nat} (l : k ≤ k') {x x' y : V} (hx : x ∈ D) (hx' : x' ∈ D) (a : Reach live π k x y)
    (b : Reach live π k' x' y) : x = x' ∨ live x = false := by
  induction k' generalizing x' with
  | zero => cases Nat.le_zero.1 l; exact .inl (same h hπ hx hx' a b)
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le l with c | c
    · exact .inr ((ih (Nat.le_of_lt_succ c) (h.bands _ (h.dead _ b.1)) b.2).elim (fun z => z ▸ b.1) id)
    · subst c; exact .inl (same h hπ hx hx' a b)
end
def cont (live : V → Bool) (π : V → V) : Nat → V → V
  | 0, x => x
  | m + 1, x => if live x then x else walk live π m x
theorem walk_cont (π : V → V) (m : Nat) (y : V) : walk live π m y = cont live π m (π y) := by cases m <;> rfl
theorem back {π π' : V → V} (hπ : ∀ x, π' (π x) = x) {k : Nat} {x y : V} (a : Reach live π k x y) (m : Nat) :
    walk live π' (k + m) y = cont live π' m x := by
  induction k generalizing x m with
  | zero => rw [Nat.zero_add, walk_cont, ← a, hπ]
  | succ k ih =>
    rw [show k + 1 + m = k + (m + 1) by omega, ih a.2, cont, if_neg (by rw [a.1]; decide), walk_cont, hπ]
theorem live_swp {a b : V} (ha : live a = true) (hb : live b = true) (y : V) : live (swp a b y) = live y := by
  unfold swp
  split
  · next z => rw [z, ha, hb]
  · split
    · next z => rw [z, ha, hb]
    · rfl
theorem swp_dead {a b y : V} (ha : live a = true) (hb : live b = true) (hy : ¬ live y = true) : swp a b y = y := by
  unfold swp
  rw [if_neg fun z : y = a => hy (z ▸ ha), if_neg fun z : y = b => hy (z ▸ hb)]
theorem walk_swp {a b : V} (ha : live a = true) (hb : live b = true) (π : V → V) (x : V) :
    walk live (fun x => swp a b (π x)) w x = swp a b (walk live π w x) := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    simp only [walk, live_swp ha hb]
    split
    · rfl
    · next z => rw [swp_dead ha hb z]; exact ih _
theorem stay_of (h : Lanes live band e D) (π : V → V) (x : V) (z : ¬ live (walk live π w x) = true) : stay band π w x = true := by
  induction w generalizing x with
  | zero => exact h.dead _ (Bool.eq_false_iff.2 z)
  | succ w ih =>
    simp only [walk] at z
    split at z
    · next y => exact absurd y z
    · next y => rw [stay, h.dead _ (Bool.eq_false_iff.2 y), ih _ z]; rfl
theorem ar {i m s b : Rat} (h1 : i ≤ 1) (h2 : 1 ≤ m + s) (h3 : s ≤ b) (h4 : m ≤ 1) : i ≤ m * i + b := by
  have := Rat.mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - m by grind)
  grind
end Wk
open Wk Skel.Dist

theorem walk_local (h : Lanes live band e D) {π π' : V → V} (a : ∀ x ∈ D, π x = π' x) (t : T) :
    walk live π w (e t) = walk live π' w (e t) := near h a (h.starts t)
theorem walk_one (h : Lanes live band e D) {π : V → V} (hπ : ∀ x ∈ D, ∀ x' ∈ D, π x = π x' → x = x') {t t' : T}
    (ok : live (walk live π w (e t)) = true) (a : walk live π w (e t) = walk live π w (e t')) : t = t' := by
  have _ := ok
  obtain ⟨k, -, r⟩ := reach (live := live) π w (e t)
  obtain ⟨k', -, r'⟩ := reach (live := live) π w (e t')
  have lv : ∀ s, ¬ live (e s) = false := fun s z => by have := h.dead _ z; rw [h.out] at this; cases this
  rcases Nat.le_total k k' with l | l
  · exact h.one _ _ ((longer h hπ l (h.starts t) (h.starts t') r (a ▸ r')).resolve_right (lv t))
  · exact (h.one _ _ ((longer h hπ l (h.starts t') (h.starts t) r' (a ▸ r)).resolve_right (lv t'))).symm
/-- The walk back. -/
theorem walk_back {π π' : V → V} (hπ : ∀ x, π' (π x) = x) {x y : V} (hx : live x = true) (hy : live y = true)
    (a : walk live π w x = y) : walk live π' w y = x := by
  have _ := hy
  obtain ⟨k, l, r⟩ := reach (live := live) π w x
  rw [a] at r
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Wk.back hπ r]
  cases m
  · rfl
  · exact if_pos hx
theorem walk_law [FinT T] [FinT V] (h : Lanes live band e D) (v₀ : V) {β : Rat} (hw : w < card V)
    (hβ : ((univ V).countP band : Rat) ≤ β * (card V - w : Nat)) {g : (T → V) → Rat} (hg : Test g) :
    (inj v₀ (univ T) ((univ V).filter live)).E g ≤ (inj v₀ D (univ V)).E (fun π =>
      if ∀ t, live (walk live π w (e t)) = true then g fun t => walk live π w (e t) else 0) + card T * β ^ (w + 1) := by
  let μ : Dist (T → V) := (inj v₀ D (univ V)).bind fun π =>
    if ∀ t, live (walk live π w (e t)) = true then .pure fun t => walk live π w (e t) else .zero
  have hμ : ∀ f, μ.E f = (inj v₀ D (univ V)).E fun π =>
      if ∀ t, live (walk live π w (e t)) = true then f fun t => walk live π w (e t) else 0 := fun f => by
    rw [E_bind]
    refine E_congr _ fun π => ?_
    split
    · exact E_pure ..
    · exact E_zero_dist _
  have s := sym v₀ (l := univ T) FinSum.nodup_univ (u := (univ V).filter live) (FinSum.nodup_univ.filter _) μ (fun ι hι => by
      obtain ⟨π, hp, hι⟩ := supp_bind hι
      split at hι
      · next ok =>
        rw [supp_pure hι]
        exact ⟨fun t _ => List.mem_filter.2 ⟨FinSum.mem_univ _, ok t⟩,
          fun t _ t' _ a => walk_one h (inj_supp v₀ h.nodup FinSum.nodup_univ hp).2 (ok t) a⟩
      · obtain ⟨_, m, _⟩ := hι; cases m)
    (fun a ha b hb f _ => by
      have la := (List.mem_filter.1 ha).2
      have lb := (List.mem_filter.1 hb).2
      rw [hμ, hμ, ← inj_swap v₀ D FinSum.nodup_univ (FinSum.mem_univ a) (FinSum.mem_univ b) (f := fun π =>
        if ∀ t, live (walk live π w (e t)) = true then f fun t => walk live π w (e t) else 0) fun π π' z => by
          simp only [walk_local h z]]
      simp only [walk_swp la lb, live_swp la lb])
    (f := g) fun F F' z => congrArg g (funext fun t => z t (FinSum.mem_univ t))
  have len : D.length ≤ (univ V).length := Nat.le_trans (FinSum.le_cnt_of_list (p := fun _ => True) h.nodup fun _ _ => trivial)
    (FinSum.cnt_le_card _)
  have m1 : 1 ≤ μ.mass + (inj v₀ D (univ V)).E fun π => lsum (univ T) fun t => ind (stay band π w (e t)) := by
    rw [Dist.mass, hμ, ← E_add]
    refine Rat.le_trans (le_of_eq' (inj_mass v₀ D _ len).symm) (E_mono _ fun π => ?_)
    have n0 : 0 ≤ lsum (univ T) fun t => ind (stay band π w (e t)) := lsum_nonneg fun _ _ => ind_nonneg _
    split
    · grind
    · next z =>
      obtain ⟨t, ht⟩ := Classical.not_forall.1 z
      have := le_lsum_of_mem (f := fun t => ind (stay band π w (e t))) (fun _ _ => ind_nonneg _) (FinSum.mem_univ t)
      simp only [stay_of h π _ ht, ind_true] at this
      rwa [Rat.zero_add]
  have m2 : ((inj v₀ D (univ V)).E fun π => lsum (univ T) fun t => ind (stay band π w (e t))) ≤ card T * β ^ (w + 1) := by
    rw [E_lsum]
    refine Rat.le_trans (lsum_le fun t _ => tail v₀ w h.nodup FinSum.nodup_univ (h.starts t)
      (fun z => by rw [h.out] at z; cases z) (fun v _ => h.bands v) hw (Nat.le_refl _) hβ) (le_of_eq' (lsum_const ..))
  rw [← hμ, s]
  exact ar (E_test_le_one _ hg) m1 m2 μ.mass_le_one
end MlDsa.Target
