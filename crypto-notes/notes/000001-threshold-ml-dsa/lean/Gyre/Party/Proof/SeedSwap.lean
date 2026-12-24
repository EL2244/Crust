import Common.Tools.Coupled
import Common.Tools.Mean
/-! # Reading a table at new places is drawing afresh

A move reads a table `κ` at places that depend in stages on what it has read. If the places are new, swapping the draws of the
move with the table's values at its places is one to one. So the move on the table and the move that draws its values afresh can
be coupled until a place is not new. -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open scoped ENNReal
variable {J P V : Type}

/-- `d` holds the draws `e` off the places `q d`, and the table at them. -/
def Fix (q : (J → V) → J → Option P) (e : J → V) (s : P → V) (d : J → V) : Prop := ∀ j, d j = (q d j).elim (e j) s
def fillT (τ : P → Option V) (κ : P → V) : P → V := fun y => (τ y).getD (κ y)
def Fresh' (τ : P → Option V) (q : J → Option P) : Prop := (∀ j, ∀ y ∈ q j, τ y = none) ∧ ∀ j j', ∀ y ∈ q j, y ∈ q j' → j = j'
variable (q : (J → V) → J → Option P) (τ : P → Option V)
/-- The swap of the draws with the table at the places. -/
def swapF (x : (J → V) × (P → V)) : (J → V) × (P → V) :=
  (fun j => (q x.1 j).elim (x.1 j) x.2, fun y => if h : ∃ j, y ∈ q x.1 j then x.1 h.choose else x.2 y)
variable (taken : (P → V) → (J → V) → J → V)
/-- What the stages give: `taken` is the one fixed point. -/
structure Staged : Prop where
  fix : ∀ s e, Fix q e s (taken s e)
  uniq : ∀ s e d d', Fix q e s d → Fix q e s d' → d = d'
def goodA (x : (J → V) × (P → V)) : Prop := Fresh' τ (q x.1)
def goodB (x : (J → V) × (P → V)) : Prop := Fresh' τ (q (taken (fillT τ x.2) x.1))
def unswap (x : (J → V) × (P → V)) : (J → V) × (P → V) :=
  let d := taken (fillT τ x.2) x.1
  (d, fun y => if h : ∃ j, y ∈ q d j then x.1 h.choose else x.2 y)
variable {q τ taken}
theorem choose_of {e : J → V} (F : Fresh' τ (q e)) {y j} (h : y ∈ q e j) (h' : ∃ j, y ∈ q e j) : h'.choose = j :=
  F.2 _ _ _ h'.choose_spec h
theorem sw_at {e : J → V} {κ : P → V} (F : Fresh' τ (q e)) {y j} (h : y ∈ q e j) : (swapF q (e, κ)).2 y = e j := by
  simp only [swapF, dif_pos (⟨j, h⟩ : ∃ j, y ∈ q e j), choose_of F h]
theorem sw_off {e : J → V} {κ : P → V} {y} (h : ¬ ∃ j, y ∈ q e j) : (swapF q (e, κ)).2 y = κ y := by simp only [swapF, dif_neg h]
theorem swap_taken (S : Staged q taken) {x : (J → V) × (P → V)} (F : goodA q τ x) :
    taken (fillT τ (swapF q x).2) (swapF q x).1 = x.1 := by
  obtain ⟨e, κ⟩ := x
  refine S.uniq _ _ _ _ (S.fix _ _) fun j => ?_
  cases h : q e j with
  | none => simp [swapF, h]
  | some y => simp only [Option.elim, fillT, F.1 j y h, Option.getD_none, sw_at F h]
theorem swap_B (S : Staged q taken) {x} (F : goodA q τ x) : goodB q τ taken (swapF q x) := by
  unfold goodB; rw [swap_taken S F]; exact F
theorem unswap_swap (S : Staged q taken) {x} (F : goodA q τ x) : unswap q τ taken (swapF q x) = x := by
  obtain ⟨e, κ⟩ := x
  unfold unswap; rw [swap_taken S F]
  refine Prod.ext rfl (funext fun y => ?_)
  dsimp only; split
  · rename_i h; obtain ⟨j, hj⟩ := h
    rw [choose_of F hj]; show (q e j).elim (e j) κ = κ y; rw [Option.mem_def.1 hj]; rfl
  · rename_i h; exact sw_off h
theorem unswap_A {x} (F : goodB q τ taken x) : goodA q τ (unswap q τ taken x) := F
theorem swap_unswap (S : Staged q taken) {x} (F : goodB q τ taken x) : swapF q (unswap q τ taken x) = x := by
  obtain ⟨e, κ⟩ := x
  have fx := S.fix (fillT τ κ) e
  have F' : Fresh' τ (q (taken (fillT τ κ) e)) := F
  unfold unswap
  generalize taken (fillT τ κ) e = d at fx F'
  refine Prod.ext (funext fun j => ?_) (funext fun y => ?_)
  · show (q d j).elim (d j) _ = e j
    cases h : q d j with
    | none => rw [fx j, h]; rfl
    | some y => simp only [Option.elim, dif_pos (⟨j, h⟩ : ∃ j, y ∈ q d j), choose_of F' h]
  · by_cases h : ∃ j, y ∈ q d j
    · obtain ⟨j, hj⟩ := h
      rw [sw_at F' hj, fx j, hj]; simp only [Option.elim, fillT, F'.1 j y hj, Option.getD_none]
    · rw [sw_off h]; simp only [dif_neg h]
variable [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] [Fintype V] [Nonempty V]
/-- The bijection: the swap on draws whose places are new, and any bijection elsewhere. -/
def swapEquiv (S : Staged q taken) : (J → V) × (P → V) ≃ (J → V) × (P → V) :=
  let e₁ : {x // goodA q τ x} ≃ {x // goodB q τ taken x} :=
    ⟨fun x => ⟨swapF q x, swap_B S x.2⟩, fun x => ⟨unswap q τ taken x, unswap_A x.2⟩,
      fun x => Subtype.ext (unswap_swap S x.2), fun x => Subtype.ext (swap_unswap S x.2)⟩
  Equiv.subtypeCongr e₁ (Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr e₁]))
omit [Nonempty V] in
theorem swapEquiv_of (S : Staged q taken) {x} (F : goodA q τ x) : swapEquiv (τ := τ) S x = swapF q x := by
  simp [swapEquiv, Equiv.subtypeCongr, Equiv.sumCompl, F]
/-- A move on the table, against a move that draws afresh and is dead where a place is not new. -/
theorem couple_swap (S : Staged q taken) {α β : Type} (F : (J → V) → (P → V) → α) (G : (J → V) → β) (Dead : β → Prop)
    (Rel : α → β → Prop) (hd : ∀ e, ¬ Fresh' τ (q e) → Dead (G e))
    (hr : ∀ e κ, Fresh' τ (q e) → Rel (F (taken (fillT τ (swapF q (e, κ)).2) (swapF q (e, κ)).1) (fillT τ (swapF q (e, κ)).2)) (G e)) :
    Coupled (fun a b => Rel a b ∨ Dead b) 1 0 ((unif ((J → V) × (P → V))).map fun x => F (taken (fillT τ x.2) x.1) (fillT τ x.2))
      ((unif (J → V)).map G) := by
  have e2 : (unif (J → V)).map G = (unif ((J → V) × (P → V))).map fun x => G x.1 := by
    refine ext_mean fun φ => ?_
    rw [mean_map, mean_map, mean_unif_prod]; simp only [mean_const]
  have e1 : ((unif ((J → V) × (P → V))).map fun x => F (taken (fillT τ x.2) x.1) (fillT τ x.2)) =
      (unif ((J → V) × (P → V))).map fun x => F (taken (fillT τ (swapEquiv (τ := τ) S x).2) (swapEquiv (τ := τ) S x).1) (fillT τ (swapEquiv (τ := τ) S x).2) := by
    refine ext_mean fun φ => ?_
    rw [mean_map, mean_map]
    exact (mean_unif_equiv (swapEquiv (τ := τ) S) fun x => φ (F (taken (fillT τ x.2) x.1) (fillT τ x.2))).symm
  rw [e1, e2]
  refine Coupled.of_joint ((unif ((J → V) × (P → V))).map fun x =>
    (F (taken (fillT τ (swapEquiv (τ := τ) S x).2) (swapEquiv (τ := τ) S x).1) (fillT τ (swapEquiv (τ := τ) S x).2), G x.1))
    (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl) ?_
  rintro c hc
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
  by_cases g : goodA q τ x
  · left; dsimp only; rw [swapEquiv_of S g]; exact hr x.1 x.2 g
  · right; exact hd x.1 g
end Gyre.Party.Seeds
