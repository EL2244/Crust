import Seed.Proof.PhasePath
import Seed.Proof.PhasePoly
import Seed.Proof.Dealing.Bind
/-! # The weights that let points off every polynomial pass, and their number -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

variable (w) in
/-- An entry of H(weigh; ·). -/
abbrev Entry := w.τ.Run × Bool × F × (F → w.τ.PartD)
def weighAt (z : w.Draws) (e : w.Entry) : G := z.weigh e.1 e.2.1 e.2.2.1 e.2.2.2
/-- The point that the part for j gives under j's key, and zero at 0. -/
def pt (z : w.Draws) (e : w.Entry) (j : F) : Point F w.τ :=
  if j = 0 then 0 else ((e.2.2.2 j).map fun y => z.stream e.1 e.2.1 e.2.2.1 j
    (w.base.kem.decaps (w.pair e.1.1 j (w.seed e.1.1 j)).2 y.1) + (y.2 e.2.1).getD 0).getD 0
variable (w) in
def Used (M : Finset F) (κ : Bool) (i : I) : Prop :=
  if κ then ∃ s, (w.base.mask M s).1 = i else ∃ v, (w.base.place M v).1 = i
variable (w) in
/-- The receivers of an entry, with the point 0 for zeros. -/
def takers (e : w.Entry) : Finset F :=
  (if e.2.1 then {0} else ∅) ∪ {j ∈ (w.act e.1.1).erase e.2.2.1 | (e.2.2.2 j).isSome}
def badOn (z : w.Draws) (e : w.Entry) (S : Finset F) : Finset G :=
  {g | (∃ i, w.Used (w.act e.1.1) e.2.1 i ∧ ¬ ∃ W, Low (degree w.τ e.2.1) W ∧ ∀ j ∈ S, W j = (pt z e j).1 i) ∧
    ∃ Z, Low (degree w.τ e.2.1) Z ∧ ∀ j ∈ S, Z j = (pt z e j).2 + w.base.check (w.act e.1.1) e.2.1 g (pt z e j).1}
def bad (z : w.Draws) (e : w.Entry) : Finset G := if e.2.2.1 ∈ w.act e.1.1 ∧ 2 * f < #(w.act e.1.1) then
  ((w.takers e).powersetCard (degree w.τ e.2.1 + 2)).biUnion (badOn z e) else ∅

theorem share_badOn (hw : w.Ok N B η) (e : w.Entry) {S : Finset F} (hS : #S = degree w.τ e.2.1 + 2) :
    (#(badOn z e S) : ℝ) ≤ η * Fintype.card G := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rcases (badOn z e S).eq_empty_or_nonempty with h | ⟨g0, h0⟩
  · rw [h, card_empty, Nat.cast_zero]
    exact mul_nonneg hw.check.1 hG.le
  obtain ⟨⟨i, hi, hoff⟩, -⟩ := (mem_filter.1 h0).2
  obtain ⟨j, hj⟩ : S.Nonempty := card_pos.1 (by omega)
  have hT : #(S.erase j) = degree w.τ e.2.1 + 1 := by rw [card_erase_of_mem hj, hS]; rfl
  let D := (pt z e j).1 - through (S.erase j) (fun l => (pt z e l).1) j
  have hD : D i ≠ 0 := fun h => hoff ⟨_, low_through hT.le fun l => (pt z e l).1 i, fun l hl => by
    by_cases c : l = j
    · rw [c]
      exact (Uq.through_map _ (LinearMap.proj i : (I → F) →ₗ[F] F) _ _).trans (sub_eq_zero.1 h).symm
    · exact Uq.through_node (mem_erase.2 ⟨c, hl⟩) _⟩
  have hs := hw.check.2 (w.act e.1.1) e.2.1 D (through (S.erase j) (fun l => (pt z e l).2) j - (pt z e j).2) (by
    unfold Used at hi
    split_ifs at hi ⊢ <;> obtain ⟨s, rfl⟩ := hi <;> exact ⟨s, hD⟩)
  unfold share at hs
  rw [div_le_iff₀ (by convert hG)] at hs
  refine le_trans (Nat.cast_le.2 (card_le_card fun g hg => ?_)) (hs.trans (by congr!))
  simp only [mem_filter, mem_univ, true_and]
  obtain ⟨-, Z, hZ, e1⟩ := (mem_filter.1 hg).2
  have := Uq.through_poly hZ.poly hT.ge j
  rw [Uq.through_congr fun l hl => e1 l (mem_of_mem_erase hl), Uq.through_add, Uq.through_map, e1 j hj] at this
  rw [map_sub]
  linear_combination (exp := 1) -this

theorem card_bad (hw : w.Ok N B η) (e : w.Entry) : (#(bad z e) : ℝ) ≤ B * η * Fintype.card G := by
  have h0 : 0 ≤ η * Fintype.card G := mul_nonneg hw.check.1 (Nat.cast_nonneg _)
  obtain ⟨-, hN, -, -, -, h1, h2⟩ := hw.sizes
  unfold bad
  split_ifs
  swap
  · rw [card_empty, Nat.cast_zero, mul_assoc]
    positivity
  have hc : #{j ∈ (w.act e.1.1).erase e.2.2.1 | (e.2.2.2 j).isSome} ≤ N :=
    (card_le_card ((filter_subset _ _).trans ((erase_subset _ _).trans sdiff_subset))).trans hN
  have hB : (#(w.takers e)).choose (degree w.τ e.2.1 + 2) ≤ B := by
    unfold takers degree
    split_ifs
    · exact (Nat.choose_le_choose _ ((card_union_le _ _).trans (by rw [card_singleton]; omega))).trans h2
    · exact (Nat.choose_le_choose _ (by rwa [empty_union])).trans h1
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  rw [Nat.cast_sum, mul_assoc]
  refine (sum_le_card_nsmul _ _ _ fun S hS => share_badOn hw e (mem_powersetCard.1 hS).2).trans ?_
  rw [card_powersetCard, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hB) h0

theorem zero_not_act (hw : w.Ok N B η) (n : w.τ.Name) : 0 ∉ w.act n := fun h => hw.sizes.2.2.2.1 (mem_sdiff.1 h).1
theorem card_nodes (hw : w.Ok N B η) {r : w.τ.Run} {i : F} (hi : i ∈ w.act r.1) (hr : 2 * f < #(w.act r.1)) (κ : Bool) :
    #(nodes w.plan (w.frameR r) κ i) ≤ degree w.τ κ + 1 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ (hw.streamed _ _ i hi ?_).2.le)
  unfold degree
  split_ifs
  · exact hr
  · exact lt_of_le_of_lt (by change f ≤ 2 * f; omega) hr
theorem low_sharing (hw : w.Ok N B η) {r : w.τ.Run} {i : F} (hi : i ∈ w.act r.1) (hr : 2 * f < #(w.act r.1))
    (s : A.Bs) (κ : Bool) : Low (degree w.τ κ) (tshare z r i s κ) :=
  Uq.Poly.map (LinearMap.fst F (I → F) (Fin k → F)) (low_through (card_nodes hw hi hr κ) _)
theorem tshare_zero (r : w.τ.Run) (i : F) (s : A.Bs) : tshare z r i s true 0 = 0 := by
  unfold tshare sharing
  rw [Uq.through_node (show (0 : F) ∈ nodes w.plan (w.frameR r) true i from mem_insert_self _ _),
    if_pos rfl, if_pos rfl]
  rfl
/-- An honest dealer's parts give its points to members that the run lists with their own keys. -/
theorem pt_true (hw : w.Ok N B η) {r : w.τ.Run} {i j : F} {s : A.Bs} {κ : Bool} (hs : s = w.seed r.1 i) (h0 : j ≠ 0)
    (hk : r.2 j = some (w.keyOf r.1 j)) (ho : w.Opens r i j (w.seed r.1 i) (w.seed r.1 j))
    (h : ((tdeal z r i s).1 j).isSome) :
    (pt z (r, κ, i, (tdeal z r i s).1) j).1 = tshare z r i s κ j := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  simp only [pt, if_neg h0, hy, Option.map_some, Option.getD_some]
  change parts w.plan (raw z) (w.frameR r) i s j = some y at hy
  unfold parts at hy
  obtain ⟨hne, hy⟩ := Option.ite_none_right_eq_some.1 hy
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hy
  have e : streamTo w.plan (raw z) (w.frameR r) i s κ j =
      z.stream r κ i j (w.base.kem.decaps (w.pair r.1 j (w.seed r.1 j)).2 c.1) := by
    unfold streamTo
    rw [hc]
    obtain ⟨ek, he, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain rfl : w.keyOf r.1 j = ek := Option.some.inj (hk.symm.trans he)
    subst hs
    exact congrArg (z.stream r κ i j) (ho.resolve_left (ne_of_mem_erase hne).symm).symm
  unfold tshare
  dsimp only
  split_ifs with c1
  · unfold sharing
    rw [Uq.through_node c1, if_neg h0, e, Option.getD_none, add_zero]
  · rw [Option.getD_some, e, add_sub_cancel]

/-- What a passed check says. -/
theorem checked_eq {r : w.τ.Run} {i j : F} {d : Dealing F w.τ} {y : Shares F w.τ} (h0 : j ≠ 0)
    (h : (d.1 j).bind (checked w.plan (raw z) (w.frameR r) i d j (w.seed r.1 j)) = some y) (κ : Bool) :
    (d.1 j).isSome ∧ y κ = (pt z (r, κ, i, d.1) j).1 ∧
      through (nodes w.plan (w.frameR r) κ i) (fun x => if κ ∧ x = 0 then 0 else d.2 κ x) j =
        (pt z (r, κ, i, d.1) j).2 + w.base.check (w.act r.1) κ (weighAt z (r, κ, i, d.1)) (pt z (r, κ, i, d.1) j).1 :=
            by
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  unfold checked at h
  obtain ⟨h1, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  simp only [pt, if_neg h0, hu, Option.map_some, Option.getD_some, Option.isSome_some, true_and]
  exact ⟨rfl, (h1 κ).2⟩
end Seed.Phase.Game
