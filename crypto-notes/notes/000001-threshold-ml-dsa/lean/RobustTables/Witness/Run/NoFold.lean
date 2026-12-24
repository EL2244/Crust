import RobustTables.Witness.Run.Blank
import RobustTables.Witness.Run.Met
import RobustTables.Proof.RunPasses
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! # Control on values: a check with no fold among `3f` preparers

With no fold the tested wire has degree `2f` and its blind has degree `f`, so `3f + 1` points fix their product. Among `3f` preparers true entries need not sum to zero. This
control reads values only, and plays no run. -/
noncomputable section
namespace RobustTables.Witness.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
open RobustTools (entry word)
open MoulinCores (bits)
open scoped Polynomial

section Cube
variable {H Λ : Type} [CommRing Λ] [Nontrivial Λ] {π : Points H Λ} {a : Λ}
/-- Over `3 #U` points, interpolation misses the value 1 of the cube of `φ_U` by a unit. -/
theorem cube_misses (h : π.Slot a) {U P : Finset H} (hP : #P = 3 * #U) (pos : 0 < #P) : IsUnit (∑ j ∈ P, π.weight a P j * π.phi a U (π.x j) ^ 3 - 1) := by
  let M (S : Finset H) : Λ[X] := ∏ u ∈ S, (Polynomial.X - Polynomial.C (π.x u))
  have monic (S) : (M S).IsMonicOfDegree #S := ⟨Polynomial.natDegree_finsetProd_X_sub_C_eq_card _ _, Polynomial.monic_prod_X_sub_C _ _⟩
  have ev (S z) : (M S).eval z = ∏ u ∈ S, (z - π.x u) := by simp [M, Polynomial.eval_prod]
  let l := ∏ u ∈ U, Ring.inverse (a - π.x u)
  have phi (z) : π.phi a U z = (M U).eval z * l := by rw [ev, Points.phi, prod_mul_distrib]
  have low : (M U ^ 3 - M P).natDegree < #P := Polynomial.IsMonicOfDegree.natDegree_sub_lt pos.ne' (by rw [hP, mul_comm]; exact (monic U).pow 3) (monic P)
  have := (Points.Shares.of_poly π a P (le_refl (M U ^ 3 - M P).natDegree)).mul_const (l ^ 3) |>.interpolate subset_rfl low
  rw [sum_congr rfl fun j hj => show _ = π.weight a P j * π.phi a U (π.x j) ^ 3 by
    rw [Polynomial.eval_sub, ev P, prod_eq_zero hj (sub_self _), sub_zero, Polynomial.eval_pow, phi, mul_pow]] at this
  rw [this, Polynomial.eval_sub, Polynomial.eval_pow, sub_mul, ← mul_pow, ← phi, Points.phi_slot h, one_pow, sub_sub_cancel_left, ev]
  exact ((IsUnit.prod_iff.2 fun u _ => h u).mul ((IsUnit.prod_iff.2 fun u _ => (h u).ringInverse).pow 3)).neg
end Cube

variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁]
/-- The premises of the run without the rule that a check with no fold has `3f + 1` preparers. -/
structure Loose (Y : X.Course) : Prop where
  twice : Doubles Y
  ring : (Injective fun c => Y.emb (X.R.up₁ c)) ∧ Nodes Y.node ∧ Y.least ≤ residues Y.Λ
  layout : ∀ b, Passes.Lays Y b
  blocks : ∀ b, ∀ l ∈ Y.blocks b, l.length ≤ Y.deep ∧ (∀ n ∈ l, 1 ≤ n ∧ n ≤ 8) ∧ 2816 < l.prod
  pair : Injective Y.pair
/-- With this rule they are the premises of the run. -/
theorem ok_iff : Y.Ok ↔ Loose Y ∧ ∀ b, Y.blocks b = none → 3 * p.f + 1 ≤ #(X.crew b) := by
  refine ⟨fun h => ⟨⟨h.twice, h.ring, h.layout, fun b l e => ?_, h.pair⟩, fun b e => ?_⟩, fun ⟨h, n⟩ => ⟨h.twice, h.ring, h.layout, fun b => ?_, h.pair⟩⟩
  · have := h.blocks b; rwa [Option.mem_def.1 e] at this
  · have := h.blocks b; rwa [e] at this
  · cases e : Y.blocks b
    exacts [n b e, h.blocks b _ e]
theorem emb_phi (s : X.R.Slot) (B : Finset p.Party) (j : p.Party) :
    Y.emb (X.R.pts₁.phi (X.R.slot₁ s) B (X.R.pts₁.x j)) = Y.pts.phi (Y.slotsΛ.a s) B (Y.pts.x j) := by
  have e := (Passes.shares_up (Y := Y) (Points.Shares.phi _ (X.R.slot₁ s) (X.R.slot₁ s) Set.univ B)).eq_fill (Y.slotsΛ.slot s) (Set.subset_univ _) (j := j) trivial
  rw [e, Points.fill_congr _ _ _ (y' := fun _ => 0) fun l hl => by rw [Points.phi_mem _ _ hl, map_zero], fill_zero, Points.phi_slot (Y.isSlot s), map_one, one_mul]
/-- The view after the true reply to round 1, with weights that keep coefficient `c` of the attempt `a` alone. -/
def single (G : Y.Ground) (a : Name) (c : Fin 256) (g : Y.Dg) : Y.Sight := let y := Y.pair (Y.group a, Y.slotOf a, c)
  ⟨g, g, [(.first (trueReply G.under) ∅, (Pi.single y.1 1, Pi.single y.2 1), 0)]⟩
end RobustTables.Witness.Run

namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course Run
open RobustTools (entry word)
open MoulinCores (bits)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁]

/-- **With no fold among `3f` preparers, true entries need not sum to zero.** Let all named points be zero, and let one coefficient of `u` be other than zero modulo `2^17`. Then
some view has all its replies, each of them true, and for blinds with the one piece 1 the entries of the tally do not sum to zero, under any words. -/
theorem no_fold_sum {C : Finset p.Party} {U : Sets p.Party p.f} {ε : ℝ} (fine : X.Fine C U.1 ε) (ok : Loose Y) {b : Name} (hb : Y.blocks b = none)
    (crew : #(X.crew b) = 3 * p.f) {G : Y.Ground} (z : BlankGround G) {a : Name} (ha : a ∈ X.attempts b) {c : Fin 256} (ne : (product (G.under.x a) G.under.s c : Short) ≠ 0) :
    ∃ u : Y.Sight, u.said.length = Sight.rounds Y b ∧ u.AllTrue U.1 G b ∧ ∀ w : Sets p.Party p.f → RobustTools.Coeffs p.Party Y.Λ,
      ∑ j ∈ X.crew b, entry Y.slotsΛ default (X.crew b) (fun _ => Pi.single U 1) (u.tested U.1 G b j) w j ≠ 0 := by
  have big := Passes.wide fine.ok fine.card (b := b)
  obtain ⟨j₀, -⟩ := card_pos.1 (show 0 < #(X.crew b) by omega)
  let u := single G a c (Classical.arbitrary _)
  refine ⟨u, by simp [u, single, Sight.rounds, hb], fun n hn => ?_, fun w => ?_⟩
  · obtain rfl : n = 0 := by simpa [u, single] using hn
    exact ⟨⟨rfl, empty_subset _⟩, fun a ha c => (Passes.true_first fine.ok.rings ok.twice (ok.layout b) fine.card j₀ ha c).symm⟩
  let φ j := Y.pts.phi (Y.slotsΛ.a (Y.slotOf a)) U.1 (Y.pts.x j)
  let v := Y.emb (X.R.up₁ (product (G.under.x a) G.under.s c)); let r := Y.emb (X.R.up₁ (G.under.r a c))
  have weight {a'} (h : a' ∈ X.attempts b) (c') : u.weight a' c' = if a' = a ∧ c' = c then 1 else 0 := by
    simp only [u, single, Sight.weight, List.head?_cons, Option.map_some, Option.getD_some, Pi.single_apply, ite_zero_mul_ite_zero, mul_one, ← Prod.ext_iff]
    refine if_congr ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩ rfl rfl
    have := ok.pair e
    simp only [Prod.mk.injEq] at this
    exact ⟨((ok.layout b).2 _ h).2.2 a ha this.1 this.2.1, this.2.2⟩
  have tested (j s) : u.tested U.1 G b j none s = if s = Y.slotOf a then v * φ j ^ 2 - r * φ j - (v - r) else 0 := by
    simp only [Sight.tested, hb]
    rw [Passes.start_error s j le_rfl, sum_congr rfl fun a' h => sum_congr rfl fun c' _ => by rw [weight (List.mem_toFinset.1 (mem_filter.1 h).1)]]
    simp only [ite_and, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_ite_eq', mem_univ, if_true, sum_const_zero, mem_filter, List.mem_toFinset, ha, true_and,
      form_blank fine.ok.rings ok.twice z, map_sub, map_mul, map_pow, emb_phi, @eq_comm _ s]
    simp [u, single, Sight.first, trueReply, v, r, φ]
  have off (j t s) : u.tested U.1 G b j (some t) s = 0 := by simp only [Sight.tested, hb]
  have words : ∑ j ∈ X.crew b, Y.pts.weight (Y.slotsΛ.a default) (X.crew b) j * word Y.slotsΛ (X.crew b) {default} w j = 0 :=
    (RobustTools.Proof.wordForm _ _ _ _ Y.slotsΛ p.f (X.crew b) {default} w w).2.1.1 default (mem_singleton_self _)
  have one := Points.Shares.phi Y.pts (Y.slotsΛ.a (Y.slotOf a)) (Y.slotsΛ.a (Y.slotOf a)) (X.crew b) U.1
  rw [Points.phi_slot (Y.slotsΛ.slot _)] at one
  have e₁ := one.interpolate subset_rfl (by omega)
  have e₂ := one.mul_two one |>.interpolate subset_rfl big
  have unit := cube_misses (Y.slotsΛ.slot (Y.slotOf a)) (U := U.1) (P := X.crew b) (by rw [crew, U.2]) (by omega)
  have total : ∑ j ∈ X.crew b, entry Y.slotsΛ default (X.crew b) (fun _ => Pi.single U 1) (u.tested U.1 G b j) w j =
      (∑ j ∈ X.crew b, Y.pts.weight (Y.slotsΛ.a (Y.slotOf a)) (X.crew b) j * φ j ^ 3 - 1) * v := by
    simp only [entry, sum_add_distrib, words, add_zero, Fintype.sum_option, tested, off, mul_zero, sum_const_zero, mul_ite, sum_ite_eq', mem_univ, if_true,
      Points.point_eq_sum, Pi.single_apply, ite_mul, one_mul, zero_mul]
    rw [sum_congr rfl fun j _ => show _ = Y.pts.weight (Y.slotsΛ.a (Y.slotOf a)) (X.crew b) j * φ j ^ 3 * v -
      Y.pts.weight (Y.slotsΛ.a (Y.slotOf a)) (X.crew b) j * (φ j * φ j) * r - Y.pts.weight (Y.slotsΛ.a (Y.slotOf a)) (X.crew b) j * φ j * (v - r) by simp only [φ]; ring]
    simp only [sum_sub_distrib, ← sum_mul, φ, e₁, e₂]
    ring
  rw [total, Ne, unit.mul_right_eq_zero]
  exact fun e => ne (ok.ring.1 (e.trans (by simp)))

/-- **The control is met** among 3 of 4 holders and among 24 of 25. All premises of the claim that true replies pass hold but the rule on checks with no fold, and its
conclusion fails, for a nonce and a key with the one entry 1. -/
theorem no_fold_met : ∀ x ∈ [(4, 1), (25, 8)], ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (Y : X.Course) (U : Sets p.Party p.f) (G : Y.Ground)
    (b : Name) (u : Y.Sight), (p.N, p.f) = x ∧ X.Fine ∅ U.1 (bits 256) ∧ Loose Y ∧ Y.blocks b = none ∧ #(X.crew b) = 3 * p.f ∧
      u.said.length = Sight.rounds Y b ∧ u.AllTrue U.1 G b ∧ ∀ w : Sets p.Party p.f → RobustTools.Coeffs p.Party Y.Λ,
        ∑ j ∈ X.crew b, entry Y.slotsΛ default (X.crew b) (fun _ => Pi.single U 1) (u.tested U.1 G b j) w j ≠ 0 := by
  intro x hx
  obtain ⟨y, hy, rfl, pos⟩ : ∃ y ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], (y.1, y.2.1) = x ∧ 0 < y.2.1 := by revert x; decide
  obtain ⟨p, d, X, _, _, Y, rfl, h, hY⟩ := run_premises_met y hy
  obtain ⟨C', fine⟩ := h.sets ∅ (by simp)
  obtain ⟨hN, hT, -⟩ := h.ok.holders
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset p.Party)) (n := 3 * p.f) (by simp [hN])
  obtain ⟨b, hb⟩ := (h.laid.often S (by dsimp only at pos; omega)).nonempty
  let Y' : X.Course := { Y with blocks := fun _ => none }
  have loose : Loose Y' := ⟨hY.ok.twice, hY.ok.ring, hY.ok.layout, fun _ _ e => by simp [Y'] at e, hY.ok.pair⟩
  let e : Pair := (Pi.single 0 1, 0)
  have one : product e e 0 = 1 := by
    simp only [product, Pi.add_apply, Pi.mul_apply, ← Passes.raised_cross, e, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, Pi.single_apply, mul_ite, mul_one,
      sum_ite_eq', mem_univ, if_true]
    rfl
  let G : Y'.Ground := ⟨⟨fun _ => e, e, 0⟩, ⟨0, 0, (wordStreams _).support_nonempty.some, 0⟩, ⟨0, 0, 0⟩, 0, fun _ => {}⟩
  obtain ⟨u, hu⟩ := no_fold_sum (U := ⟨C', fine.card⟩) fine loose (b := b) rfl (hb ▸ hS) (G := G) ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩ (a := 36 * b)
    (by simp [h.laid.attempts]) (c := 0) (by simp only [G, one]; decide)
  exact ⟨p, X, _, _, Y', _, G, b, u, rfl, fine, loose, rfl, hb ▸ hS, hu⟩

end RobustTables.Witness
