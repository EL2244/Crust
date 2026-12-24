import Common.Tools.Ring
import Common.Tools.RingSlots
import Common.Tools.Prog
import Glaze.Centred.Statement.Rounds
/-! # Key generation in five rounds: dealers, points, masks and loops -/
noncomputable section
namespace Glaze.Game.Generated.Keys
open Common hiding Vec
open Function Classical Polynomial
open Finset hiding image
variable {ρ : Row} {Γ : Setting} {α β : Type}

/-! ## Choice -/
theorem anyOf_spec {P : α → Prop} {a : α} (h : anyOf P = some a) : P a := by
  unfold anyOf at h; split at h <;> cases h; exact Exists.choose_spec ‹_›
theorem anyOf_none {P : α → Prop} : anyOf P = none ↔ ∀ a, ¬ P a := by unfold anyOf; split <;> simp_all
theorem anyOf_some {P : α → Prop} {a : α} (h : P a) : ∃ b, anyOf P = some b ∧ P b := ⟨_, dif_pos ⟨a, h⟩, Exists.choose_spec ⟨a, h⟩⟩
theorem anyOf_eq {P : α → Prop} {a : α} (h : P a) (one : ∀ b, P b → b = a) : anyOf P = some a :=
  let ⟨b, e, p⟩ := anyOf_some h; one b p ▸ e

/-! ## Sizes -/
/-- What the algebra reads of a class. -/
structure Sizes (ρ : Row) : Prop where (pos : 0 < ρ.T) (le : ρ.T ≤ ρ.N) (small : ρ.N ≤ 25) (groups : ρ.T < ρ.N → ρ.groups.length = ρ.m - 1)
theorem sizes (h : ρ ∈ rows) : Sizes ρ := by
  have : ∀ ρ ∈ rows, 0 < ρ.T ∧ ρ.T ≤ ρ.N ∧ ρ.N ≤ 25 ∧ (ρ.T < ρ.N → ρ.groups.length = ρ.m - 1) := by decide +kernel
  exact let ⟨a, b, c, d⟩ := this ρ h; ⟨a, b, c, d⟩
theorem card_holders (s : Sizes ρ) (U : PieceSet ρ) : #U.1ᶜ = ρ.m := by
  have := s.pos; have := s.le
  rw [card_compl, U.2, Fintype.card_fin, Row.m]; omega

/-! ## Dealers -/
variable {i j : Party ρ} {U : PieceSet ρ}
theorem deals_unique (a : Deals i U) (b : Deals j U) : i = j := Option.some.inj (Eq.trans (Eq.symm a) b)
theorem deals_not_mem (a : Deals i U) : i ∉ U.1 := mem_compl.1 ((mem_sort _).1 (List.mem_of_getElem? a))
theorem exists_deals (s : Sizes ρ) (U : PieceSet ρ) : ∃ i, Deals i U :=
  ⟨_, List.getElem?_eq_getElem (by rw [members, length_sort, card_holders s]; exact Nat.mod_lt _ (Nat.succ_pos _))⟩
theorem anyOf_deals (a : Deals i U) : anyOf (Deals · U) = some i := anyOf_eq (P := (Deals · U)) a fun _ b => deals_unique b a
/-- Each piece has one dealer. -/
theorem sum_dealt_on [AddCommMonoid α] (S : Finset (Party ρ)) (p : PieceSet ρ → α) :
    ∑ i ∈ S, ∑ U with Deals i U, p U = ∑ U with ∃ l ∈ S, Deals l U, p U := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  split
  · next h => obtain ⟨l, m, d⟩ := h; rw [sum_eq_single_of_mem l m fun j _ n => if_neg fun c => n (deals_unique c d), if_pos d]
  · next h => exact sum_eq_zero fun l m => if_neg fun d => h ⟨l, m, d⟩
theorem sum_dealt [AddCommMonoid α] (s : Sizes ρ) (p : PieceSet ρ → α) : ∑ i, ∑ U with Deals i U, p U = ∑ U, p U := by
  rw [sum_dealt_on, filter_true_of_mem fun U _ => let ⟨l, d⟩ := exists_deals s U; ⟨l, mem_univ l, d⟩]

/-! ## Points -/
theorem point_ne_zero (s : Sizes ρ) (l : Party ρ) : point l ≠ 0 := fun e => by
  have := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff ..).1 e); have := s.small; have := l.2
  simp only [q] at *; omega
theorem point_injective (s : Sizes ρ) : Injective (point (ρ := ρ)) := fun a b e => by
  have := (ZMod.natCast_eq_natCast_iff' ..).1 e; have := s.small; have := a.2; have := b.2
  simp only [q] at *; exact Fin.ext (by omega)
theorem lagrange_zero (s : Sizes ρ) (U : PieceSet ρ) : lagrange U 0 = 1 :=
  prod_eq_one fun u _ => by rw [sub_zero, div_self (point_ne_zero s u)]
theorem lagrange_mem (h : i ∈ U.1) : lagrange U (point i) = 0 := prod_eq_zero h (by rw [sub_self, zero_div])
/-- `L_H` is a polynomial of degree under `T`. -/
theorem lagrange_poly (s : Sizes ρ) (U : PieceSet ρ) : ∃ F : Fq[X], F.degree < ρ.T ∧ ∀ x, F.eval x = lagrange U x := by
  refine ⟨∏ u ∈ U.1, C (point u)⁻¹ * (C (point u) - X), ?_, fun x => by simp [lagrange, eval_prod, div_eq_inv_mul]⟩
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_prod_le ..).trans_lt ?_))
  refine (sum_le_card_nsmul _ _ 1 fun u _ => (natDegree_C_mul_le ..).trans (by compute_degree)).trans_lt ?_
  have := s.pos; rw [U.2, smul_eq_mul]; omega
/-- The values lie on polynomials of degree under `T` whose values at 0 are `t`. -/
def Lies (y : Party ρ → Common.Vec 6 Fq) (t : Common.Vec 6 Fq) : Prop :=
  ∀ k, ∃ F : Fq[X], F.degree < ρ.T ∧ (∀ l, F.eval (point l) = y l k) ∧ F.eval 0 = t k
variable {y y' : Party ρ → Common.Vec 6 Fq} {t t' : Common.Vec 6 Fq}
/-- Values at `T` points fix the value at 0. -/
theorem Lies.unique (s : Sizes ρ) (a : Lies y t) (b : Lies y' t') (S : Finset (Party ρ)) (big : ρ.T ≤ #S) (e : ∀ l ∈ S, y l = y' l) : t = t' := by
  funext k
  obtain ⟨F, d, f, z⟩ := a k
  obtain ⟨G, d', g, z'⟩ := b k
  rw [← z, ← z', eq_of_degrees_lt_of_eval_index_eq S (point_injective s).injOn (d.trans_le (by exact_mod_cast big))
    (d'.trans_le (by exact_mod_cast big)) fun l m => by rw [f, g, e l m]]
theorem atZero_iff (s : Sizes ρ) : atZero y = some t ↔ Lies y t := by
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · obtain ⟨F, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨F k, (anyOf_spec e k).1, (anyOf_spec e k).2, rfl⟩
  · choose F d f z using id h
    obtain ⟨G, e, g⟩ := anyOf_some (P := fun F : Fin (6 * 256) → Fq[X] => ∀ i, (F i).degree < ρ.T ∧ ∀ l, (F i).eval (point l) = y l i)
      fun i => ⟨d i, f i⟩
    rw [atZero, e]
    exact congrArg some (Lies.unique s (fun k => ⟨G k, (g k).1, (g k).2, rfl⟩) h univ (by simpa using s.le) fun _ _ => rfl)
theorem Lies.add (a : Lies y t) (b : Lies y' t') : Lies (y + y') (t + t') := fun k =>
  let ⟨F, d, f, z⟩ := a k; let ⟨G, d', g, z'⟩ := b k
  ⟨F + G, (degree_add_le ..).trans_lt (max_lt d d'), fun l => by simp [f, g], by simp [z, z']⟩
theorem Lies.neg (a : Lies y t) : Lies (-y) (-t) := fun k =>
  let ⟨F, d, f, z⟩ := a k; ⟨-F, by rwa [degree_neg], fun l => by simp [f], by simp [z]⟩
theorem lies_zero : Lies (0 : Party ρ → Common.Vec 6 Fq) 0 := fun _ => ⟨0, by simp, by simp, by simp⟩
theorem lies_one (s : Sizes ρ) (U : PieceSet ρ) (z : Common.Vec 6 Fq) : Lies (fun l : Party ρ => lagrange U (point l) • z) z := fun k =>
  let ⟨F, d, f⟩ := lagrange_poly s U
  ⟨z k • F, (degree_smul_le ..).trans_lt d, fun l => by simp [f, mul_comm], by simp [f, lagrange_zero s]⟩
/-- These sums lie on one polynomial, whose value at 0 is the sum of all terms. -/
theorem lies_sum (s : Sizes ρ) (S : Finset (PieceSet ρ)) (z : PieceSet ρ → Common.Vec 6 Fq) :
    Lies (fun l : Party ρ => ∑ U ∈ S, lagrange U (point l) • z U) (∑ U ∈ S, z U) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact lies_zero
  | insert U S n ih => simp only [sum_insert n]; exact (lies_one s U (z U)).add ih
theorem atZero_zero (s : Sizes ρ) : atZero (0 : Party ρ → Common.Vec 6 Fq) = some 0 := (atZero_iff s).2 lies_zero
theorem atZero_sum (s : Sizes ρ) (S : Finset (PieceSet ρ)) (z : PieceSet ρ → Common.Vec 6 Fq) :
    atZero (fun l : Party ρ => ∑ U ∈ S, lagrange U (point l) • z U) = some (∑ U ∈ S, z U) := (atZero_iff s).2 (lies_sum s S z)
/-- The images that the holders of a deal open fix the image of the sum of all pieces. -/
theorem atZero_held (s : Sizes ρ) (d : Deal ρ) (A : Mat) :
    atZero (fun l : Party ρ => ∑ U, lagrange U (point l) • image A ((d.heldBy l).piece U)) = some (image A (∑ U, d.piece U)) := by
  rw [image_sum, ← atZero_sum s]
  refine congrArg _ (funext fun l => sum_congr rfl fun U _ => ?_)
  by_cases c : l ∈ U.1
  · simp only [lagrange_mem c, zero_smul]
  · exact congrArg (fun x => _ • image _ x) (if_neg c)
/-- Values on a polynomial move the value at 0 and keep the verdict. -/
theorem atZero_add (s : Sizes ρ) (a : Lies y' t') : atZero (y + y') = (atZero y).map (· + t') := by
  refine Option.ext fun t => ?_
  simp only [Option.map_eq_some_iff, atZero_iff s]
  exact ⟨fun h => ⟨t - t', by simpa [sub_eq_add_neg] using h.add a.neg, sub_add_cancel ..⟩, fun ⟨_, h, e⟩ => e ▸ h.add a⟩

/-! ## Masks and residues -/
/-- The masks of pairs cancel. -/
theorem sum_signed [AddCommGroup α] (S : Finset (Party Γ.ρ)) (r : Party Γ.ρ → Party Γ.ρ → α) (symm : ∀ i l, i ≠ l → r i l = r l i) :
    ∑ i ∈ S, signed S i (r i) = 0 := by
  have e (i : Party Γ.ρ) : signed S i (r i) = ∑ l ∈ S, (if i < l then r i l else 0) - ∑ l ∈ S, if l < i then r l i else 0 := by
    rw [signed, ← sum_sub_distrib, ← sum_erase S (a := i) (by simp)]
    refine sum_congr rfl fun l m => ?_
    rcases lt_trichotomy i l with c | c | c
    · simp [c, c.not_gt]
    · exact absurd c.symm (ne_of_mem_erase m)
    · simp [c, c.not_gt, symm l i c.ne]
  simp only [e, sum_sub_distrib]
  rw [sub_eq_zero, sum_comm]
/-- A signed sum splits along a set and its complement. -/
theorem signed_univ [AddCommGroup α] (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (r : Party Γ.ρ → α) :
    signed univ i r = signed S i r + signed Sᶜ i r := by
  rw [signed, signed, signed, ← sum_union (disjoint_compl_right.mono (erase_subset ..) (erase_subset ..)), ← erase_union_distrib, union_compl]
theorem modPair_add (x y : Pair) : modPair (x + y) = modPair x + modPair y := Prod.ext (modq_add ..) (modq_add ..)
theorem modPair_sub (x y : Pair) : modPair (x - y) = modPair x - modPair y := Prod.ext (modq_sub ..) (modq_sub ..)
theorem modPair_zero : modPair 0 = 0 := Prod.ext modq_zero modq_zero
theorem modPair_sum {ι : Type} (S : Finset ι) (f : ι → Pair) : modPair (∑ l ∈ S, f l) = ∑ l ∈ S, modPair (f l) :=
  Prod.ext (by simp [modPair, Prod.fst_sum, modq_sum]) (by simp [modPair, Prod.snd_sum, modq_sum])
theorem modPair_centredPair (x : Residue) : modPair (centredPair x) = x := Prod.ext (modq_centred _) (modq_centred _)
theorem centredPair_zero : centredPair 0 = 0 := Prod.ext (funext fun _ => by simp [centredPair, centred]) (funext fun _ => by simp [centredPair, centred])
theorem image_congr (A : Mat) {x y : Pair} (e : modPair x = modPair y) : image A x = image A y := by
  rw [image, image, show modq x.1 = modq y.1 from congrArg Prod.fst e, show modq x.2 = modq y.2 from congrArg Prod.snd e]
/-- Openings that are zero give `u₀ = 0` and `t = 0`. -/
theorem outcome_zero (s : Sizes ρ) (A : Mat) : outcome A (0 : Party ρ → Opened₅) = some 0 := by
  have : atZero (fun _ : Party ρ => 0) = some 0 := atZero_zero s
  simp [outcome, this, centred, centredPair_zero, image_zero]

/-! ## Loops over a finite type -/
section Across
variable {ι Q Q' σ : Type} [Fintype ι] {R : Q → Type} {R' : Q' → Type}
theorem across_pure (v : ι → β) : across (fun k => (pure (v k) : Prog Q R β)) = pure v := by
  rw [across, each_pure, map_pure]; exact congrArg pure (funext fun k => by simp)
theorem via_across (h : (x : Q) → Prog Q' R' (R x)) (f : ι → Prog Q R β) : (across f).via h = across fun k => (f k).via h := by
  rw [across, via_map, via_each, across]
end Across

end Glaze.Game.Generated.Keys
