import Refine.OutsideTables.Proof.Shares.Expands
import Refine.OutsideTables.Statement.Sums
/-! # Sums helper by helper, and the places of the parts -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open outside_tables.order (Order)
open seed_engine (Abort)

/-! ## Sums over all helpers -/
/-- The term of a sender, and zero for any other helper. -/
def opt {R : Type} [Zero R] (a : ℕ) (O : List ℕ) (x : Option R) : Option R := if a ∈ O then x else some 0
def both {A B : Type} (x : Option A) (y : Option B) : Option (A × B) := x.bind fun a => y.map (a, ·)
section
variable {α A B : Type} [AddCommMonoid A] [AddCommMonoid B]
theorem total_cons' (f : α → Option A) (a l) : total (a :: l) f = (f a).bind fun u => (total l f).map (u + ·) := by
  ext y; simp [total_cons, Option.bind_eq_some_iff]
theorem total_both (l : List α) (f : α → Option A) (g : α → Option B) : total l (fun a => both (f a) (g a)) = both (total l f) (total l g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total_cons', total_cons', total_cons', ih]
    cases f a <;> cases g a <;> cases total l f <;> cases total l g <;> simp [both]
theorem sum_among {O : List ℕ} {M : ℕ} (n : O.Nodup) (h : ∀ a ∈ O, a < M) (g : ℕ → A) :
    ((List.range M).map fun a => if a ∈ O then g a else 0).sum = (O.map g).sum := by
  rw [← List.sum_toFinset _ n, ← List.sum_toFinset _ List.nodup_range, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext a; simpa using h a) fun _ _ => rfl
theorem total_among {O : List ℕ} {M : ℕ} (n : O.Nodup) (h : ∀ a ∈ O, a < M) (f : ℕ → Option A) :
    total O f = total (List.range M) fun a => opt a O (f a) := by
  ext y
  simp only [total_some, ← sum_among n h, List.mem_range, opt]
  refine and_congr ⟨fun c a _ => ?_, fun c a ha => by simpa [ha] using c a (h a ha)⟩ (Eq.congr_left (congrArg _ (List.map_congr_left fun a _ => ?_)))
  · split
    exacts [c a ‹_›, rfl]
  · split <;> rfl
theorem total_range {M : ℕ} {f : ℕ → Option A} (h : ∀ a < M, (f a).isSome) : total (List.range M) f = some (∑ a ∈ Finset.range M, (f a).getD 0) :=
  total_some.2 ⟨fun a ha => h a (List.mem_range.1 ha), by rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]⟩
end
theorem mapM_range {β : Type} {f : ℕ → Option β} {g : ℕ → β} : ∀ {n : ℕ}, (∀ i < n, f i = some (g i)) → (List.range n).mapM f = some ((List.range n).map g)
  | 0, _ => rfl
  | n + 1, h => by simp [List.range_succ, mapM_range fun i hi => h i (Nat.lt_succ_of_lt hi), h n]
theorem Each.forall₂ {T R : Type} {ρ : T → R → Prop} {n l x} (h : Each ρ n l x) : List.Forall₂ ρ l ((List.range n).map x) :=
  List.forall₂_of_length_eq_of_get (by simp [h.1]) fun i h1 _ => by simpa using h.2 i h1
theorem Each.mono {T R R' : Type} {ρ : T → R → Prop} {ρ' : T → R' → Prop} {n l x y} (h : Each ρ n l x) (e : ∀ i < n, ∀ t, ρ t (x i) → ρ' t (y i)) :
    Each ρ' n l y := ⟨h.1, fun i hi => e i (h.1 ▸ hi) _ (h.2 i hi)⟩
/-- A value was added, or the bytes were refused. -/
def Added {S R : Type} [Add R] (rel : S → R → Prop) (v : R) (o : Option R) (r : core.result.Result Unit Abort) (x : S) : Prop :=
  (∃ y, o = some y ∧ r = .Ok () ∧ rel x (v + y)) ∨ (o = none ∧ r = .Err .Malformed)

/-! ## Arcs -/
section
variable {p : Profile}
theorem arc_take (x) {c c' : ℕ} (h : c' ≤ c) : (arc p x c).take c' = arc p x c' := by
  rw [arc, arc, ← List.map_take, List.take_range, min_eq_left h]
theorem rows_le (h : Row p) : 1 ≤ rows p ∧ rows p ≤ 256 := by
  have := sizes h
  rw [rows, Frazil.ceilDiv]
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).2 (by omega), Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))⟩
/-- The place of a helper on an arc. -/
theorem arc_place {x a c : ℕ} (ha : a < p.m.val) (hc : c ≤ p.m.val) : let t := (a + p.m.val - x % p.m.val) % p.m.val
    (t < c ↔ a ∈ arc p x c) ∧ (x + t) % p.m.val = a := by
  intro t
  have l := Nat.mod_lt x (show 0 < p.m.val by omega)
  have e : (x + t) % p.m.val = a := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, show x % p.m.val + (a + p.m.val - x % p.m.val) = a + p.m.val by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha]
  refine ⟨⟨fun c => List.mem_map.2 ⟨t, List.mem_range.2 c, e⟩, fun m => ?_⟩, e⟩
  obtain ⟨i, hi, e'⟩ := List.mem_map.1 m
  have hi := List.mem_range.1 hi
  have := Nat.ModEq.add_left_cancel' x (show Nat.ModEq p.m.val (x + t) (x + i) from e.trans e'.symm)
  rwa [Nat.ModEq.eq_of_lt_of_lt this (Nat.mod_lt _ (by omega)) (by omega)]
end

/-! ## Places -/
/-- The place of part k. -/
def off (lens : List ℕ) (k : ℕ) : ℕ := (lens.take k).sum
theorem off_succ {lens : List ℕ} {k : ℕ} (h : k < lens.length) : off lens (k + 1) = off lens k + lens[k]! := by
  rw [off, off, List.take_add_one, List.getElem?_eq_getElem h, List.sum_append, getElem!_pos lens k h]; simp
theorem off_le (lens : List ℕ) (k : ℕ) : off lens k ≤ lens.sum := by
  conv_rhs => rw [← List.take_append_drop k lens, List.sum_append]
  exact Nat.le_add_right ..
theorem off_all {lens : List ℕ} {k : ℕ} (h : lens.length ≤ k) : off lens k = lens.sum := by rw [off, List.take_of_length_le h]
theorem part_length {lens : List ℕ} {b : Bytes} {k : ℕ} (hb : b.length = lens.sum) (hk : k < lens.length) : (partOf lens b k).length = lens[k]! := by
  have := off_succ hk; have := off_le lens (k + 1)
  simp only [partOf, piece, List.length_take, List.length_drop, off] at *; omega
theorem slice_part (b : Slice U8) {lens : List ℕ} {k : ℕ} (i j : Usize) (hb : b.val.length = lens.sum) (hk : k < lens.length) (hi : i.val = off lens k)
    (hj : j.val = off lens (k + 1)) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨i, j⟩ ⦃ s =>
      bytes s.val = partOf lens (bytes b.val) k ∧ s.val.length = lens[k]! ⦄ := by
  have := off_succ hk; have := off_le lens (k + 1)
  step as ⟨s, es, ls⟩
  refine ⟨?_, by rw [← Slice.length, ls]; omega⟩
  rw [es, List.slice, bytes_take, bytes_drop, partOf, piece, hi, show j.val - off lens k = lens[k]! by omega]; rfl
theorem flat_at (f : ℕ → List ℕ) {w : ℕ} (hf : ∀ y, (f y).length = w) {n y i : ℕ} (hy : y < n) (hi : i < w) :
    ((List.range n).flatMap f)[w * y + i]! = (f y)[i]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    have len : ((List.range n).flatMap f).length = w * n := by simp [List.length_flatMap, hf, mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hy with c | rfl
    · have := Nat.mul_le_mul_left w (show y + 1 ≤ n from c)
      rw [Nat.mul_succ] at this
      rw [← ih c, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem!_eq_getElem?_getD]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left, List.getElem!_eq_getElem?_getD]
theorem left_at {l r : List ℕ} {i : ℕ} (h : i < l.length) : (l ++ r)[i]! = l[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h, List.getElem!_eq_getElem?_getD]
theorem right_at {l r : List ℕ} {i n : ℕ} (h : l.length = n) : (l ++ r)[n + i]! = r[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), h, Nat.add_sub_cancel_left, List.getElem!_eq_getElem?_getD]
section
variable (p : Profile) (o : Order) (a : ℕ)
/-- The number of bundles, and the first parts with commitments and with MACs. -/
abbrev bundles : ℕ := count o 1 / slots p
abbrev shownAt : ℕ := 5 * count o 0 + 2 * bundles p o
abbrev macsAt : ℕ := 6 * count o 0 + 2 * bundles p o + count o 2
theorem lenA : ((List.range (count o 0)).flatMap (attemptLens p o a)).length = 5 * count o 0 := by simp [List.length_flatMap, attemptLens, mul_comm]
theorem lenB : ((List.range (bundles p o)).flatMap (bundleLens p o a)).length = 2 * bundles p o := by simp [List.length_flatMap, bundleLens, mul_comm]
theorem lens_length : (handLens p o a).length = macsAt p o + 1 := by
  simp only [handLens, List.length_append, lenA, lenB, List.length_map, List.length_range, List.length_singleton, macsAt]; omega
variable {o}
theorem lens_attempt {y i : ℕ} (hy : y < count o 0) (hi : i < 5) : (handLens p o a)[5 * y + i]! = (attemptLens p o a y)[i]! := by
  simp only [handLens, List.append_assoc]
  rw [left_at (by rw [lenA]; omega), flat_at (attemptLens p o a) (w := 5) (fun _ => rfl) hy hi]
theorem lens_bundle {b i : ℕ} (hb : b < bundles p o) (hi : i < 2) : (handLens p o a)[5 * count o 0 + 2 * b + i]! = (bundleLens p o a b)[i]! := by
  simp only [handLens, List.append_assoc]
  rw [Nat.add_assoc, right_at (lenA ..), left_at (by rw [lenB]; omega), flat_at (bundleLens p o a) (w := 2) (fun _ => rfl) hb hi]
theorem lens_shown {y : ℕ} (hy : y < count o 0) : (handLens p o a)[shownAt p o + y]! = ifIn a (keepersOf p o.turn.val y) 64 := by
  simp only [handLens, List.append_assoc, shownAt]
  rw [Nat.add_assoc, right_at (lenA ..), right_at (lenB ..), left_at (by simpa using hy)]; simp [hy]
theorem lens_coin {i : ℕ} (hi : i < count o 2) : (handLens p o a)[6 * count o 0 + 2 * bundles p o + i]! = ifIn a (keepersOf p o.turn.val i) 64 := by
  simp only [handLens, List.append_assoc]
  rw [show 6 * count o 0 + 2 * bundles p o + i = 5 * count o 0 + (2 * bundles p o + (count o 0 + i)) by omega, right_at (lenA ..), right_at (lenB ..),
    right_at (by simp), left_at (by simpa using hi)]
  simp [hi]
theorem lens_macs : (handLens p o a)[macsAt p o]! = 32 * p.t.val := by
  simp only [handLens, List.append_assoc]
  rw [show macsAt p o = 5 * count o 0 + (2 * bundles p o + (count o 0 + (count o 2 + 0))) by unfold macsAt; omega, right_at (lenA ..), right_at (lenB ..),
    right_at (by simp), right_at (by simp)]
  rfl
end

/-! ## What one helper adds -/
/-- The digits, y, û, λ û and the wraps. -/
abbrev Acc := (ℕ → ℕ) × (ℕ → Fq) × (ℕ → Fp) × (ℕ → Fp) × Vals
section
variable (p : Profile) (o : Order) (a : ℕ) (part : ℕ → Bytes)
def stepA (y : ℕ) : Option Acc := let τ := o.turn.val
  both (opt a (makersOf p 1 τ y) ((unpack p.digits.val 1536 (part (5 * y))).map fun l (i : ℕ) => l[i]!))
  (both (opt a (makersOf p 0 τ y) ((unpackQ 1280 (part (5 * y + 1))).map cast))
  (both (opt a (sendersOf p τ y) ((unpackP (rows p) (part (5 * y + 2))).map fun l => spread p (sendersOf p τ y) a 1 (cast l)))
  (both (opt a (everyone p) ((unpackP (4 * rows p) (part (5 * y + 3))).map fun l => spread p (everyone p) a 4 (cast l)))
    (opt a (keepersOf p τ y) (readVals (0, 2 * keepers p) (part (5 * y + 4)))))))
def stepK (y : ℕ) : Option (Vals × Vals) := let b := y / slots p; let O := sendersOf p o.turn.val b
  both (opt a O ((readVals (wireLens p) (part (5 * count o 0 + 2 * b))).map (· * weightAt p O a (y % slots p))))
    (opt a (everyone p) ((readVals (productLens p) (part (5 * count o 0 + 2 * b + 1))).map (· * weightAt p (everyone p) a (y % slots p))))
end
section
variable {p : Profile} (h : Row p) (o : Order) (part : ℕ → ℕ → Bytes)
include h
omit h in
/-- Distinct helpers. -/
def Among (p : Profile) (O : List ℕ) : Prop := O.Nodup ∧ ∀ a ∈ O, a < p.m.val
theorem arcs (x : ℕ) {c : ℕ} (hc : c ≤ p.m.val) : Among p (arc p x c) := ⟨Rows.arc_nodup x c hc, fun _ => arc_lt (by have := sizes h; omega)⟩
theorem among_wide (τ y) : Among p (makersOf p 0 τ y) := arcs h _ (by have := sizes h; omega)
theorem among_makers (τ y) : Among p (makersOf p 1 τ y) := arcs h _ (by have := sizes h; omega)
theorem among_senders (τ y) : Among p (sendersOf p τ y) := arcs h _ (by omega)
theorem among_keepers (τ y) : Among p (keepersOf p τ y) := arcs h _ (by have := sizes h; omega)
theorem among_enrollers (S) : Among p (enrollers p S) := arcs h _ (by have := sizes h; omega)
theorem among_first (S) : Among p ((enrollers p S).take (keepers p)) :=
  ⟨(among_enrollers h S).1.sublist (List.take_sublist ..), fun a ha => (among_enrollers h S).2 a (List.mem_of_mem_take ha)⟩
omit h in
theorem among_all : Among p (everyone p) := ⟨List.nodup_range, fun _ => List.mem_range.1⟩
omit h in
theorem Among.total {A : Type} [AddCommMonoid A] {O} (n : Among p O) (f : ℕ → Option A) :
    total (List.range p.m.val) (fun a => opt a O (f a)) = total O f := (total_among n.1 n.2 f).symm
theorem keptOf_eq (y : ℕ) : keptOf p o part y = (total (List.range p.m.val) fun a => stepA p o a (part a) y).map fun s =>
    ⟨s.2.1, _root_.Moulin.phase fun i => ((q * (2 * (s.1 i.val % 2 ^ p.digits.val) + makers p 1) + 2 ^ p.digits.val) / 2 ^ (p.digits.val + 1) : ℕ),
      s.2.2.1, s.2.2.2.1, s.2.2.2.2, (keepersOf p o.turn.val y).flatMap fun a => part a (shownAt p o + y)⟩ := by
  simp only [keptOf, stepA, total_both, (among_makers h _ _).total, (among_wide h _ _).total, (among_senders h _ _).total,
    (among_keepers h _ _).total, among_all.total]
  simp only [both, Option.bind_eq_bind, Option.pure_def, 
    Function.comp_def, Option.map_eq_bind, Option.bind_assoc, Option.bind_some]
theorem kitOf_eq (y : ℕ) : kitOf p o part y = total (List.range p.m.val) fun a => stepK p o a (part a) y := by
  simp only [kitOf, stepK, total_both, (among_senders h _ _).total, among_all.total]
  simp only [both, Option.bind_eq_bind, Option.pure_def, Option.map_eq_bind, Function.comp_def]
end

end Refine.OutsideTables.Proof
