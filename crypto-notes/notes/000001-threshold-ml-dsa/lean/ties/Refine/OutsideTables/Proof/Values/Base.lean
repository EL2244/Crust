import Refine.OutsideTables.Statement.Values
import Refine.OutsideTables.Proof.Calls.Profile
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.Large.Lists
import Refine.SeedEngine.Proof.K
import Refine.SeedEngine.Proof.ListsK
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Fq
import Rust.Std.Spec
/-! # Lists that hold values, place by place -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)

export Refine.SeedEngine.Large (P Fp pBytes unpackP belowP manyBelowP RedP IsP resP pointP)
/-- The list has n places, and each stands in the relation to its value. -/
def Each {T R : Type} (ρ : T → R → Prop) (n : ℕ) (l : List T) (x : ℕ → R) : Prop := l.length = n ∧ ∀ i (h : i < l.length), ρ l[i] (x i)
abbrev IsK (a : seed_engine.k.K) (y : K) : Prop := elK a = y
/-- New values on k places from o on, and the old ones elsewhere. -/
def patch {R : Type} (o k : ℕ) (new old : ℕ → R) (j : ℕ) : R := if o ≤ j ∧ j < o + k then new j else old j

section
variable {T R : Type} {ρ : T → R → Prop} {n : ℕ} {l : List T} {x y : ℕ → R}
theorem Each.congr (h : Each ρ n l x) (e : ∀ i < n, x i = y i) : Each ρ n l y := ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem Each.set (h : Each ρ n l x) (i : ℕ) {v : T} (hv : ρ v (y i)) (e : ∀ j < n, j ≠ i → x j = y j) : Each ρ n (l.set i v) y := by
  refine ⟨by simpa using h.1, fun j hj => ?_⟩
  have hj' : j < l.length := by simpa using hj
  rw [List.getElem_set]
  split
  · subst_vars; exact hv
  · rw [← e j (h.1 ▸ hj') (Ne.symm ‹_›)]; exact h.2 j hj'
theorem Each.get [Inhabited T] (h : Each ρ n l x) {i : ℕ} (hi : i < n) : ρ l[i]! (x i) := by
  rw [getElem!_pos l i (h.1 ▸ hi)]; exact h.2 i _
theorem Each.of [Inhabited T] (hl : l.length = n) (h : ∀ i < n, ρ l[i]! (x i)) : Each ρ n l x :=
  ⟨hl, fun i hi => by have := h i (hl ▸ hi); rwa [getElem!_pos l i hi] at this⟩
theorem Each.push (h : Each ρ n l x) {v : T} (hv : ρ v (x n)) : Each ρ (n + 1) (l ++ [v]) x := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  by_cases c : j < l.length
  · rw [List.getElem_append_left c]; exact h.2 j c
  · have : j = n := by have := h.1; simp at hj; omega
    subst this
    rw [List.getElem_append_right (by omega)]; simpa using hv
theorem Each.slice (h : Each ρ n l x) (a k : ℕ) (hk : a + k ≤ n) : Each ρ k ((l.drop a).take k) fun i => x (a + i) :=
  ⟨by simp [h.1]; omega, fun i hi => by simpa using h.2 (a + i) (by simp at hi; omega)⟩
theorem Each.drop (h : Each ρ n l x) (a : ℕ) : Each ρ (n - a) (l.drop a) fun i => x (a + i) :=
  ⟨by simp [h.1], fun i hi => by simpa using h.2 (a + i) (by simp at hi; omega)⟩
theorem Each.take (h : Each ρ n l x) (k : ℕ) (hk : k ≤ n) : Each ρ k (l.take k) x :=
  ⟨by simp [h.1]; omega, fun i hi => by simpa using h.2 i (by simp at hi; omega)⟩
theorem Each.replicate {v : T} (n : ℕ) (h : ∀ i, ρ v (x i)) : Each ρ n (List.replicate n v) x := ⟨by simp, fun i _ => by simpa using h i⟩
/-- A part of the list is written back. -/
theorem Each.splice (h : Each ρ n l x) {a k : ℕ} {m : List T} (hm : Each ρ k m fun i => y (a + i)) (hk : a + k ≤ n) :
    Each ρ n (l.setSlice! a m) (patch a k y x) := by
  have e := h.1; have e' := hm.1
  refine ⟨by simp [e], fun j hj => ?_⟩
  have hj' : j < l.length := by simpa using hj
  unfold patch
  simp only [List.setSlice!, List.getElem_append, List.length_append, List.length_take, List.getElem_take, List.getElem_drop]
  split <;> rename_i c
  · split <;> rename_i d
    · rw [if_neg (by omega)]; exact h.2 j hj'
    · rw [if_pos (by omega)]
      have := hm.2 (j - a) (by omega)
      simp only [show a + (j - a) = j by omega] at this
      convert this using 2; omega
  · rw [if_neg (by omega)]
    convert h.2 j hj' using 2; omega
theorem patch_all (h : Each ρ n l (patch 0 n y x)) : Each ρ n l y := h.congr fun i hi => if_pos (by omega)

/-- A loop that writes place o + i at turn i. J is any further invariant. -/
theorem write_loop {σ β : Type} (get : σ → List T) (J : ℕ → σ → Prop) (o : ℕ) (old new : ℕ → R)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (post : β → Prop) (b : Usize) (s : σ) (hb : o + b.val ≤ n)
    (h0 : Each ρ n (get s) old) (hJ : J 0 s)
    (hs : ∀ (i : Usize) it it' z (hi : o + i.val < (get z).length), i.val < b.val → nextOf it = ok (some i, it') → J i.val z →
      (get z).length = n → ρ (get z)[o + i.val] (old (o + i.val)) →
      body (it, z) ⦃ r => ∃ z' v, r = .cont (it', z') ∧ get z' = (get z).set (o + i.val) v ∧ ρ v (new (o + i.val)) ∧ J (i.val + 1) z' ⦄)
    (hd : ∀ it it' z, nextOf it = ok (none, it') → J b.val z → Each ρ n (get z) (patch o b.val new old) →
      body (it, z) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k z => J k z ∧ Each ρ n (get z) (patch o k new old)) post _ _ _ (by simp)
    ⟨hJ, h0.congr fun i _ => (if_neg (by simp)).symm⟩ ?_ fun it it' z e h => hd it it' z e h.1 h.2
  rintro i it it' z hi e ⟨j, h⟩
  have lt : o + i.val < (get z).length := by rw [h.1]; omega
  have a := h.2 _ lt
  rw [patch, if_neg (by omega)] at a
  refine spec_mono (hs i it it' z lt hi e j h.1 a) ?_
  rintro _ ⟨z', v, rfl, g, hv, j'⟩
  refine ⟨_, rfl, j', g ▸ h.set _ (by rwa [patch, if_pos (by omega)]) fun k _ ne => ?_⟩
  unfold patch
  exact if_congr (by omega) rfl rfl
end

/-! ## Residues and elements -/
theorem holds_each {ty : UScalarTy} {m n : ℕ} [NeZero m] {l : List (UScalar ty)} {x : ℕ → ZMod m} :
    Holds n l x ↔ Each (fun a y => a.val < m ∧ (a.val : ZMod m) = y) n l x := by
  constructor
  · intro h
    have len : l.length = n := by simpa [residues] using congrArg List.length h
    refine ⟨len, fun i hi => ?_⟩
    have : (l[i]).val = (x i).val := by simpa [nats, residues, hi, len ▸ hi] using congrArg (·[i]?) h
    exact ⟨this ▸ ZMod.val_lt _, by rw [this, ZMod.natCast_zmod_val]⟩
  · rintro ⟨len, h⟩
    refine List.ext_getElem (by simp [residues, len]) fun i h1 h2 => ?_
    have := h i (by simpa using h1)
    simp only [nats, residues, List.getElem_map, List.getElem_range]
    rw [← this.2, ZMod.val_natCast, Nat.mod_eq_of_lt this.1]
instance : NeZero P := ⟨P_pos.ne'⟩
theorem holdsP {n : ℕ} {l : List U64} {x : ℕ → Fp} : Holds n l x ↔ Each IsP n l x := holds_each
theorem holdsQ {n : ℕ} {l : List U32} {x : ℕ → Fq} : Holds n l x ↔ Each IsQ n l x := holds_each
theorem holdsK {n : ℕ} {l : List seed_engine.k.K} {x : ℕ → K} : elsK l = (List.range n).map x ↔ Each IsK n l x := by
  constructor
  · intro h
    have len : l.length = n := by simpa [elsK] using congrArg List.length h
    exact ⟨len, fun i hi => by simpa [elsK, hi, len ▸ hi] using congrArg (·[i]?) h⟩
  · rintro ⟨len, h⟩
    exact List.ext_getElem (by simp [elsK, len]) fun i h1 h2 => by simpa [elsK] using h i (by simpa [elsK] using h1)
theorem has_iff {l : Lens} {x : Both} {v : Vals} : Has l x v ↔ Each IsP l.1 x.p.val v.1 ∧ Each IsK l.2 x.k.val v.2 := and_congr holdsP holdsK
theorem Holds.length {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x : ℕ → ZMod m} (h : Holds n l x) : l.length = n := by
  simpa [residues] using congrArg List.length h
theorem Holds.congr {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x y : ℕ → ZMod m} (h : Holds n l x) (e : ∀ i < n, x i = y i) :
    Holds n l y := h.trans (List.map_congr_left fun i hi => by rw [e i (List.mem_range.1 hi)])
theorem Holds.lt {ty : UScalarTy} {m n : ℕ} [NeZero m] {l : List (UScalar ty)} {x : ℕ → ZMod m} (h : Holds n l x) : ∀ a ∈ l, a.val < m := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ((holds_each.1 h).2 i hi).1
theorem cast_nats {ty : UScalarTy} {m : ℕ} (l : List (UScalar ty)) {i : ℕ} (hi : i < l.length) : cast (m := m) (nats l) i = (l[i].val : ZMod m) := by
  simp [cast, nats, hi]
/-- Words under m hold their own residues. -/
theorem holds_self {ty : UScalarTy} {m : ℕ} [NeZero m] {l : List (UScalar ty)} (h : ∀ a ∈ l, a.val < m) : Holds l.length l (cast (m := m) (nats l)) :=
  holds_each.2 ⟨rfl, fun _ hi => ⟨h _ (List.getElem_mem hi), (cast_nats l hi).symm⟩⟩
theorem holds_cast {ty : UScalarTy} {m n : ℕ} [NeZero m] {l : List (UScalar ty)} {y : List ℕ} (e : nats l = y) (hn : y.length = n)
    (h : ∀ a ∈ y, a < m) : Holds n l (cast (m := m) y) := by
  subst e
  rw [← hn, nats_length]
  exact holds_self fun a ha => h _ (List.mem_map.2 ⟨a, ha, rfl⟩)
theorem Holds.cast_eq {ty : UScalarTy} {m n : ℕ} [NeZero m] {l : List (UScalar ty)} {x : ℕ → ZMod m} (h : Holds n l x) {i : ℕ} (hi : i < n) :
    cast (nats l) i = x i := by
  have := holds_each.1 h
  rw [cast_nats l (this.1 ▸ hi)]; exact (this.2 i _).2
theorem cast_residues {m n : ℕ} [NeZero m] (x : ℕ → ZMod m) {i : ℕ} (hi : i < n) : cast (residues n x) i = x i := by
  simp [cast, residues, hi]
theorem each_self (l : List seed_engine.k.K) : Each IsK l.length l ((elsK l).getD · 0) :=
  ⟨rfl, fun i hi => by simp [IsK, elsK, List.getD_eq_getElem?_getD, hi]⟩
theorem Has.lens {l : Lens} {x : Both} {v : Vals} (h : Has l x v) : x.p.val.length = l.1 ∧ x.k.val.length = l.2 :=
  ⟨(has_iff.1 h).1.1, (has_iff.1 h).2.1⟩
theorem Has.congr {l : Lens} {x : Both} {v w : Vals} (h : Has l x v) (a : ∀ i < l.1, v.1 i = w.1 i) (b : ∀ i < l.2, v.2 i = w.2 i) : Has l x w :=
  has_iff.2 ⟨(has_iff.1 h).1.congr a, (has_iff.1 h).2.congr b⟩
theorem Has.red {l : Lens} {x : Both} {v : Vals} (h : Has l x v) : RedP x.p.val := Holds.lt h.1
theorem Has.self {l : Lens} {x : Both} {v : Vals} (h : Has l x v) : Has l x (vals x) := by
  obtain ⟨a, b⟩ := Has.lens h
  exact ⟨a ▸ holds_self (Has.red h), holdsK.2 (b ▸ each_self _)⟩
theorem Has.vals_eq {l : Lens} {x : Both} {v : Vals} (h : Has l x v) : (∀ i < l.1, (vals x).1 i = v.1 i) ∧ ∀ i < l.2, (vals x).2 i = v.2 i := by
  refine ⟨fun i hi => Holds.cast_eq h.1 hi, fun i hi => ?_⟩
  simp only [vals, h.2]
  simp [List.getD_eq_getElem?_getD, hi]
theorem has_upTo {l : Lens} {x : Both} {v : Vals} : Has l x (upTo l v) ↔ Has l x v :=
  ⟨fun h => Has.congr h (fun _ c => if_pos c) fun _ c => if_pos c, fun h => Has.congr h (fun _ c => (if_pos c).symm) fun _ c => (if_pos c).symm⟩
theorem lens_eq {a : Array Usize 2#usize} {l : Lens} (h : IsLens a l) : ∃ x y : Usize, a.val = [x, y] ∧ x.val = l.1 ∧ y.val = l.2 := by
  have := a.property
  match e : a.val, this with
  | [x, y], _ => exact ⟨x, y, rfl, by simpa [IsLens, e, nats] using h⟩
theorem isLens_make (x y : Usize) : IsLens (Array.make 2#usize [x, y]) (x.val, y.val) := rfl
theorem neg_K (x : K) : -x = x := CharTwo.neg_eq x
theorem signed_K (b : Bool) (x : K) : signed b x = x := by cases b <;> simp [signed, neg_K]
theorem signed_fst (b : Bool) (x : Vals) : (signed b x).1 = signed b x.1 := by cases b <;> rfl
theorem signed_snd (b : Bool) (x : Vals) (i : ℕ) : (signed b x).2 i = x.2 i := by cases b <;> simp [signed, neg_K]
theorem signed_apply {R : Type} [CommRing R] (b : Bool) (x : ℕ → R) (i : ℕ) : signed b x i = signed b (x i) := by cases b <;> rfl

theorem lend {T : Type} (v : alloc.vec.Vec T) : lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ :=
  (spec_ok _).2 ⟨rfl, fun _ => rfl⟩
theorem unwipe {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem low_byte (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq, ← le_mod 1 x.val]; rfl
theorem isP_small {a : U64} {n : ℕ} (h : a.val = n) (hn : n < 2 ^ 48) : IsP a (n : Fp) := isP_of_val h (hn.trans (by decide))
theorem many_lt {t} : ∀ {n i l j}, manyBelowQ t n i = some (l, j) → l.length = n ∧ ∀ x ∈ l, x < q
  | 0, _, _, _, h => by cases h; simp
  | n + 1, i, l, j, h => by
    obtain ⟨a, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, e', h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨u, v⟩ := many_lt (l := b.1) (j := b.2) e'
    refine ⟨by simp [u], List.forall_mem_cons.2 ⟨?_, v⟩⟩
    unfold belowQ at e
    split at e
    · cases e; exact Nat.find_spec ‹∃ _, _›
    · cases e

/-! ## Sums that may be missing -/
section
variable {α R : Type} [AddCommMonoid R] {f : α → Option R}
@[simp] theorem total_nil : total [] f = some 0 := rfl
theorem total_cons {a l y} : total (a :: l) f = some y ↔ ∃ u v, f a = some u ∧ total l f = some v ∧ u + v = y := by
  simp only [total, List.mapM_cons, Option.map_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨_, ⟨u, a, v, b, rfl⟩, rfl⟩; exact ⟨u, _, a, ⟨v, b, rfl⟩, by simp⟩
  · rintro ⟨u, _, a, ⟨v, b, rfl⟩, rfl⟩; exact ⟨_, ⟨u, a, v, b, rfl⟩, by simp⟩
/-- A sum has a value just if all terms do, and it is their sum. -/
theorem total_some {l : List α} {y} : total l f = some y ↔ (∀ a ∈ l, (f a).isSome) ∧ (l.map fun a => (f a).getD 0).sum = y := by
  induction l generalizing y with
  | nil => simp
  | cons a l ih =>
    simp only [total_cons, ih, List.forall_mem_cons, List.map_cons, List.sum_cons]
    constructor
    · rintro ⟨u, v, e, ⟨h, rfl⟩, rfl⟩; exact ⟨⟨by simp [e], h⟩, by simp [e]⟩
    · rintro ⟨⟨c, h⟩, rfl⟩
      obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 c
      exact ⟨u, _, e, ⟨h, rfl⟩, by simp [e]⟩
theorem total_of {l : List α} {g : α → R} (h : ∀ a ∈ l, f a = some (g a)) : total l f = some (l.map g).sum :=
  total_some.2 ⟨fun a ha => by simp [h a ha], congrArg _ (List.map_congr_left fun a ha => by simp [h a ha])⟩
theorem total_none {l : List α} : total l f = none ↔ ∃ a ∈ l, f a = none := by
  constructor
  · intro h
    by_contra c
    rw [total_some.2 ⟨fun a ha => Option.isSome_iff_ne_none.2 fun e => c ⟨a, ha, e⟩, rfl⟩] at h
    cases h
  · rintro ⟨a, ha, e⟩
    cases h : total l f with
    | none => rfl
    | some y => have := (total_some.1 h).1 a ha; simp [e] at this
/-- The terms of a sum that has a value. -/
theorem total_terms {l : List α} {y} (h : total l f = some y) : ∃ g : α → R, (∀ a ∈ l, f a = some (g a)) ∧ (l.map g).sum = y :=
  ⟨fun a => (f a).getD 0, fun a ha => by obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 ((total_some.1 h).1 a ha); simp [e], (total_some.1 h).2⟩
theorem sum_take_succ (g : α → R) (l : List α) {i : ℕ} (hi : i < l.length) : ((l.take (i + 1)).map g).sum = ((l.take i).map g).sum + g l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.sum_append]; simp
end

end Refine.OutsideTables.Proof
