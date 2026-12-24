import Refine.SeedEngineFirm.Proof.Honest.Rows.Lanes
import Refine.SeedEngineFirm.Proof.Honest.Pair.Codes
import Refine.SeedEngine.Proof.Honest.BundlesBytes
import Refine.SeedEngine.Proof.Honest.WideBundles
/-! # Points lie in a ring in which their bytes read back -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Vectors (Pointed)
variable {m : ℕ} {ring : Ring} {R : Type} [CommRing R]

/-- The points of a ring of places lie in S, and so do weights and words. -/
structure Point (m : ℕ) (ring : Ring) (R : Type) [CommRing R] extends Flat m ring R where
  S : Subring R
  root : z ∈ S
  inv : ∀ y ∈ S, Ring.inverse y ∈ S
  hom : (∀ a b, ρ (a * b) = ρ a * ρ b ∧ ρ (a - b) = ρ a - ρ b ∧ ρ a⁻¹ = Ring.inverse (ρ a)) ∧ ∀ U f, ρ (prodOn U f) = ∏ u ∈ U, ρ (f u)
  sites : ∀ t, degreeOf t = m → (∀ j, ρ (holderAt m j) ∈ S) ∧ (∀ s, ρ (slotAt t s) ∈ S) ∧
    ∀ U j s, ρ (weightsAt t U j s) = weight (fun j => ρ (holderAt m j)) (ρ (slotAt t s)) U j
  typed : ∀ c d v, IsVec m m ring c d v → v.Has ring c → ∀ y ∈ un v, y ∈ S
  round : ∀ l : Load, Pointed m l → l.ring = ring → ∀ v f, toLane.At l.count v f → (∀ i < l.count, f i ∈ S) →
    takeBundle m l (putPoints m ring v) = some v ∧ (putPoints m ring v).length = l.bytes
  word : ∀ aes (k : keys.Keys) label U (asks : List firm.words.Ask) i j c σ, degreeOf k.terms = m → asks[i]! = askFor ring c σ → c ≤ Usize.max →
    let w := wordOf aes k label U asks i j
    (∃ f, toLane.At c (narrowed ring w) f ∧ ∀ i < c, f i ∈ S) ∧ ∀ T : Vec, T.Has ring c → T.add (w.scale 1) = T.add (narrowed ring w)
  narrow : (∀ n, ring ≠ .Z n) → ∀ v, narrowed ring v = v
theorem getD_mem (S : Subring R) {l : List R} (h : ∀ y ∈ l, y ∈ S) (i : ℕ) : l.getD i 0 ∈ S := by
  by_cases c : i < l.length
  · rw [List.getD_eq_getElem _ _ c]; exact h _ (List.getElem_mem c)
  · rw [List.getD_eq_default _ _ (not_lt.1 c)]; exact zero_mem _
theorem grid_at {α β : Type} (f : ℕ → α → β) (l : List α) {c i : ℕ} (hc : c < m) (hi : i < l.length) :
    ((List.range m).flatMap fun d => l.map (f d))[c * l.length + i]? = some (f c l[i]) := by
  have := congrArg (·[i]?) (Pair.flat_at (f := fun d => l.map (f d)) (n := l.length) (fun _ => List.length_map _) (List.range m) (i := c) (by simpa using hc))
  simpa [List.getElem?_take, hi, Nat.mul_comm] using this
/-- The weights of words lie in a ring that holds all points and slots and their inverses. -/
theorem word_weight (S : Subring R) (inv : ∀ y ∈ S, Ring.inverse y ∈ S) {t : keys.Terms} (ρ : Weights → R)
    (h : ∀ a b, ρ (a * b) = ρ a * ρ b ∧ ρ (a - b) = ρ a - ρ b ∧ ρ a⁻¹ = Ring.inverse (ρ a)) (hp : ∀ U f, ρ (prodOn U f) = ∏ u ∈ U, ρ (f u))
    (hw : ∀ a (d : ℕ), ρ (a ^ d) = ρ a ^ d) (hx : ∀ j, ρ (holderAt (degreeOf t) j) ∈ S) (hs : ∀ j, ρ (slotAt t j) ∈ S) (U σ j l V d) :
    ρ (wordWeight t U σ j l V d) ∈ S := by
  simp only [wordWeight, (h _ _).1, (h _ 1).2.2, (h _ _).2.1, hp, hw]
  exact mul_mem (mul_mem (prod_mem fun _ _ => mul_mem (sub_mem (hx _) (hx _)) (inv _ (sub_mem (hx _) (hx _))))
    (mul_mem (prod_mem fun _ _ => sub_mem (hx _) (hs _)) (prod_mem fun _ _ => sub_mem (hx _) (hx _)))) (pow_mem (hx _) _)
theorem scale_one {c v} (A : Lane ring R) (h : A.ρ 1 = 1) {f} (a : A.At c v f) : v.scale 1 = v :=
  ((a.scale 1).congr fun i _ => by rw [h, one_mul]).trans a.symm
theorem free_round (hm : Degree m) (f : Pair.Free ring) {c v} (h : v.Has ring c) :
    decode ring c (encode m ring v) = some v ∧ (encode m ring v).length = ringBytes ring c :=
  have t := Pair.told_of_has (m := m) f h; ⟨t.reads hm, h.encode_length t.ok⟩
theorem word_is {aes} {k : keys.Keys} {label U} {asks : List firm.words.Ask} {i j c σ} (q : asks[i]! = askFor ring c σ) (hc : c ≤ Usize.max) :
    ∃ (I : Finset (ℕ × ℕ)) (σ' : ℕ × ℕ) (V : ℕ × ℕ → ℕ) (x : ℕ × ℕ → ℕ → ℕ), wordOf aes k label U asks i j = combine (askRing (askFor ring c σ)) c I
      (fun r => wordWeight k.terms U σ' j k.me.val (V r) r.2) fun r => rowOf (degreeOf k.terms) (askRing (askFor ring c σ)) c true (x r) :=
  ⟨_, _, _, _, by simp only [wordOf, q, show (askFor ring c σ).count.val = c from Mirror.word_val hc]; rfl⟩

/-- The field E in K. -/
def fieldE (hm : Degree m) : Subring K where
  carrier := {y | Lies m y}
  mul_mem' := Lies.mul hm
  one_mem' := .one hm
  add_mem' := Lies.add
  zero_mem' := .zero
  neg_mem' h := (negK _).symm ▸ h
theorem inE_mem (hm : Degree m) (a : ℕ) : inE m a ∈ fieldE hm := by
  unfold inE digits
  exact Lies.sum fun i _ => (Lies.zeta hm).pow hm i
def onK (hm : Degree m) : Point m .Bit K where
  toFlat := flatK m
  S := fieldE hm
  root := Lies.zeta hm
  inv _ := Bundles.lies_inverse hm
  hom := ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  sites t e := by
    subst e
    exact ⟨fun _ => inE_mem hm _, fun s => (slotE_eq t s ▸ inE_mem hm _ : slotE t s ∈ fieldE hm), fun _ _ _ => rfl⟩
  typed c d v h t y hy := by
    obtain ⟨a, -, -, p⟩ := h.bit t.there
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (p.2.2 ▸ (show y ∈ v.ks from hy) :)
    exact Lies.sum fun i _ => (Lies.bit hm _).mul hm ((Lies.zeta hm).pow hm i)
  round l hp e v f a hf := by
    have len := (Pair.grid_length (m := m) (fun c y => ((coords m y).testBit c).toNat) v.ks).trans (congrArg _ a.has.2)
    have lt : ∀ x ∈ (List.range m).flatMap fun c => v.ks.map fun y => ((coords m y).testBit c).toNat, x < 2 ^ 1 := fun x hx => by
      simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨_, -, _, -, rfl⟩ := hx
      exact Bool.toNat_lt _
    have := Codes.unpack_pack lt
    rw [len, unpack] at this
    split at this
    swap
    · cases this
    rename_i g
    rw [hp.bytes, takeBundle, e, if_pos (.inl rfl), unpackBits, putPoints, if_pos (by rwa [Nat.mul_one, Nat.one_mul] at g)]
    refine ⟨congrArg some (Eq.trans (congrArg _ (List.map_congr_left fun i hi => ?_)) a.symm), by simpa [ringBytes] using g.1⟩
    have hi := List.mem_range.1 hi
    obtain ⟨n, hn, q⟩ := hf i hi
    rw [← q, inE, digits_eq _ hn]
    refine Finset.sum_congr rfl fun c hc => ?_
    have u : v.ks = (List.range l.count).map f := a.un
    have at' := grid_at (fun c y => ((coords m y).testBit c).toNat) v.ks (Finset.mem_range.1 hc) (i := i) (by simpa [u] using hi)
    obtain ⟨b, at'⟩ := List.getElem?_eq_some_iff.1 at'
    have := (Bundles.pack_bit lt b).trans at'
    simp only [u, List.length_map, List.length_range, List.getElem_map, List.getElem_range, ← q, coords_inE hm hn] at this
    rw [bitK, u, this]
  word aes k label U asks i j c σ e q hc := by
    subst e
    obtain ⟨I, s, V, x, e⟩ := word_is (aes := aes) (k := k) (label := label) (U := U) (j := j) q hc
    have a : (laneK (.inl rfl)).At c (wordOf aes k label U asks i j) fun l => ∑ r ∈ I, (wordWeight k.terms U s j k.me.val (V r) r.2).k *
      (rowOf (degreeOf k.terms) .Bit c true (x r)).ks.getD l 0 := e
    refine ⟨⟨_, a, fun i _ => sum_mem fun r _ => mul_mem (word_weight (fieldE hm) (fun _ => Bundles.lies_inverse hm) (·.k) (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => inE_mem hm _) (fun s => (slotE_eq _ s ▸ inE_mem hm _ : slotE k.terms s ∈ fieldE hm)) ..)
      (getD_mem _ (fun y hy => ?_) _)⟩, fun T _ => by rw [scale_one _ rfl a]; rfl⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact Lies.sum fun i _ => (Lies.bit hm _).mul hm ((Lies.zeta hm).pow hm i)
  narrow _ _ := rfl
def onQ (hm : Degree m) : Point m .Residue Fq where
  toFlat := flatQ m
  S := ⊤
  root := trivial
  inv _ _ := trivial
  hom := ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  sites _ _ := ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => rfl⟩
  typed _ _ _ _ _ _ _ := trivial
  round l hp e v f a _ := by
    rw [hp.bytes, takeBundle, e, if_neg (by simp)]
    exact free_round hm (.inl rfl) a.has
  word aes k label U asks i j c σ e q hc := by
    obtain ⟨I, s, V, x, a⟩ := word_is (aes := aes) (k := k) (label := label) (U := U) (j := j) q hc
    exact ⟨⟨_, a, fun _ _ => trivial⟩, fun T _ => by rw [scale_one laneQ rfl a]; rfl⟩
  narrow _ _ := rfl
def onS (hm : Degree m) : Point m .Short Fs where
  toFlat := flatS m
  S := ⊤
  root := trivial
  inv _ _ := trivial
  hom := ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  sites _ _ := ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => rfl⟩
  typed _ _ _ _ _ _ _ := trivial
  round l hp e v f a _ := by
    rw [hp.bytes, takeBundle, e, if_neg (by simp)]
    exact free_round hm (.inr (.inr (.inr (.inl (.inl rfl))))) a.has
  word aes k label U asks i j c σ e q hc := by
    obtain ⟨I, s, V, x, a⟩ := word_is (aes := aes) (k := k) (label := label) (U := U) (j := j) q hc
    exact ⟨⟨_, a, fun _ _ => trivial⟩, fun T _ => by rw [scale_one laneS rfl a]; rfl⟩
  narrow _ _ := rfl
theorem inverse_in (hm : Degree m) {n : ℕ} (p : 1 ≤ n) (y : Lam n) (h : y ∈ (embedL hm p).range) : Ring.inverse y ∈ (embedL hm p).range := by
  obtain ⟨g, rfl⟩ := h
  by_cases c : IsUnit (embedL hm p g)
  · exact Wide.img_inverse hm p ((unit_G hm p g).2 (red_embedL hm p g ▸ (unit_L p _).1 c))
  · rw [Ring.inverse_non_unit _ c]; exact zero_mem _
theorem slot_in {t : keys.Terms} (hm : Degree (degreeOf t)) {n : ℕ} (p : 1 ≤ n) (s : ℕ) : slotZ t n s ∈ (embedL hm p).range := by
  unfold slotZ
  split
  exacts [zero_mem _, Wide.img_digits hm p _]
def onZ (hm : Degree m) (n : Usize) (p : 1 ≤ n.val) (le : n.val ≤ 32) : Point m (.Z n) (Lam n.val) where
  toFlat := flatZ m n
  S := (embedL hm p).range
  root := ⟨_, embedL_gen hm p⟩
  inv := inverse_in hm p
  hom := ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  sites t e := by subst e; exact ⟨fun _ => Wide.img_digits hm p _, slot_in hm p, fun _ _ _ => rfl⟩
  typed c d v h t y hy := by
    obtain ⟨a, j, -, q, ⟨-, le, -⟩, -⟩ := h.z t.there
    simp only [q, flatZ, laneL, Vec.ls, pointsZ, List.map_map, List.mem_map, Function.comp] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact (Wide.img_iff hm p).1 ⟨_, readAt_point hm p le ..⟩
  round l hp e v f a hf := by
    have u : v.ls n.val = (List.range l.count).map f := a.un
    obtain ⟨b1, b2⟩ := Wide.planes_back hm p (c := l.count) (y := f) fun i hi => (Wide.img_iff hm p).2 (hf i hi)
    rw [hp.bytes, takeBundle, e, if_pos (.inr ⟨n, rfl⟩), putPoints, u]
    dsimp only
    unfold unpack at b1 ⊢
    split at b1
    swap
    · cases b1
    rename_i g
    rw [if_pos g]
    exact ⟨congrArg some (Eq.trans (congrArg _ (List.map_congr_left fun i hi => b2 i (List.mem_range.1 hi))) a.symm), g.1⟩
  word aes k label U asks i j c σ e q hc := by
    subst e
    have p32 : 1 ≤ (32#usize).val := by decide
    obtain ⟨I, s, V, x, e⟩ := word_is (aes := aes) (k := k) (label := label) (U := U) (j := j) q hc
    have a : (laneL 32#usize (.inl rfl)).At c (wordOf aes k label U asks i j) fun l => ∑ r ∈ I, (wordWeight k.terms U s j k.me.val (V r) r.2).l 32 *
      ((rowOf (degreeOf k.terms) (.Z 32#usize) c true (x r)).ls 32).getD l 0 := e
    refine ⟨⟨_, by rw [a]; exact congrArg (Vec.two n.val) List.map_map, fun i _ => ?_⟩, fun T hT => by
      rw [scale_one _ rfl a, a, hT.1]; simp only [laneL, narrowed, Vec.add, Vec.ls, map_readAt_self]⟩
    obtain ⟨f, e⟩ := (Wide.img_iff hm p32).2 (sum_mem (t := I) fun r _ => mul_mem (word_weight _ (inverse_in hm p32) (·.l 32) (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => Wide.img_digits hm p32 _) (slot_in hm p32) U s j k.me.val (V r) r.2)
      (getD_mem _ (l := (rowOf (degreeOf k.terms) (.Z 32#usize) c true (x r)).ls 32) (fun y hy => by
        simp only [rowOf, Vec.ls_two, if_true, List.mem_map] at hy
        obtain ⟨_, -, rfl⟩ := hy
        exact (Wide.img_iff hm p32).1 ⟨_, rfl⟩) i))
    exact (Wide.img_iff hm p).1 ⟨f, (congrArg _ e).trans (readAt_point hm p le ..)⟩
  narrow h := absurd rfl (h n)

namespace Point
variable (A : Point m ring R) {t : keys.Terms} (e : degreeOf t = m)
include e
theorem weight_mem (U j s : ℕ) : A.ρ (weightsAt t U j s) ∈ A.S := by
  obtain ⟨a, b, c⟩ := A.sites t e
  rw [c]
  exact prod_mem fun _ _ => mul_mem (sub_mem (b _) (a _)) (A.inv _ (sub_mem (a _) (a _)))
theorem indicator_mem (σ j s) : A.ρ (indicatorAt t σ j s) ∈ A.S := by
  obtain ⟨a, b, -⟩ := A.sites t e
  simp only [indicatorAt, zerosAt, (A.hom.1 _ _).1, (A.hom.1 _ 1).2.2, (A.hom.1 _ _).2.1, A.hom.2, e]
  exact mul_mem (mul_mem (prod_mem fun _ _ => sub_mem (a _) (b _)) (prod_mem fun _ _ => sub_mem (a _) (a _)))
    (A.inv _ (mul_mem (prod_mem fun _ _ => sub_mem (b _) (b _)) (prod_mem fun _ _ => sub_mem (b _) (a _))))
end Point
theorem star_mem (S : Subring R) {x s : List R} (hx : ∀ y ∈ x, y ∈ S) (hs : ∀ y ∈ s, y ∈ S) (c : ℕ) : ∀ y ∈ starOf c x s, y ∈ S := fun y hy => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  refine sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (mul_mem ?_ (getD_mem S hx _)) (getD_mem S hs _)
  split
  exacts [one_mem _, neg_mem (one_mem _)]
theorem dot_mem (S : Subring R) {x s : List R} (hx : ∀ y ∈ x, y ∈ S) (hs : ∀ y ∈ s, y ∈ S) (d : Dot) : ∀ y ∈ dotLanes d x s, y ∈ S := fun y hy => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  have side {x : List R} (hx : ∀ y ∈ x, y ∈ S) (v n i b o) : sideLane x v n i b o ∈ S := by
    unfold sideLane
    cases Batch.entryOf v _ i b
    exacts [zero_mem _, getD_mem S hx _]
  exact sum_mem fun _ _ => mul_mem (side hx ..) (side hs ..)
theorem spread_mem (A : Point m ring R) {c cnt w l} {M : ℕ → ℕ → R} (hw : ∀ s, A.ρ (w s) ∈ A.S) (h : ∀ e ∈ l, ∀ n, M e.1 n ∈ A.S) (i) :
    spread A.toFlat c cnt w l M i ∈ A.S := list_sum_mem fun y hy => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  refine mul_mem (hw _) (sum_mem fun _ _ => mul_mem (pow_mem A.root _) ?_)
  unfold inRange
  split
  exacts [h e he _, zero_mem _]

end Refine.SeedEngineFirm.Honest.Rows
