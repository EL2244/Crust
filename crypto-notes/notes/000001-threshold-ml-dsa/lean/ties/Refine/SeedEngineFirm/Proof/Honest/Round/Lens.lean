import Refine.SeedEngineFirm.Statement.HonestRound
import Refine.SeedEngineFirm.Proof.Honest.Fit
import Refine.SeedEngineFirm.Proof.Honest.Pair.Shapes
import Refine.SeedEngine.Proof.Honest.WideBundles
import Refine.SeedEngine.Proof.Honest.Draw
import Refine.SeedEngine.Proof.Later.Base
/-! # One reading for the rings of a firm plan -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Round
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Fit (View viewK viewQ viewS viewZ viewF viewP)
variable {P : Plan} {ring : Batch.Ring} {m c : ℕ}

/-- A view with sums and multiples of vectors, the slots, and the subring S in which points lie. -/
structure Lens (P : Plan) (ring : Batch.Ring) (R : Type) [CommRing R] extends View P.terms ring R where
  S : Subring R
  one : ρ 1 = 1
  add : ∀ a b, (wrap a).add (wrap b) = wrap (List.zipWith (· + ·) a b)
  neg : ∀ a, (wrap a).neg = wrap (a.map (- ·))
  scale : ∀ w a, (wrap a).scale w = wrap (a.map (ρ w * ·))
  has : ∀ c v, v.Has ring c ↔ v = wrap (val v) ∧ (val v).length = c
  slot : ∀ s < P.terms.slots.val, ∀ j < P.terms.n.val, IsUnit (ρ (slotAt P.terms s) - ρ (holderAt (deg P) j))
  slots : ∀ s < P.terms.slots.val, ∀ u < P.terms.slots.val, s ≠ u → IsUnit (ρ (slotAt P.terms s) - ρ (slotAt P.terms u))
  weight : ∀ U j s, ρ (weightsAt P.terms U j s) = weight (fun l => ρ (holderAt (deg P) l)) (ρ (slotAt P.terms s)) U j
  mem : (∀ j, ρ (holderAt (deg P) j) ∈ S) ∧ (∀ s, ρ (slotAt P.terms s) ∈ S) ∧ ∀ y ∈ S, Ring.inverse y ∈ S
  shared : ∀ c s U d y v, Shared P ring c s U d y v → (∀ j ∈ members U, (val (y j)).length = c ∧ ∀ a ∈ val (y j), a ∈ S) ∧
    ∀ i < c, Batch.OnCurve (fun l => ρ (holderAt (deg P) l)) (ρ (slotAt P.terms s)) U d (fun j => (val (y j)).getD i 0) ((val v).getD i 0)
  own : (∀ n, ring ≠ .Z n) → ∀ v, Inside (deg P) ring v → val v ≠ [] → v = wrap (val v)

/-- The field E inside K. -/
def subE (hm : Degree m) : Subring K where
  carrier := {y | Lies m y}
  mul_mem' a b := a.mul hm b
  one_mem' := .one hm
  add_mem' a b := a.add b
  zero_mem' := .zero
  neg_mem' a := by rwa [Set.mem_ofPred, negK]
theorem inverse_mem {R : Type} [CommRing R] [Finite R] (S : Subring R) {y : R} (h : y ∈ S) : Ring.inverse y ∈ S := by
  by_cases u : IsUnit y
  · obtain ⟨u, rfl⟩ := u
    obtain ⟨n, p, e⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
    rw [Ring.inverse_unit, show u⁻¹ = u ^ (n - 1) from inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel p, e]), Units.val_pow_eq_pow_val]
    exact pow_mem h _
  · rw [Ring.inverse_non_unit _ u]; exact zero_mem _
theorem finite_L (n : ℕ) : Finite (Lam n) := Nat.finite_of_card_ne_zero (by
  rw [Rings.card_adjoin (monic_L n), Nat.card_zmod]; positivity)

section
variable (h : Valid P.terms)
/-- Bits, with points in E, and K. -/
def lensK (hr : ring = .K ∨ ring = .Bit) : Lens P ring K where
  toView := viewK h hr
  S := match ring with | .Bit => subE (degree_of h).1 | _ => ⊤
  one := rfl
  add _ _ := rfl
  neg _ := rfl
  scale _ _ := rfl
  has := by rcases hr with rfl | rfl <;> exact fun _ _ => .rfl
  slot _ hs _ hj := slotE_apart h hs hj
  slots _ hs _ hu ne := slotsE_apart h hs hu ne
  weight _ _ _ := rfl
  mem := by
    rcases hr with rfl | rfl
    exacts [⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, ⟨fun _ => HonestDraw.lies_inE (degree_of h).1 _,
      fun _ => HonestDraw.lies_slot (degree_of h).1 _, fun _ a => Bundles.lies_inverse (degree_of h).1 a⟩]
  shared := by
    rcases hr with rfl | rfl
    · exact fun _ _ _ _ _ _ a => ⟨fun j hj => ⟨a.2.2.1 j hj, fun _ _ => trivial⟩, a.2.2.2⟩
    · exact fun _ _ _ _ _ _ a => ⟨fun j hj => ⟨a.2.2.1 j hj, a.2.1 j hj⟩, a.2.2.2⟩
  own _ v _ n := by cases v <;> first | rfl | exact (n rfl).elim
def lensQ : Lens P .Residue Fq where
  toView := viewQ h
  S := ⊤
  one := rfl
  add _ _ := rfl
  neg _ := rfl
  scale _ _ := rfl
  has _ _ := .rfl
  slot _ hs _ hj := slotQ_apart h hs hj
  slots _ hs _ hu ne := slotsQ_apart h hs hu ne
  weight _ _ _ := rfl
  mem := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  shared _ _ _ _ _ _ a := ⟨fun j hj => ⟨a.2.2.1 j hj, fun _ _ => trivial⟩, a.2.2.2⟩
  own _ v _ n := by cases v <;> first | rfl | exact (n rfl).elim
def lensS : Lens P .Short Fs where
  toView := viewS h
  S := ⊤
  one := rfl
  add _ _ := rfl
  neg _ := rfl
  scale _ _ := rfl
  has _ _ := .rfl
  slot _ hs _ hj := Later.slotS_apart h hs hj
  slots _ hs _ hu ne := Later.slotsS_apart h hs hu ne
  weight _ _ _ := rfl
  mem := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  shared _ _ _ _ _ _ a := ⟨fun j hj => ⟨a.2.2.1 j hj, fun _ _ => trivial⟩, a.2.2.2⟩
  own _ v _ n := by cases v <;> first | rfl | exact (n rfl).elim
def lensF : Lens P .F F where
  toView := viewF h
  S := ⊤
  one := map_one toF
  add _ _ := rfl
  neg _ := rfl
  scale _ _ := rfl
  has _ _ := .rfl
  slot _ hs _ hj := map_sub toF _ _ ▸ (slotQ_apart h hs hj).map toF
  slots _ hs _ hu ne := map_sub toF _ _ ▸ (slotsQ_apart h hs hu ne).map toF
  weight := (viewF h).weights nofun nofun
  mem := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  shared _ _ _ _ _ _ a := ⟨fun j hj => ⟨a.2.2.1 j hj, fun _ _ => trivial⟩, a.2.2.2⟩
  own _ v _ n := by cases v <;> first | rfl | exact (n rfl).elim
def lensP : Lens P .P26 P26 where
  toView := viewP h
  S := ⊤
  one := map_one Later.toT
  add _ _ := rfl
  neg _ := rfl
  scale _ _ := rfl
  has _ _ := .rfl
  slot _ hs _ hj := map_sub Later.toT _ _ ▸ (Later.slotS_apart h hs hj).map Later.toT
  slots _ hs _ hu ne := map_sub Later.toT _ _ ▸ (Later.slotsS_apart h hs hu ne).map Later.toT
  weight := (viewP h).weights nofun nofun
  mem := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  shared _ _ _ _ _ _ a := ⟨fun j hj => ⟨a.2.2.1 j hj, fun _ _ => trivial⟩, a.2.2.2⟩
  own _ v _ n := by cases v <;> first | rfl | exact (n rfl).elim
/-- Values modulo 2^n, with points in the Galois ring, and their check ring. -/
def lensZ {n : Usize} (p : 1 ≤ n.val) (hr : ring = .Z n ∨ ring = .L n) : Lens P ring (Lam n.val) where
  toView := viewZ h p hr
  S := match ring with | .Z _ => (embedL (degree_of h).1 p).range | _ => ⊤
  one := rfl
  add := Wide.two_add _
  neg _ := rfl
  scale _ _ := rfl
  has := by rcases hr with rfl | rfl <;> exact fun _ _ => .rfl
  slot _ hs _ hj := Wide.slotZ_apart h p hs hj
  slots _ hs _ hu ne := Wide.slotsZ_apart h p hs hu ne
  weight _ _ _ := rfl
  mem := by
    rcases hr with rfl | rfl
    exacts [⟨fun _ => Wide.img_digits _ p _, fun s => ⟨_, embedL_slot p _ s⟩, fun _ a => have := finite_L n.val; inverse_mem _ a⟩,
      ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩]
  shared := by
    rcases hr with rfl | rfl
    · exact fun _ _ _ _ _ _ a => ⟨fun j hj => ⟨a.2.2.1 j hj, fun y hy => (Wide.img_iff _ p).1 ((a.2.1 j hj).2 y hy)⟩, a.2.2.2⟩
    · exact fun _ _ _ _ _ _ a => ⟨fun j hj => ⟨a.2.2.1 j hj, fun _ _ => trivial⟩, a.2.2.2⟩
  own nz v a _ := by
    obtain rfl := hr.resolve_left (nz n)
    rcases v with _ | _ | _ | _ | ⟨w, l⟩ | _ <;> first | exact False.elim a | skip
    obtain rfl : n.val = w := a
    exact congrArg (Vec.two _) (Vec.ls_two l).symm
end
theorem exists_lens (h : Valid P.terms) (hr : Pair.Placed ring) : ∃ (R : Type) (_ : CommRing R), Nonempty (Lens P ring R) := by
  rcases hr with (rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, p, -⟩) | rfl | ⟨n, rfl, p, -⟩
  exacts [⟨_, _, ⟨lensQ h⟩⟩, ⟨_, _, ⟨lensK h (.inl rfl)⟩⟩, ⟨_, _, ⟨lensF h⟩⟩, ⟨_, _, ⟨lensS h⟩⟩, ⟨_, _, ⟨lensP h⟩⟩, ⟨_, _, ⟨lensZ h p (.inr rfl)⟩⟩,
    ⟨_, _, ⟨lensK h (.inr rfl)⟩⟩, ⟨_, _, ⟨lensZ h p (.inl rfl)⟩⟩]

namespace Lens
variable {R : Type} [CommRing R] (L : Lens P ring R) {u v : Vec}
/-- Lane i of a vector, the point of a holder and a slot. -/
abbrev at' (v : Vec) (i : ℕ) : R := (L.val v).getD i 0
abbrev pt (l : ℕ) : R := L.ρ (holderAt (deg P) l)
abbrev sl (s : ℕ) : R := L.ρ (slotAt P.terms s)
theorem wrap_has {l : List R} (h : l.length = c) : (L.wrap l).Has ring c := (L.has ..).2 (by rw [L.back]; exact ⟨rfl, h⟩)
theorem at_add (a : u.Has ring c) (b : v.Has ring c) (i : ℕ) : L.at' (u.add v) i = L.at' u i + L.at' v i := by
  obtain ⟨a1, a2⟩ := (L.has ..).1 a
  obtain ⟨b1, b2⟩ := (L.has ..).1 b
  conv_lhs => rw [a1, b1, L.add, at', L.back, getD_zip _ (add_zero _) (a2.trans b2.symm)]
theorem at_neg (a : u.Has ring c) (i : ℕ) : L.at' u.neg i = -L.at' u i := by
  conv_lhs => rw [((L.has ..).1 a).1, L.neg, at', L.back, getD_map0 _ neg_zero]
theorem at_scale (a : u.Has ring c) (w : Weights) (i : ℕ) : L.at' (u.scale w) i = L.ρ w * L.at' u i := by
  conv_lhs => rw [((L.has ..).1 a).1, L.scale, at', L.back, getD_map0 _ (mul_zero _)]
theorem ext (a : u.Has ring c) (b : v.Has ring c) (e : ∀ i < c, L.at' u i = L.at' v i) : u = v := by
  obtain ⟨a1, a2⟩ := (L.has ..).1 a
  obtain ⟨b1, b2⟩ := (L.has ..).1 b
  rw [a1, b1, list_ext a2 b2 e]
theorem fold {ι : Type} {f : ι → Vec} : ∀ {l : List ι} {z : Vec}, z.Has ring c → (∀ j ∈ l, (f j).Has ring c) →
    (l.foldl (fun s j => Vec.add s (f j)) z).Has ring c ∧ ∀ i, L.at' (l.foldl (fun s j => Vec.add s (f j)) z) i = L.at' z i + (l.map fun j => L.at' (f j) i).sum
  | [], z, hz, _ => by simpa using hz
  | j :: l, z, hz, h => by
    have hj := h j (by simp)
    obtain ⟨a, b⟩ := fold (l := l) (hz.add hj) fun l hl => h l (by simp [hl])
    exact ⟨a, fun i => by rw [List.foldl_cons, b, L.at_add hz hj, List.map_cons, List.sum_cons, add_assoc]⟩
/-- The sum of the vectors of the members of U. -/
theorem total {U : ℕ} {f : ℕ → Vec} (h : ∀ j ∈ members U, (f j).Has ring c) :
    ((listed U).foldl (fun s j => Vec.add s (f j)) (.zero ring c)).Has ring c ∧
      ∀ i, L.at' ((listed U).foldl (fun s j => Vec.add s (f j)) (.zero ring c)) i = ∑ j ∈ members U, L.at' (f j) i := by
  obtain ⟨a, b⟩ := L.fold (l := listed U) (Vec.has_zero ring c) fun j hj => h j (listed_toFinset U ▸ List.mem_toFinset.2 hj)
  exact ⟨a, fun i => by rw [b, at', L.lane_zero, zero_add, Wide.sum_listed]⟩
include L in
theorem comb_has {ι : Type} (I : Finset ι) (w y) : (combine ring c I w y).Has ring c := by rw [L.comb]; exact L.wrap_has (by simp)
theorem in_of (a : u.Has ring c) (h : ∀ i < c, L.at' u i ∈ L.S) : ∀ y ∈ L.val u, y ∈ L.S := fun y hy => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  simpa [at', hi] using h i (((L.has ..).1 a).2 ▸ hi)
theorem at_in (h : ∀ y ∈ L.val u, y ∈ L.S) (i : ℕ) : L.at' u i ∈ L.S := Pair.getD_in _ h i
theorem weight_in (U j s : ℕ) : L.ρ (weightsAt P.terms U j s) ∈ L.S := by
  rw [L.weight]
  exact prod_mem fun l _ => mul_mem (sub_mem (L.mem.2.1 _) (L.mem.1 _)) (L.mem.2.2 _ (sub_mem (L.mem.1 _) (L.mem.1 _)))
/-- The weights of a set read the value of a curve. -/
theorem interp {U s d : ℕ} {y : ℕ → R} {e : R} (hU : U < 2 ^ P.terms.n.val) (a : Batch.OnCurve L.pt (L.sl s) U d y e) (hd : d < #(members U)) :
    ∑ j ∈ members U, L.ρ (weightsAt P.terms U j s) * y j = e := by
  simp only [L.weight]
  exact a.interp (fun i hi j hj => L.apart i (mem_range.2 (lt_of_member hU hi)) j (mem_range.2 (lt_of_member hU hj))) hd
end Lens

end Refine.SeedEngineFirm.Honest.Round
