import Refine.OutsideTables.Proof.Values.Weights
import Refine.OutsideTables.Statement.Fitting
import Refine.Frazil.Proof.Honest.Base
/-! # Rows and shares add up, and pads cancel -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open Finset Polynomial
open Refine.Frazil.Honest (Shares)
open _root_.SeedEngine (lag)

theorem ends_comm (a b : ℕ) : ends a b = ends b a := by rw [ends, ends, min_comm, max_comm]
theorem layers_agree (x y : Pairs) (kid) (e : x.«name» = y.«name») (hx : x.me.val < y.keys.val.length) (hy : y.me.val < x.keys.val.length)
    (k : (keyList x.keys)[y.me.val]! = (keyList y.keys)[x.me.val]!) : (layerOf x kid)[y.me.val]! = (layerOf y kid)[x.me.val]! := by
  have a : y.me.val < (keyList x.keys).length := by simpa [keyList] using hy
  have b : x.me.val < (keyList y.keys).length := by simpa [keyList] using hx
  rw [getElem!_pos (keyList x.keys) _ a, getElem!_pos (keyList y.keys) _ b] at k
  rw [getElem!_pos (layerOf x kid) _ (by simpa [layerOf] using a), getElem!_pos (layerOf y kid) _ (by simpa [layerOf] using b)]
  simp only [layerOf, List.getElem_mapIdx, k, e, ends_comm x.me.val]
theorem sum_swap {α β R : Type} [AddCommMonoid R] (A : List α) (B : List β) (g : α → β → R) :
    (A.map fun a => (B.map (g a)).sum).sum = (B.map fun b => (A.map (g · b)).sum).sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp [ih, List.sum_map_add]
/-- What a helper takes off for all signers is what the signers add for all helpers. -/
theorem masks_cancel {R S : Type} [AddCommMonoid R] [AddCommMonoid S] {O O' : List ℕ} {f : ℕ → ℕ → Option R} (w : ℕ → R →+ S) {r : ℕ → R} {σ : ℕ → S}
    (hr : ∀ a ∈ O, total O' (f a) = some (r a)) (hσ : ∀ j ∈ O', total O (fun a => (f a j).map (w a)) = some (σ j)) :
    (O'.map σ).sum = (O.map fun a => w a (r a)).sum := by
  have one : ∀ a ∈ O, ∀ j ∈ O', ((f a j).map (w a)).getD 0 = w a ((f a j).getD 0) := fun a _ j _ => by cases f a j <;> simp
  rw [List.map_congr_left fun j hj => ((total_some.1 (hσ j hj)).2.symm.trans (congrArg List.sum (List.map_congr_left fun a ha => one a ha j hj))),
    ← sum_swap O O' fun a j => w a ((f a j).getD 0)]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  rw [← (total_some.1 (hr a ha)).2, map_list_sum, List.map_map]; rfl
theorem total_congr {α R : Type} [AddCommMonoid R] {l : List α} {f g : α → Option R} (h : ∀ a ∈ l, f a = g a) : total l f = total l g := by
  ext y; simp only [total_some]
  exact and_congr (forall₂_congr fun a ha => by rw [h a ha]) (Eq.congr_left (congrArg _ (List.map_congr_left fun a ha => by rw [h a ha])))
theorem rows_shares {p : Profile} {layer O O' z v s n} {x r σ : ℕ → Vals} (k : Paired2 layer O O')
    (hr : ∀ a ∈ O, total O' (fun j => pairOf (layer a)[j]! z v a j n) = some (r a)) (hσ : ∀ j ∈ O', share p (layer j) j z v O s n = some (σ j)) :
    (O.map fun a => (x a - r a) * weightAt p O a s).sum + (O'.map σ).sum = (O.map fun a => x a * weightAt p O a s).sum := by
  rw [masks_cancel (fun a => AddMonoidHom.mulRight (weightAt p O a s)) hr fun j hj =>
    (total_congr fun a ha => by rw [k a ha j hj]; rfl).trans (hσ j hj), ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left fun a _ => by simp [sub_mul])

/-! ## Interpolation -/
section
variable {R : Type} [CommRing R] {π : ℕ → R} {O : List ℕ}
theorem interpolate {z v : R} {d : ℕ} {y : ℕ → R} (n : O.Nodup) (lt : ∀ a ∈ O, a < 32) (hπ : ∀ a ∈ O, ∀ b ∈ O, a ≠ b → IsUnit (π a - π b))
    (hd : d < O.length) (h : Shares π z d (setOf O) y v) : (O.map fun a => y a * weight π z (setOf O) a).sum = v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  rw [members_setOf lt] at h3
  rw [← h2, SeedEngine.Interp.eval_eq π O.toFinset (fun a ha b hb => hπ a (List.mem_toFinset.1 ha) b (List.mem_toFinset.1 hb)) g
    (by rw [List.toFinset_card_of_nodup n]; omega) z, ← List.sum_toFinset _ n]
  exact sum_congr rfl fun a ha => by rw [h3 a ha, weight, members_setOf lt, mul_comm]
/-- The indicator of slot t has degree κ - 1, the value 1 in slot t and the value 0 in the others. -/
theorem shares_lag (ν : ℕ → R) {κ s t : ℕ} (S : ℕ) (hs : s < κ) (ht : t < κ) (hν : ∀ a < κ, ∀ b < κ, a ≠ b → IsUnit (ν a - ν b)) :
    Shares π (ν s) (κ - 1) S (fun a => lag ν κ t (π a)) (if t = s then 1 else 0) := by
  refine ⟨∏ k ∈ (range κ).erase t, (X - C (ν k)) * C (Ring.inverse (ν t - ν k)), (natDegree_prod_le _ _).trans ?_, ?_, fun j _ => by simp [lag, eval_prod]⟩
  · refine (sum_le_card_nsmul _ _ 1 fun k _ => natDegree_mul_le.trans ?_).trans (by simp [ht])
    simpa using natDegree_X_sub_C_le (ν k)
  · simp only [eval_prod, eval_mul, eval_sub, eval_X, eval_C]
    split
    · subst_vars
      exact prod_eq_one fun k hk => Ring.mul_inverse_cancel _ (hν _ ht _ (mem_range.1 (mem_erase.1 hk).2) (mem_erase.1 hk).1.symm)
    · exact prod_eq_zero (i := s) (mem_erase.2 ⟨Ne.symm ‹_›, mem_range.2 hs⟩) (by simp)
theorem shares_pack (ν : ℕ → R) {κ s d S : ℕ} {x : ℕ → ℕ → R} {v : ℕ → R} (hs : s < κ) (hν : ∀ a < κ, ∀ b < κ, a ≠ b → IsUnit (ν a - ν b))
    (h : ∀ t < κ, Shares π (ν t) d S (x t) (v t)) : Shares π (ν s) (κ - 1 + d) S (fun a => ∑ t ∈ range κ, lag ν κ t (π a) * x t a) (v s) := by
  have one (t) (ht : t ∈ range κ) : Shares π (ν s) (κ - 1 + d) S (fun a => lag ν κ t (π a) * x t a) (if t = s then v s else 0) := by
    obtain ⟨g, g1, g2, g3⟩ := h t (mem_range.1 ht)
    refine ((shares_lag ν S hs (mem_range.1 ht) hν).mul ⟨g, g1, rfl, g3⟩).congr (fun _ _ => rfl) ?_
    split
    · subst_vars; rw [one_mul, g2]
    · rw [zero_mul]
  simpa [hs] using Shares.sum (range κ) one
end
section
variable {p : Profile} (h : Row p)
include h
theorem unit_E {a b : ℕ} (ha : a < p.m.val + slots p) (hb : b < p.m.val + slots p) (ne : a ≠ b) : IsUnit (inE (deg p.inner) a - inE (deg p.inner) b) := by
  have := room_E h; have := (Rows.slots_eq h).1
  exact unit_K.2 (sub_ne_zero.2 fun e => ne (inE_inj ‹_ ∧ _›.1 (by omega) (by omega) e))
theorem points_apart {a b : ℕ} (ha : a < p.m.val) (hb : b < p.m.val) (ne : a ≠ b) :
    IsUnit (pointP a - pointP b) ∧ IsUnit (pointE (deg p.inner) a - pointE (deg p.inner) b) := by
  have := sizes h; have : 40 < P := by decide
  exact ⟨isUnit_sub_P (by omega) (by omega) (by omega), unit_E h (by omega) (by omega) (by omega)⟩
theorem slots_apart {a b : ℕ} (ha : a < slots p) (hb : b < slots p) (ne : a ≠ b) :
    IsUnit (-(a : Fp) - -(b : Fp)) ∧ IsUnit (slotK p.inner a - slotK p.inner b) := by
  have := sizes h; have : 40 < P := by decide
  refine ⟨by simpa [neg_add_eq_sub] using isUnit_sub_P (a := b) (b := a) (by omega) (by omega) ne.symm, unit_E h ?_ ?_ ?_⟩ <;>
    simp only [Frazil.slotAt, (inner_n h).1] <;> split_ifs <;> omega
omit h in
theorem sum_at (O : List ℕ) (x : ℕ → Vals) (i : ℕ) : (O.map x).sum.1 i = (O.map fun a => (x a).1 i).sum ∧ (O.map x).sum.2 i = (O.map fun a => (x a).2 i).sum := by
  induction O with
  | nil => exact ⟨rfl, rfl⟩
  | cons a O ih => simp [ih]
theorem weigh_points {O : List ℕ} {d s : ℕ} {x : ℕ → Vals} {v : Vals} (n : O.Nodup) (lt : ∀ a ∈ O, a < p.m.val) (hd : d < O.length)
    (hx : SharesAt p d s O x v) : (O.map fun a => x a * weightAt p O a s).sum = v := by
  have z := sizes h
  have small : ∀ a ∈ O, a < 32 := fun a ha => by have := lt a ha; omega
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [(sum_at ..).1]
    exact interpolate n small (fun a ha b hb ne => (points_apart h (lt a ha) (lt b hb) ne).1) hd (hx i).1
  · rw [(sum_at ..).2]
    exact interpolate n small (fun a ha b hb ne => (points_apart h (lt a ha) (lt b hb) ne).2) hd (hx i).2
end
theorem rowsFit_all : RowsFit := by
  refine ⟨layers_agree, fun p h => ⟨fun _ _ _ _ _ _ _ _ _ _ => rows_shares, fun O d x v n lt hd hx s hs => ?_, fun _ _ _ _ => weigh_points h, fun O d x v n lt hd hx => ?_, fun τ y S => ?_⟩⟩
  · refine weigh_points h n lt (d := slots p - 1 + d) (by omega) fun i => ⟨?_, ?_⟩
    · simpa [Prod.fst_sum, indicator, scalar] using
        shares_pack (π := pointP) (fun t => -(t : Fp)) hs (fun a ha b hb ne => (slots_apart h ha hb ne).1) fun t ht => (hx t ht i).1
    · simpa [Prod.snd_sum, indicator, scalar] using
        shares_pack (π := pointE (deg p.inner)) (slotK p.inner) hs (fun a ha b hb ne => (slots_apart h ha hb ne).2) fun t ht => (hx t ht i).2
  · have := sizes h
    refine interpolate n (fun a ha => by have := lt a ha; omega) (fun a ha b hb ne => ?_) hd hx
    have := lt a ha; have := lt b hb; have : 40 < Common.q := by decide
    haveI : Fact Common.q.Prime := ⟨by norm_num [Common.q]⟩
    refine (sub_ne_zero.2 fun e => ne ?_).isUnit
    have := (ZMod.natCast_eq_natCast_iff' (a + 1) (b + 1) Common.q).1 (by simpa [pointQ] using e)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have := sizes h
    simp only [sendersOf, everyone, enrollers, arc_length, List.length_range, slots, and_true] at *
    omega

/-! ## Pads -/
theorem pads_cancel {R : Type} [CommRing R] {O : List ℕ} (n : O.Nodup) (g : ℕ → ℕ → Option R) (sym : ∀ a ∈ O, ∀ b ∈ O, g a b = g b a) {r}
    (h : total O (fun a => total (O.filter (· ≠ a)) fun b => (g a b).map (signed (a < b))) = some r) : r = 0 := by
  obtain ⟨ok, rfl⟩ := total_some.1 h
  have one (a) (ha : a ∈ O) : (total (O.filter (· ≠ a)) fun b => (g a b).map (signed (a < b))).getD 0 =
      ∑ b ∈ O.toFinset, ((if a < b then (g a b).getD 0 else 0) - if b < a then (g b a).getD 0 else 0) := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (ok a ha)
    rw [e, Option.getD_some, ← (total_some.1 e).2, ← List.sum_toFinset _ (n.filter _), List.toFinset_filter, sum_filter]
    refine sum_congr rfl fun b hb => ?_
    rw [← sym a ha b (List.mem_toFinset.1 hb)]
    rcases lt_trichotomy a b with c | rfl | c
    · cases g a b <;> simp [signed, c, c.ne', c.not_gt]
    · simp
    · cases g a b <;> simp [signed, c, c.ne, c.not_gt]
  rw [List.map_congr_left one, ← List.sum_toFinset _ n]
  simp only [sum_sub_distrib]
  rw [sum_comm, sub_self]
theorem numbers_nodup (p : Profile) (S : ℕ) : (numbers p S).Nodup := (List.nodup_range.filter _).map fun _ _ e => by omega
theorem padsCancel_all : PadsCancel := by
  refine ⟨fun s o p d kind i l long r hs k h => pads_cancel (numbers_nodup p o.S)
    (fun a b => padOf (prf (layerAt (s a))[b]! "frazil-outside/pad" (d ++ le 1 kind ++ le 1 i ++ ends a b)) l long)
    (fun a ha b hb => by rw [k a ha b hb, ends_comm]) ((total_congr fun j hj => ?_).trans h), fun sh layer x v n O r hs nd k h => pads_cancel nd
    (fun a b => (drawQ (prf (layer a)[b]! "frazil-outside/makers" (x.title ++ le 1 v ++ ends a b)) n 0).map (·.1))
    (fun a ha b hb => by rw [k a ha b hb, ends_comm]) ((total_congr fun j hj => ?_).trans h)⟩
  · rw [Opened.pads, (hs j hj).1, (hs j hj).2]
  · simp only [makerPad, hs j hj, Option.map_map]; rfl

end Refine.OutsideTables.Proof
