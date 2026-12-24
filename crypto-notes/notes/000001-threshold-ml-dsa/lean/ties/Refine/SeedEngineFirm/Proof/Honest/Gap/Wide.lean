import Refine.SeedEngineFirm.Proof.Honest.Gap.Shares
import Refine.SeedEngineFirm.Proof.Honest.Whole.Moves
/-! # Values modulo 2^n in the ring of their check -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch IsRing now_eq Good At moves mem_moves flows)
open Round (told_z values_of)
open Wide (Img)
variable {P : Plan} {m k N h c s S d : ℕ} {y : ℕ → Vec} {v : Vec}

theorem kill (le : k ≤ N) {a b : Lam N} (e : down le a = down le b) : (2 : Lam N) ^ (N - k) * a = 2 ^ (N - k) * b := by
  obtain ⟨z, q⟩ := ker_down le (y := a - b) (by rw [map_sub, e, sub_self])
  rw [← sub_eq_zero, ← mul_sub, q, ← mul_assoc, ← pow_add, Nat.sub_add_cancel le, two_pow_L le_rfl, zero_mul]
/-- A curve in k bits has a curve over it in N bits. -/
theorem lift_curve (hm : Degree (deg P)) (p : 1 ≤ k) (le : k ≤ N) {y : ℕ → Lam N} {e : Lam N}
    (c : Batch.OnCurve (pointZ (deg P) k) (slotZ P.terms k s) S d (fun j => down le (y j)) (down le e)) :
    ∃ z, Batch.OnCurve (pointZ (deg P) N) (slotZ P.terms N s) S d z e ∧ ∀ j ∈ members S, down le (y j) = down le (z j) := by
  obtain ⟨g, a, b, c⟩ := c
  obtain ⟨G, rfl, e2⟩ := Polynomial.exists_degree_eq_of_mem_lifts ((Polynomial.mem_lifts g).2
    (Polynomial.map_surjective (down le) (fun u => ⟨_, (down_readAt le u).trans (readAt_self u)⟩) g))
  rw [← Gather.slot_down hm p le, Polynomial.eval_map_apply] at b
  refine ⟨fun j => (G + .C (e - G.eval (slotZ P.terms N s))).eval (pointZ (deg P) N j), ⟨_, Polynomial.natDegree_add_le_of_degree_le
    ((Polynomial.natDegree_eq_of_degree_eq e2).trans_le a) (by simp), by simp, fun _ _ => rfl⟩, fun j hj => ?_⟩
  have := c j hj
  rw [show pointZ (deg P) k j = down le (pointZ (deg P) N j) by rw [pointZ, pointZ, digits_map, down_zeta hm p], Polynomial.eval_map_apply] at this
  simp [this, b]
/-- The vector holds points of the Galois ring in its own bits, which are k or more. -/
def Held (m k : ℕ) (v : Vec) : Prop := ∃ h l, v = .two h l ∧ k ≤ h ∧ ∀ a ∈ l, Img m h a
theorem lifted_down (hm : Degree m) (p : 1 ≤ k) (le : k ≤ N) (H : Held m k v) :
    (lifted m N v).length = (v.ls k).length ∧ ∀ i, down le ((lifted m N v).getD i 0) = (v.ls k).getD i 0 := by
  obtain ⟨h, l, rfl, hh, hl⟩ := H
  refine ⟨by simp [lifted, Vec.ls], fun i => ?_⟩
  by_cases c : i < l.length
  · simp only [Vec.ls, lifted, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem c, Option.map_some, Option.getD_some]
    conv_rhs => rw [← (Wide.coords_facts hm (p.trans hh) (hl _ (List.getElem_mem c))).2, readAt_point hm p hh]
    rw [along_map, down_zeta hm p]
  · rw [List.getD_eq_default _ _ (by simpa [lifted] using c), List.getD_eq_default _ _ (by simpa [Vec.ls] using c), map_zero]
theorem held_numbers (hm : Degree m) (p : 1 ≤ h) (le : k ≤ h) (l : List ℕ) : Held m k (numbersOf h l) :=
  ⟨h, _, Codes.numbersOf_eq h l, le, List.forall_mem_map.2 fun _ _ => (Wide.img_iff hm p).2 (natCast_mem _ _)⟩
theorem ls_numbers (le : k ≤ h) (l : List ℕ) : (numbersOf h l).ls k = l.map (↑) := by
  simp [Codes.numbersOf_eq, Vec.ls, ← down_eq le, Function.comp_def]
/-- Points that share values modulo 2^n share their lifts, under the factor of n. -/
theorem under_wide (hm : Degree (deg P)) {n : Usize} (p : 1 ≤ n.val) (le : n.val ≤ N) (top : n.val ≤ 41) (H : ∀ j ∈ members (preparers P), Held (deg P) n.val (y j))
    (a : Shared P (.Z n) c s (preparers P) P.terms.f.val y v) : (lifted (deg P) N v).length = c ∧
      Under (pointZ (deg P) N) (slotZ P.terms N) P (2 ^ (N - n.val)) s (fun j => lifted (deg P) N (y j)) (lifted (deg P) N v) := by
  obtain ⟨l, ll, rfl⟩ := told_z (Round.Values.told (m := deg P) a.1 (okZ p top))
  obtain ⟨l1, l2⟩ := lifted_down hm p le (held_numbers hm p le_rfl l)
  have len : (lifted (deg P) N (numbersOf n.val l)).length = c := by rw [l1, ls_numbers le_rfl, List.length_map, ll]
  have each := Later.each_lane (A := readZ P n.val) (V := (numbersOf n.val l).ls n.val) ((l1.symm.trans len).symm ▸ a.2.2)
  choose z z1 z2 using fun i => lift_curve hm p le (y := fun j => (lifted (deg P) N (y j)).getD i 0) (e := (lifted (deg P) N (numbersOf n.val l)).getD i 0)
    ((each i).congr (fun j hj => ((lifted_down hm p le (H j hj)).2 i).symm) (l2 i).symm)
  refine ⟨len, fun j => (List.range c).map (z · j), ⟨fun j _ => by simp [len], fun i => ?_⟩, fun j hj => ?_⟩
  · by_cases hi : i < c
    · exact (z1 i).congr (fun j _ => by rw [Bridge.getD_range _ hi]) rfl
    · exact (OnCurve.zero ..).congr (fun j _ => (List.getD_eq_default _ _ (by simpa using hi)).symm) (List.getD_eq_default _ _ (by omega)).symm
  · have lj : (lifted (deg P) N (y j)).length = c := (lifted_down hm p le (H j hj)).1.trans (a.2.2.1 j hj)
    refine List.ext_getElem (by simp [lj]) fun i h1 h2 => ?_
    have := kill le (z2 i j hj)
    rw [List.getD_eq_getElem _ _ (by simpa using h1)] at this
    simpa using this
/-- Points that share values in n bits share them in fewer bits. -/
theorem shared_down (hm : Degree (deg P)) {n k : Usize} (p : 1 ≤ k.val) (le : k.val ≤ n.val) (top : n.val ≤ 41) {l : List ℕ}
    (a : Shared P (.Z n) c s S d y (numbersOf n.val l)) (ll : l.length = c) : Shared P (.Z k) c s S d y (numbersOf k.val l) := by
  have ls j (hj : j ∈ members S) : (y j).In (.Z k) ∧ (y j).ls k.val = ((y j).ls n.val).map (down le) := by
    have b := (a.2.1 j hj).1
    rcases q : y j with _ | _ | _ | _ | ⟨w, u⟩ | _ <;> rw [q] at b <;> first | exact b.elim | skip
    exact ⟨le.trans b, by simp only [Vec.ls, List.map_map, Function.comp_def, down_readAt]⟩
  refine ⟨values_of hm (Pair.told_numbers p (le.trans top) ll), fun j hj => ⟨(ls j hj).1, fun u hu => ?_⟩,
    fun j hj => ?_, fun i hi => ?_⟩
  · rw [(ls j hj).2] at hu
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hu
    have q : ∀ b ∈ (y j).ls n.val, Img (deg P) n.val b := (a.2.1 j hj).2
    obtain ⟨f, rfl⟩ := q b hb
    exact ⟨f, by rw [← e, along_map, down_zeta hm p]⟩
  · show ((y j).ls k.val).length = c
    rw [(ls j hj).2, List.length_map]
    exact a.2.2.1 j hj
  · refine (Wide.carry (down le) (down_zeta hm p le) (a.2.2.2 i hi)).congr (fun j hj => ?_) ?_
    · exact (getD_map0 _ (map_zero _) ..).symm.trans (congrArg (·.getD i 0) (ls j hj).2.symm)
    · simp only [readZ, ls_numbers le_rfl, getD_map0 _ Nat.cast_zero, map_natCast]
/-- A row with products and a linear part alone, under a factor that clears the change of its wires. -/
theorem row_under {R : Type} [CommRing R] {D : Check.Checks R} {L : Line} {a b : Mem} {u : R} {r : ℕ} (st : L.form.star = none) (wire : L.wire = none)
    (pub : a.publics = b.publics) (h : ∀ w ∈ formWires L.form, u * Check.entry D L (a.points w) r = u * Check.entry D L (b.points w) r) :
    u * Check.row D a L r = u * Check.row D b L r := by
  simp only [Check.row, Check.plain, st, wire, pub, Option.elim_none, mul_add, mul_sub, ← List.sum_map_mul_left]
  congr 3
  · refine List.map_congr_left fun p hp => ?_
    have m w (q : w ∈ [p.1.val, p.2.val]) := h w (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, q⟩))
    rw [← mul_assoc, m _ (by simp), mul_comm u, mul_assoc, m _ (by simp)]
    ring
  · cases e : L.form.linear
    exacts [rfl, congrArg (· - _) (h _ (by simp [formWires, e]))]

end Refine.SeedEngineFirm.Honest.Gap
