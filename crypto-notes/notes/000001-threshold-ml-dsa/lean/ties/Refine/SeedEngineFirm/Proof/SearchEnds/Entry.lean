import Refine.SeedEngineFirm.Proof.SearchEnds.Base
import Refine.SeedEngineFirm.Proof.Dispute.Scans
/-! # The entries of a failed tally do not cancel -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
open Honest.Rows (Lane laneK laneF laneP laneL)

theorem lane_at (m : Usize) {k : ℕ} (e : m.val = k) : ∃ A : Lane (.L m) (Lam k), A.un = Vec.ls k := by
  subst e; exact ⟨laneL m (.inr rfl), rfl⟩
theorem whole_lane {P : Plan} (K' : Known P C) : RingOk C.whole ∧ ∃ A : Lane C.whole R, A.un = C.values := by
  cases K'
  exacts [⟨okK, laneK (.inr rfl), rfl⟩, ⟨okF, laneF, rfl⟩, ⟨okP26, laneP, rfl⟩,
    ⟨okL (bits22.ge.trans' (by omega)) (bits22.le.trans (by omega)), lane_at _ bits22⟩]
theorem fold_get {ring : Ring} (L : Lane ring R) {c : ℕ} : ∀ (l : List Vec) (z : Vec), z.Has ring c → (∀ x ∈ l, x.Has ring c) →
    L.At c (l.foldl Vec.add z) fun i => L.get z i + (l.map (L.get · i)).sum
  | [], z, h, _ => by simpa using Lane.at_has h
  | x :: l, z, h, k => by
    have hx := k x (.head _)
    refine (fold_get L l _ ((Lane.at_has (A := L) h).add (Lane.at_has hx)).has fun y m => k y (.tail _ m)).congr fun i _ => ?_
    rw [Lane.get_add h hx, List.map_cons, List.sum_cons, add_assoc]
theorem entries_sum (h : Setting C I v len log A) (hf : failed v.P log = some v.test) {e : ℕ → R}
    (he : ∀ j < (members (preparers v.P)).card, revealed C v log j = some (e j)) : ∑ j ∈ range (members (preparers v.P)).card, e j ≠ 0 := fun z => by
  obtain ⟨ok, L, eL⟩ := whole_lane h.laws.known
  have lt := h.tested.1
  have ring : (ringsOf v.P 0)[v.test]! = C.whole := by
    rw [← h.tested.2.1, ringsOf, View.t, getElem!_pos _ v.test (by simpa using lt), getElem!_pos _ v.test lt, List.getElem_map]
  refine (firstOf_some.1 hf).2.1 ?_
  rw [ring]
  let b (j : ℕ) := ((log (rounds v.P) j).drop ((log (rounds v.P) j).length - (tails v.P (rounds v.P)).1 + eachBytes ((ringsOf v.P 0).take v.test))).take
    (ringBytes C.whole 1)
  have one : ∀ j < (members (preparers v.P)).card, ∃ u, decode C.whole 1 (b j) = some u ∧ L.get u 0 = e j := fun j hj => by
    have := he j hj
    simp only [revealed, Dead.take, Dead.size, if_true] at this
    obtain ⟨u, e1, e2⟩ := Option.map_eq_some_iff.1 this
    exact ⟨u, e1, by rw [Lane.get, eL, e2]⟩
  have : Nonempty Vec := ⟨.none⟩
  choose! u u1 u2 using one
  refine ⟨_, mapM_of_each (g := fun j => [u j]) fun j hj => ?_, fun i hi => ?_⟩
  · rw [SeedEngineFirm.eachOf, show decode C.whole 1 _ = _ from u1 j (List.mem_range.1 hj)]
    rfl
  · obtain rfl : i = 0 := by simpa using hi
    have := fold_get L ((List.range (members (preparers v.P)).card).map u) _ (Lane.at_zero (A := L) (c := 1)).has fun x m => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
      exact has_of_decode ok (u1 j (List.mem_range.1 hj))
    simp only [List.getElem!_cons_zero, List.foldl_map] at this ⊢
    refine (this.congr fun i hi => ?_).trans (Lane.at_zero (A := L)).symm
    obtain rfl : i = 0 := by omega
    rw [(Lane.at_zero (A := L)).get, if_pos Nat.one_pos, zero_add, List.map_map, ← z]
    exact sum_congr rfl fun j hj => u2 j (mem_range.1 hj)

end Refine.SeedEngineFirm.Dispute.Ends
