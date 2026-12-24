import Refine.SeedEngineFirm.Proof.Vectors.Narrow
import Refine.SeedEngine.Proof.Plan.Vecs
/-! # Multiples of points -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Proof.Residue

theorem zip_scaled {R : Type} [CommRing R] {f : U32 → R} {r a b : List U32} {y : R} (h1 : r.length = a.length) (h2 : b.length = a.length)
    (h : ∀ i : ℕ, f r[i]! = f a[i]! + y * f b[i]!) : r.map f = List.zipWith (· + ·) (a.map f) ((b.map f).map (y * ·)) := by
  refine List.ext_getElem (by simp [h1, h2]) fun i g1 g2 => ?_
  have hi : i < r.length := by simpa using g1
  have := h i
  rw [getElem!_pos r i hi, getElem!_pos a i (by omega), getElem!_pos b i (by omega)] at this
  simpa using this
theorem getD_scaled {a b : List K} (h : a.length = b.length) (y : K) (i : ℕ) :
    (List.zipWith (· + ·) a (b.map (y * ·))).getD i 0 = a.getD i 0 + y * b.getD i 0 := by
  by_cases c : i < a.length
  · simp [List.getD_eq_getElem?_getD, c, h ▸ c]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; simp

theorem _root_.Refine.SeedEngineFirm.scales : Scales := by
  intro W t ring count sum x a u v w h hr hc m hu hv ha
  rcases hr with rfl | rfl | rfl
  · obtain ⟨s, rfl, eu, ps⟩ := IsVec.bit hu.1 hu.2
    obtain ⟨y, rfl, ev, py⟩ := IsVec.bit hv.1 hv.2
    have hm := (degree_of h).1
    have b := hm.bounds
    unfold bundle.firm.add_scaled
    refine spec_bind (small_spec t h) fun e he => ?_
    have em := he.2.1
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, store.Data.words, uncurry_apply_pair]
    step as ⟨i, hi⟩
    have hi : i.val = (count + 63) / 64 := by
      rw [hi, em, Slice.len_val, Slice.length, deref_val, py.words, Nat.mul_div_cancel_left _ (by omega)]
    refine spec_bind (add_scaled_spec e s.slice y.deref i _ he (bits_down b.2.1 ha) (hi ▸ ps.words) (by rw [deref_val, hi]; exact py.words))
      fun r ⟨r1, r2⟩ => (spec_ok _).2 ?_
    rw [hi] at r1 r2
    rw [eu, ev]
    refine ⟨⟨rfl, Planes.of_lanes hm r1 (by simp [ps.length, py.length]) fun i hi => ?_⟩, nofun⟩
    rw [getD_scaled (ps.length.trans py.length.symm), ← ps.lane_getD hi, ← py.lane_getD hi, ← deref_val y]
    exact r2 i hi
  · obtain ⟨s, rfl, rfl, ls, rs⟩ := IsVec.residue hu.1 hu.2
    obtain ⟨y, rfl, rfl, ly, ry⟩ := IsVec.residue hv.1 hv.2
    simp only [bundle.firm.add_scaled, classEq_eq, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, store.Data.residues, uncurry_apply_pair]
    rw [show classAt .Residue = .Long from rfl, decide_eq_false (by simp)]
    refine spec_bind (field_scaled_spec s.slice y.deref a ha rs (by rwa [deref_val]) (by rw [deref_val, ly]; exact ls.ge))
      fun r ⟨r1, r2, r3⟩ => (spec_ok _).2 ⟨⟨rfl, r1.trans ls, r2, ?_⟩, nofun⟩
    rw [deref_val] at r3
    exact zip_scaled r1 (ly.trans ls.symm) r3
  · obtain ⟨s, rfl, rfl, ls, rs⟩ := IsVec.ten hu.1 hu.2
    obtain ⟨y, rfl, rfl, ly, ry⟩ := IsVec.ten hv.1 hv.2
    simp only [bundle.firm.add_scaled, classEq_eq, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, store.Data.residues, uncurry_apply_pair]
    rw [show classAt .Short = .Short from rfl, decide_eq_true rfl]
    refine spec_bind (field_scaledS_spec s.slice y.deref a ha rs (by rwa [deref_val]) (by rw [deref_val, ly]; exact ls.ge))
      fun r ⟨r1, r2, r3⟩ => (spec_ok _).2 ⟨⟨rfl, r1.trans ls, r2, ?_⟩, nofun⟩
    rw [deref_val] at r3
    exact zip_scaled r1 (ly.trans ls.symm) r3

end Refine.SeedEngineFirm.Proof.Vectors
