import Refine.Frazil.Statement.Commit
import Refine.Frazil.Proof.Profile.Served
import Refine.Frazil.Proof.View.Base
import Refine.SeedEngine.Proof.Gr
/-! # The places that a holder sends -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

namespace Commit
variable {p : Profile} {a x j k : ℕ}
/-- The pieces under k whose panel holds j, and their places. -/
def piecesTo (p : Profile) (a x j k : ℕ) : List ℕ := (List.range k).filter fun k => (panel p a x k).testBit j
def placesTo (p : Profile) (a x j k : ℕ) : List ℕ := (piecesTo p a x j k).flatMap (placesOf p a)
theorem piecesTo_succ : piecesTo p a x j (k + 1) = piecesTo p a x j k ++ if (panel p a x k).testBit j then [k] else [] := by
  simp only [piecesTo, List.range_succ, List.filter_append, List.filter_singleton]
  cases (panel p a x k).testBit j <;> rfl
theorem placesTo_succ : placesTo p a x j (k + 1) = placesTo p a x j k ++ if (panel p a x k).testBit j then placesOf p a k else [] := by
  rw [placesTo, piecesTo_succ, List.flatMap_append]
  split <;> simp [placesTo]
theorem placesOf_length : (placesOf p a k).length = cut p (places a) (k + 1) - cut p (places a) k := by simp [placesOf]
theorem cut_succ (hp : Served p) (n k : ℕ) : cut p n k ≤ cut p n (k + 1) := (cut_le hp.toTabled n).2.2 _ _ (Nat.le_succ k)
theorem cut_top (hp : Served p) (n : ℕ) (h : k ≤ p.n.val) : cut p n k ≤ n := ((cut_le hp.toTabled n).2.2 _ _ h).trans (cut_le hp.toTabled n).2.1.le
theorem places_le (a : ℕ) : places a ≤ 1536 := by unfold places; split <;> omega
theorem placesTo_below (hp : Served p) : (placesTo p a x j k).length ≤ cut p (places a) k ∧ ∀ i ∈ placesTo p a x j k, i < cut p (places a) k := by
  induction k with
  | zero => simp [placesTo, piecesTo]
  | succ k ih =>
    have := cut_succ hp (places a) k
    rw [placesTo_succ]
    split
    · refine ⟨by rw [List.length_append, placesOf_length]; omega, fun i hi => (List.mem_append.1 hi).elim (fun h => (ih.2 i h).trans_le this) fun h => ?_⟩
      have := List.mem_range'_1.1 h
      omega
    · rw [List.append_nil]
      exact ⟨ih.1.trans this, fun i hi => (ih.2 i hi).trans_le this⟩
theorem placesTo_mono {k' : ℕ} (h : k ≤ k') : (placesTo p a x j k).length ≤ (placesTo p a x j k').length :=
  monotone_nat_of_le_succ (f := fun k => (placesTo p a x j k).length) (fun k => by rw [placesTo_succ, List.length_append]; omega) h
theorem sent_eq : sentPlaces p a x j = placesTo p a x j p.n.val := rfl
theorem sent_le (hp : Served p) : (sentPlaces p a x j).length ≤ places a := (placesTo_below hp).1.trans (cut_top hp _ le_rfl)

/-- The test of a bit of a set. -/
theorem bit_test {U y : U32} {j : ℕ} (h : y.val = U.val >>> j) : (y &&& 1#u32 = 1#u32) ↔ U.val.testBit j := by
  rw [UScalar.eq_equiv, UScalar.val_and, h]
  show U.val >>> j &&& 1 = 1 ↔ _
  rw [Gr.bit_val]
  cases U.val.testBit j <;> simp

theorem places_spec (p : Profile) (a x j : Usize) (W : Words64) (hp : Served p) (ha : a.val < 2) (hx : x.val < 2 ^ 32) (hj : j.val < 32) :
    commit.places p a x j ⦃ r => r.val = (sentPlaces p a.val x.val j.val).length ⦄ := by
  have big := View.most W
  have := hp.sizes
  unfold commit.places commit.places_loop
  refine index_loop _ (fun k (s : Usize) => s.val = (placesTo p a.val x.val j.val k).length) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' s hk e hs
    simp only [commit.places_loop.body, e, bind_tc_ok]
    step with panel_all W a x k hp ha (by omega) (by omega) as ⟨U, hU⟩
    step as ⟨y, hy⟩
    simp only [lift, bind_tc_ok, bit_test hy, hU]
    have l := (placesTo_below (a := a.val) (x := x.val) (j := j.val) (k := k.val) hp).1
    have c := cut_succ hp (places a.val) k.val
    have t := cut_top hp (places a.val) (show k.val + 1 ≤ p.n.val by omega)
    have := places_le a.val
    split
    · step with piece_on a k hp.toTabled ha (by omega) as ⟨u, v, hu, hv⟩
      step as ⟨d, hd⟩
      step as ⟨s', hs'⟩
      refine ⟨s', rfl, ?_⟩
      rw [placesTo_succ, if_pos ‹_›, List.length_append, placesOf_length]; omega
    · refine (spec_ok _).2 ⟨s, rfl, ?_⟩
      rw [placesTo_succ, if_neg ‹_›, List.append_nil, hs]
  · intro it it' s e hs
    simp only [commit.places_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨s, rfl, hs⟩
end Commit
open Commit

theorem commitBytes_lt {p : Profile} (hp : Served p) (a j : ℕ) : commitBytes p a j < 2 ^ 13 := by
  have h0 : _ ≤ 1280 := sent_le (a := 0) (x := a) (j := j) hp
  have h1 : _ ≤ 1536 := sent_le (a := 1) (x := a) (j := j) hp
  have := Nat.mul_le_mul h1 hp.digits_le.2.1
  unfold commitBytes wideBytes
  split <;> omega
theorem sent_bytes_on (p : Profile) (a j : Usize) (W : Words64) (hp : Served p) (ha : a.val < 2 ^ 32) (hj : j.val < 32) :
    commit.sent_bytes p a j ⦃ r => r.val = commitBytes p a.val j.val ⦄ := by
  have h0 : _ ≤ 1280 := sent_le (a := 0) (x := a.val) (j := j.val) hp
  have h1 : _ ≤ 1536 := sent_le (a := 1) (x := a.val) (j := j.val) hp
  have := commitBytes_lt hp a.val j.val
  have d := hp.digits_le
  have big := View.most W
  unfold commit.sent_bytes
  rw [pulls_cut, bind_tc_ok]
  split <;> refine spec_bind (Commit.places_spec p 0#usize a j W hp (by simp) ha hj) fun c hc => ?_ <;>
    replace hc : c.val = (sentPlaces p 0 a.val j.val).length := hc
  · refine spec_bind (Commit.places_spec p 1#usize a j W hp (by simp) ha hj) fun c' hc' => ?_
    have hc' : c'.val = (sentPlaces p 1 a.val j.val).length := hc'
    refine spec_bind (bytes_spec W c' p.digits (by omega) (by omega)) fun b' hb' => ?_
    have e : c.val + b'.val = commitBytes p a.val j.val := by rw [hb', hc, hc', commitBytes, wideBytes, if_pos (of_decide_eq_true ‹_›)]
    step as ⟨r, hr⟩
    rw [hr, e]
  refine spec_bind (bytes_spec W c 23#usize (by omega) (by simp)) fun b hb => ?_
  refine spec_bind (Commit.places_spec p 1#usize a j W hp (by simp) ha hj) fun c' hc' => ?_
  have hc' : c'.val = (sentPlaces p 1 a.val j.val).length := hc'
  refine spec_bind (bytes_spec W c' p.digits (by omega) (by omega)) fun b' hb' => ?_
  have e : b.val + b'.val = commitBytes p a.val j.val := by
    rw [hb, hb', hc, hc', commitBytes, wideBytes, if_neg (by simpa using ‹¬ decide (Pulls p 3) = true›)]; rfl
  step as ⟨r, hr⟩
  rw [hr, e]
@[step] theorem sent_bytes_spec (p : Profile) (a j : Usize) (W : Words64) (hp : Listed p) (ha : a.val < 2 ^ 32) (hj : j.val < 32) :
    commit.sent_bytes p a j ⦃ r => r.val = commitBytes p a.val j.val ⦄ := sent_bytes_on p a j W hp.served ha hj

end Refine.Frazil.Proof
