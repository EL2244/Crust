import Refine.Glaze.Witness.World
/-! # Pair keys that are apart -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

namespace Witness
/-- The key of the pair of i and j has 32 bytes i + j + 1. -/
def pairOf (i j : ℕ) : Bytes := .replicate 32 (Fin.ofNat 256 (i + j + 1))
def spread (i n : ℕ) (h : n ≤ 25) : Vec (Std.Array U8 32#usize) :=
  .from ((List.range n).map fun j => .repeat _ (.ofNatCore ((i + j + 1) % 256) (Nat.mod_lt _ (by decide)))) (by have := big; simp; omega)
theorem spread_strs (i n h) : strs (spread i n h).val = (List.range n).map (pairOf i) := by
  simp only [spread, alloc.vec.Vec.from_val, strs, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, Std.Array.repeat_val, bytes, List.map_replicate, pairOf]
  exact congrArg (List.replicate 32) (Fin.ext (by simp [byte]))
theorem pairOf_comm (i j) : pairOf i j = pairOf j i := by rw [pairOf, pairOf, Nat.add_comm i j]
theorem pairOf_head (i j) : (pairOf i j)[0]! = Fin.ofNat 256 (i + j + 1) := rfl
theorem spread_apart {i t n : ℕ} (hi : i < 25) (hn : n ≤ 25) :
    let x := others ((List.range n).map (pairOf i)) (List.range t) i; .replicate 32 0 ∉ x ∧ x.Nodup := by
  have get {j} (hj : j < n) : ((List.range n).map (pairOf i))[j]! = pairOf i j := by
    rw [getElem!_pos _ _ (by simpa using hj)]; simp
  simp only [others, List.length_map, List.length_range]
  refine ⟨fun m => ?_, (List.nodup_range.filter _).map_on fun a ha b hb e => ?_⟩
  · obtain ⟨j, hj, e⟩ := List.mem_map.1 m
    have lt : j < n := (of_decide_eq_true (List.mem_filter.1 hj).2).2
    have := congrArg (fun x : Bytes => (x[0]!).val) ((get lt).symm.trans e)
    simp only [pairOf_head, Fin.val_ofNat] at this
    change _ = 0 at this
    omega
  · have la : a < n := (of_decide_eq_true (List.mem_filter.1 ha).2).2
    have lb : b < n := (of_decide_eq_true (List.mem_filter.1 hb).2).2
    have := congrArg (fun x : Bytes => (x[0]!).val) ((get la).symm.trans (e.trans (get lb)))
    simp only [pairOf_head, Fin.val_ofNat] at this
    omega
/-- The key K as party i holds it, with pair keys that are apart. -/
def moved (K : session.Key) (i : Usize) (n : ℕ) (h : n ≤ 25) : session.Key := { K with id := i, pairs := spread i.val n h }
theorem moved_pairs (K i n h) : (keyOf (moved K i n h)).pairs = (List.range n).map (pairOf i.val) := spread_strs _ _ h
theorem moved_fits {O Γ K i h} (f : (keyOf K).Fits O Γ) : (keyOf (moved K i Γ.n h)).Fits O Γ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8⟩ := f
  exact ⟨a1, a2, a3, a4, a5, a6, by rw [moved_pairs]; simp, a8⟩
theorem moved_sound {Γ : Setting} {K i n h t} (hi : i.val < 25) (hs : (keyOf K).set = List.range t) (sc : (keyOf K).scale = Γ.scale) :
    (keyOf (moved K i n h)).Sound Γ := by
  refine ⟨sc, decide_eq_true ?_⟩
  have := spread_apart (t := t) hi h
  rwa [← spread_strs _ _ h, ← hs] at this
theorem scale_one {g : session.Group} (h : g.row.n.val ≤ g.row.t.val) : (setting g).scale = 1 := by
  simp only [setting, Nat.sub_eq_zero_of_le h]; rfl
theorem World.few {r L g A K} (w : World r L g A K) : (setting g).n ≤ 25 ∧ 5 ≤ g.row.t.val :=
  let S := (@Made.sized zeros _ _ _ w.made).2.signers; ⟨S.2.2.2, S.1⟩
theorem own_moved (g A L K Z i n h) : own g A L (moved K i n h) Z = own g A L K Z := by simp only [own, moved]
/-- At T = N the key, moved to party 0, is sound. -/
theorem World.sound {r L g A K} (w : World r L g A K) (h : r.n.val ≤ r.t.val) :
    ∃ K', World r L g A K' ∧ (keyOf K').Sound (setting g) ∧ K' = moved K 0#usize (setting g).n w.few.1 := by
  refine ⟨moved K 0#usize (setting g).n w.few.1, ⟨w.row, w.made, w.ok, w.inside, ?_, ⟨rfl, w.party.2⟩, w.one, w.same⟩,
    moved_sound (by decide) w.party.2 (w.one.trans (scale_one (w.row.1 ▸ h)).symm), rfl⟩
  rw [own_moved]
  exact moved_fits w.fits
end Witness
end Refine.Glaze
