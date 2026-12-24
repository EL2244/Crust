import Refine.SeedEngine.Statement.Bundle
import Refine.SeedEngine.Proof.Rings.Send
import Refine.SeedEngine.Proof.Terms.Bridge
import Refine.SeedEngine.Proof.Plan.Sizes
/-! # The bundles modulo 2^n, from the words of the store to its vectors -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset Classical
open seed_engine.program hiding Ring Unit
namespace RingBundle
variable {P : Plan} {s : store.Store} {x : Mem} {r m n : ℕ}

theorem map_inverse {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {a : R} (h : IsUnit a) : φ (Ring.inverse a) = Ring.inverse (φ a) := by
  rw [← Ring.inverse_mul_cancel_left (φ a) (φ (Ring.inverse a)) (h.map φ), ← map_mul, Ring.mul_inverse_cancel a h, map_one, mul_one]
theorem map_getD {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (l : List R) (i : ℕ) : φ (l.getD i 0) = (l.map φ).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp
theorem planes_eq (hm : Degree m) (p : 1 ≤ n) (c : ℕ) (y : ℕ → GR m n) :
    Words.ringPlanes m n c y = ringPlanes m n ((List.range c).map fun i => embedL hm p (y i)) := by
  simp only [Words.ringPlanes, ringPlanes, List.map_map, Function.comp_def, embedL_eq, coordsZ_intoL hm p]
theorem planes_length (l : List (Lam n)) : (ringPlanes m n l).length = (m * l.length * n + 7) / 8 := by
  simp [ringPlanes, pack, List.length_flatMap]

/-- What a packed place modulo 2^n meets. -/
theorem packed_facts (h : Regular P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hp : PackedThere P x r) (p1 : 1 ≤ n) {t p : ℕ}
    (e : p ∈ Words.packedZ P n t (places P r)) : p < P.steps.val.length ∧ ∃ k : Usize, k.val = n ∧ (step P p).ring = .Z k ∧
      Sendable x.points (step P p) .none := by
  obtain ⟨a, b⟩ := List.mem_filter.1 e
  obtain ⟨b, c⟩ := of_decide_eq_true b
  have t := hp p a (by cases q : (step P p).packed <;> simp_all)
  refine ⟨((h.mem_places h1 h2).1 a).1, ?_⟩
  cases q : (step P p).ring <;> rw [q] at b <;> first | exact ⟨_, b, rfl, t⟩ | exact absurd b (by show 0 ≠ n; omega)
theorem sent_facts (h : Regular P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hp : PackedThere P x r) : ∀ a ∈ Words.sentZ P r, ∃ p < P.steps.val.length,
    ∃ n : Usize, a = (n.val, step P p) ∧ (step P p).ring = .Z n ∧ Sendable x.points (step P p) .none := fun a ha => by
  obtain ⟨b, hb, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨t, -, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨p, e, rfl⟩ := List.mem_map.1 ha
  obtain ⟨lt, k, ek, c, d⟩ := packed_facts h h1 h2 hp (Words.Rings.bundle_facts (roundOk h h1 h2) hb).1 e
  exact ⟨p, lt, k, by rw [ek], c, d⟩
theorem stars_eq (h : Regular P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) :
    packedStars P x r = (Words.sentZ P r).flatMap fun a => keptStar x.points a.2 := by
  rw [packedStars, ringBundles_eq h h1 h2, Words.sentZ, List.flatMap_assoc]
  refine List.flatMap_congr fun b hb => ?_
  obtain ⟨a, c, -⟩ := Words.Rings.bundle_facts (roundOk h h1 h2) hb
  simp only [List.flatMap_assoc, List.flatMap_map, packed_eq a (show b.1 < 2 ^ 32 by omega)]
theorem slot_eq (h : Regular P) (hs : Stands P s x) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hp : PackedThere P x r) (p1 : 1 ≤ n) (p2 : n ≤ 41) (t : ℕ) :
    (Words.slotRing P s.points.val r n t).map (embedL (degree_of h.terms).1 p1) = slotNumbers P x r n t := by
  rw [slotNumbers, packed_eq p1 (by omega), Words.slotRing, List.map_flatMap]
  refine List.flatMap_congr fun p e => ?_
  obtain ⟨lt, k, rfl, c, d⟩ := packed_facts h h1 h2 hp p1 e
  rw [Bridge.masked_ls h hs lt c d, List.map_map]
  exact List.map_congr_left fun i _ => embedL_eq (degree_of h.terms).1 p1 _

theorem map_slot {t : keys.Terms} (hm : Degree (degreeOf t)) (p : 1 ≤ n) (u : ℕ) : embedL hm p (slotG t n u) = slotZ t n u :=
  (embedL_eq hm p _).trans ((images_holds _ n hm p).2.2.1 t u rfl)
theorem map_point (hm : Degree m) (p : 1 ≤ n) (j : ℕ) : embedL hm p (pointG m n j) = pointZ m n j := embedL_digits hm p _
theorem map_indicator {t : keys.Terms} (h : Valid t) (hm : Degree (degreeOf t)) (p : 1 ≤ n) {u : ℕ} (hu : u < t.slots.val) (j : ℕ) :
    embedL hm p (indicator t.slots.val (slotG t n) u (pointG _ n j)) = indicator t.slots.val (slotZ t n) u (pointZ (degreeOf t) n j) := by
  rw [indicator, indicator, map_prod]
  refine prod_congr rfl fun v hv => ?_
  obtain ⟨ne, hv⟩ := mem_erase.1 hv
  have unit : IsUnit (slotG t n u - slotG t n v) := by
    rw [Words.Rings.slotG_eq, Words.Rings.slotG_eq]
    refine unit_inG hm (Words.Rings.slotNum_lt h hu) (Words.Rings.slotNum_lt h (mem_range.1 hv)) ?_
    unfold Words.Rings.slotNum
    split <;> split <;> omega
  rw [map_mul, map_inverse _ unit, map_sub, map_sub, map_point, map_slot, map_slot]
theorem point_eq (k : keys.Keys) (g : Common.Bytes) (h : Regular P) (hs : Stands P s x) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hp : PackedThere P x r)
    (ht : k.terms = P.terms) (p1 : 1 ≤ n) (p2 : n ≤ 41) (a c i : ℕ) :
    embedL (degree_of h.terms).1 p1 (Words.barePoint P s.points.val r k.me.val n c i + Words.coverRing P.terms k r g a n c i) =
      ringPointAt k P x r g n c a i := by
  rw [map_add, ringPointAt, Words.barePoint, Words.coverRing, coverRing, ht, map_sum, map_sum, deg]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    rw [map_mul, map_sum]
    exact congrArg₂ (· * ·) (map_indicator h.terms (degree_of h.terms).1 p1 (mem_range.1 hu) _) (sum_congr rfl fun d _ => by
      rw [map_mul, map_pow, ← slot_eq h hs h1 h2 hp p1 p2, ← map_getD, embedL_gen])
  · refine sum_congr rfl fun b _ => ?_
    rw [map_mul, coverWord, coverWord, map_mul, map_prod, map_prod]
    exact congrArg₂ (· * ·) (embedL_along (degree_of h.terms).1 p1 _) (congrArg₂ (· * ·)
      (prod_congr rfl fun u _ => (map_sub ..).trans (congrArg₂ (· - ·) (map_point (degree_of h.terms).1 p1 _) (map_slot (degree_of h.terms).1 p1 _)))
      (prod_congr rfl fun u _ => (map_sub ..).trans (congrArg₂ (· - ·) (map_point (degree_of h.terms).1 p1 _) (map_point (degree_of h.terms).1 p1 _))))
theorem bytes_eq (k : keys.Keys) (g : Common.Bytes) (h : Regular P) (hs : Stands P s x) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hp : PackedThere P x r)
    (ht : k.terms = P.terms) : Words.ringBytesOf k P s.points.val r g = ringBundleBytes k P x r g := by
  rw [ringBundleBytes, ringBundles_eq h h1 h2, Words.ringBytesOf]
  refine List.flatMap_congr fun ⟨⟨n, c⟩, i⟩ hb => ?_
  obtain ⟨a, b, -⟩ := Words.Rings.bundle_facts (roundOk h h1 h2) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hb))
  exact (planes_eq (degree_of h.terms).1 a c _).trans (congrArg _ (List.map_congr_left fun j _ => point_eq k g h hs h1 h2 hp ht a b _ c j))
theorem bytes_length (k : keys.Keys) (g : Common.Bytes) : (ringBundleBytes k P x r g).length = ringBundled P (ringBundles P r) := by
  rw [ringBundleBytes, List.length_flatMap, ringBundled]
  conv_rhs => rw [← List.zipIdx_map_fst 0 (ringBundles P r), List.map_map]
  exact congrArg _ (List.map_congr_left fun ⟨⟨n, c⟩, i⟩ _ => by simp [planes_length])

theorem send_rings_spec (W : Words64) (k : keys.Keys) (r : Usize) (g : Array U8 64#usize) (out : alloc.vec.Vec U8) (h : Regular P)
    (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hk : Keyed k) (ht : k.terms = P.terms) (hs : Stands P s x) (hp : PackedThere P x r.val)
    (ho : out.val.length < 2 ^ 58) (hl : s.stars.val.length < 2 ^ 58) :
    bundle.send_rings k P s r (some g) out ⦃ s' o => bytes o.val = bytes out.val ++ ringBundleBytes k P x r.val (bytes g.val) ∧
      Stands P s' { x with stars := x.stars ++ packedStars P x r.val } ⦄ := by
  have f := sent_facts h h1 h2 hp
  refine spec_mono (Words.Rings.sendsRings_holds W P k s r g out (roundOk h h1 h2) hk ht ho (by omega) fun a ha => ?_).2 ?_
  · obtain ⟨p, lt, n, rfl, c, d⟩ := f a ha
    exact Bridge.ringThere h hs lt c d
  · rintro ⟨s', o⟩ ⟨a, b⟩
    exact ⟨bytes_eq k _ h hs h1 h2 hp ht ▸ b, stars_eq h h1 h2 ▸ Bridge.stands_starred h hs f a⟩

end RingBundle
end Refine.SeedEngine.Batch.Proof
