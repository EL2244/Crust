import Refine.SeedEngine.Proof.Relay.Base
import Refine.SeedEngine.Proof.Relay.WideSums
import Refine.SeedEngine.Proof.Rings
import Refine.SeedEngine.Proof.ImageWeights
/-! # The coordinator: bundles modulo 2^n, from words to vectors -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)
variable {P : Plan} {r : ℕ}

theorem falling_at {L : List (ℕ × ℕ)} (h : L.Pairwise fun a b => b.1 < a.1) {t : ℕ} (ht : t < L.length) :
    L.filter (L[t].1 < ·.1) = L.take t ∧ L.filter (·.1 = L[t].1) = [L[t]] := by
  have e : L = L.take t ++ L[t] :: L.drop (t + 1) := by simp
  generalize L[t] = x at e
  generalize L.take t = a at e
  generalize L.drop (t + 1) = b at e
  subst e
  obtain ⟨-, hb, ha⟩ := List.pairwise_append.1 h
  have hb := (List.pairwise_cons.1 hb).1
  have ha := fun y hy => ha y hy x (by simp)
  constructor
  · rw [List.filter_append, List.filter_eq_self.2 fun y hy => by simpa using ha y hy, List.filter_cons_of_neg (by simp),
      List.filter_eq_nil_iff.2 fun y hy => by have := hb y hy; simp; omega, List.append_nil]
  · rw [List.filter_append, List.filter_eq_nil_iff.2 fun y hy => by have := ha y hy; simp; omega, List.filter_cons_of_pos (by simp),
      List.filter_eq_nil_iff.2 fun y hy => by have := hb y hy; simp; omega, List.nil_append]
theorem once {α β : Type} {l : List α} (nd : l.Nodup) {x : α} (hx : x ∈ l) {g : α → List β} (hg : ∀ y ∈ l, y ≠ x → g y = []) :
    l.flatMap g = g x := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  have := (List.nodup_cons.1 (List.nodup_middle.1 nd)).1
  have z (c : List α) (hc : ∀ y ∈ c, y ∈ a ++ b) : c.flatMap g = [] :=
    List.flatMap_eq_nil_iff.2 fun y hy => hg y (by have := hc y hy; simp at this ⊢; tauto) fun e => this (e ▸ hc y hy)
  rw [List.flatMap_append, List.flatMap_cons, z a (by simp +contextual), z b (by simp +contextual)]
  simp
theorem bundles_fall : (ringBundles P r).Pairwise fun a b => b.1 < a.1 := by
  rw [ringBundles, List.pairwise_map]
  exact (List.pairwise_reverse.2 List.pairwise_lt_range).filter _
theorem mem_bundles {b : ℕ × ℕ} : b ∈ ringBundles P r ↔ b.1 < 42 ∧ 0 < bundle P r (zRing b.1) ∧ b.2 = ringPoints P r b.1 := by
  simp only [ringBundles, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq, ringPoints]
  exact ⟨by rintro ⟨n, ⟨a, c⟩, rfl⟩; exact ⟨a, c, rfl⟩, fun ⟨a, c, d⟩ => ⟨b.1, ⟨a, c⟩, Prod.ext rfl d.symm⟩⟩
theorem piece_at {t : ℕ} (ht : t < (ringBundles P r).length) (b : Bytes) : ringPiece P r (ringBundles P r)[t].1 b =
    piece b (bundledFirst P r + Words.ringLen (deg P) ((ringBundles P r).take t))
      ((deg P * (ringBundles P r)[t].2 * (ringBundles P r)[t].1 + 7) / 8) := by
  obtain ⟨e1, e2⟩ := falling_at bundles_fall ht
  rw [ringPiece, e1, e2]; simp [ringBundled, Words.ringLen]
section
variable (h : Framed P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include h h1 h2
theorem fit_iff {M : List Bytes} (hM : M.length = P.terms.n.val) : Words.RingsFit P r M (bundledFirst P r) ↔ ∀ b ∈ M, RingsFit P r b := by
  rw [Words.RingsFit, ← ringBundles_eq h h1 h2]
  constructor
  · intro d b hb a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
    have := d (_, t) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem ht)) j (hM ▸ hj)
    rwa [piece_at ht, ← getElem!_pos M j hj]
  · rintro d ⟨a, t⟩ ha j hj
    obtain ⟨ht, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 ha)
    dsimp only at ht e ⊢
    have := d _ (List.getElem_mem (hM ▸ hj)) _ (List.getElem_mem ht)
    rwa [piece_at ht, ← getElem!_pos M j (hM ▸ hj), e] at this
/-- A packed place modulo 2^n has its bundle. -/
theorem has_bundle {i : ℕ} (hi : i < (places P r).length) {k n : Usize} (hk : (step P (places P r)[i]!).packed = some k)
    (hn : (step P (places P r)[i]!).ring = .Z n) : (1 ≤ n.val ∧ n.val ≤ 41) ∧ (n.val, ringPoints P r n.val) ∈ ringBundles P r := by
  have mem : (places P r)[i]! ∈ places P r := by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem hi
  have lt := ((h.mem_places h1 h2).1 mem).1
  have hs := h.sized lt
  have nb := RingOk.bits (.inl (hn ▸ hs.ring))
  refine ⟨nb, mem_bundles.2 ⟨by omega, ?_, rfl⟩⟩
  have a := lanesIn_mono (P := P) (.Z n) k.val (List.singleton_sublist.2 mem)
  have b := lanesIn_append (P := P) (.Z n) k.val [] (places P r)[i]!
  rw [if_pos ⟨hn, by rw [hk]; rfl⟩, List.nil_append] at b
  have c := Framed.lanes_le (P := P) (r := r) (ring := .Z n) (by simp) (h.packed lt hk).2.1
  have := hs.pos
  rw [zRing_self n (by omega)]
  omega
end
variable (h : Regular P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include h h1 h2
theorem slots_of_bundle (hb : ringBundles P r ≠ []) : members (preparers P) = Finset.range P.terms.n.val := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hb
  have : 1 < P.terms.slots.val := by
    by_contra d
    have := (mem_bundles.1 hb).2.1
    rw [h.bundle_one h1 h2 (by have := h.slots_bounds; omega)] at this
    omega
  have := h.n_le
  rw [h.parties.2.2.2 ‹_› h.kind.1]
  ext j
  simp [mem_members]; omega
theorem onSlot_eq {M : List Bytes} (hM : M.length = P.terms.n.val) (hf : ∀ b ∈ M, RingsFit P r b) {t : ℕ} (ht : t < (ringBundles P r).length)
    {n c : ℕ} (et : (ringBundles P r)[t] = (n, c)) (p : 1 ≤ n) (s i : ℕ) :
    intoL (degreeOf P.terms) n (Words.onSlotG P M (bundledFirst P r + Words.ringLen (degreeOf P.terms) ((ringBundles P r).take t)) n c s i) =
      onSlotZ P r M n s i := by
  have ec : c = ringPoints P r n := (mem_bundles.1 (et ▸ List.getElem_mem ht)).2.2
  have d := degree_of h.terms
  have sl := h.slots_bounds
  rw [← embedL_eq d.1 p, Words.onSlotG, map_sum, onSlotZ, slots_of_bundle h h1 h2 (List.ne_nil_of_length_pos (by omega))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have fit := hf _ (List.getElem_mem (hM ▸ hj)) _ (List.getElem_mem ht)
  rw [← getElem!_pos M j (hM ▸ hj), et] at fit
  rw [map_mul, embedL_weight d.1 p (k := P.terms.n.val) (by have := d.2; omega) h.preparers_lt hj, embedL_slot p d.1,
    Words.planesAt, embedL_along, ringPoint, ← ec, Words.ringValues]
  have e := piece_at ht M[j]!
  rw [et] at e
  dsimp only at e fit
  unfold deg at e fit ⊢
  rw [← e]
  unfold unpack at fit ⊢
  split at fit
  · rw [if_pos ‹_›]; rfl
  · cases fit
theorem reply_eq {M : List Bytes} (hM : ringBundles P r ≠ [] → M.length = P.terms.n.val) (hf : ringBundles P r = [] ∨ ∀ b ∈ M, RingsFit P r b)
    {i : ℕ} (hi : i < (places P r).length) : Words.ringReply P r M (bundledFirst P r) i =
      let s := step P (places P r)[i]!
      if s.packed.isSome ∧ ∃ n, s.ring = .Z n then encode (deg P) s.ring (unpacked P r M i) else [] := by
  rw [Words.ringReply, ← ringBundles_eq h h1 h2]
  dsimp only
  split
  · rename_i c
    obtain ⟨c, n, hn⟩ := c
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 c
    obtain ⟨nb, mem⟩ := has_bundle h h1 h2 hi hk hn
    have ne := List.ne_nil_of_mem mem
    obtain ⟨t, ht, et⟩ := List.getElem_of_mem mem
    have lt := ((h.mem_places h1 h2).1 (show (places P r)[i]! ∈ places P r by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem hi)).1
    have slot := (h.packed lt hk).1
    have on := onSlot_eq h h1 h2 (hM ne) (hf.resolve_left ne) ht et nb.1
    have sole : ∀ b ∈ (ringBundles P r).zipIdx, b.1.1 = n.val → b = ((n.val, ringPoints P r n.val), t) := by
      rintro ⟨a, u⟩ hb e
      obtain ⟨hu, ea⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hb)
      dsimp only at hu ea e
      subst ea
      have f := List.pairwise_iff_getElem.1 (bundles_fall (P := P) (r := r))
      obtain rfl : u = t := by
        rcases lt_trichotomy u t with c | c | c
        · have := f u t hu ht c; rw [et] at this; dsimp only at this; omega
        · exact c
        · have := f t u ht hu c; rw [et] at this; dsimp only at this; omega
      rw [et]
    rw [once (List.Nodup.of_map Prod.snd (by rw [List.zipIdx_map_snd]; exact List.nodup_range'))
      (x := ((n.val, ringPoints P r n.val), t)) (List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem ht, et]))
      fun y hy ne => by simp only [hk, hn, Option.elim, Words.bitsIn]; exact if_neg fun e => ne (sole y hy e.symm)]
    simp only [hk, hn, Option.elim, Words.bitsIn, if_true, unpacked, reduceCtorEq, if_false, encode_numbers h.degree n nb.1, List.map_map]
    rw [Words.lanesZ, ← packed_eq nb.1 (by omega), zRing_self n (by omega), ← slot]
    refine congrArg _ (List.map_congr_left fun l _ => ?_)
    rw [Function.comp, ← on, deg, coordsZ_intoL (degree_of h.terms).1 nb.1, Words.laneOn]
    refine (Nat.mod_eq_of_lt ?_).symm
    have s := (coordsOn_spec (monic_G h.degree n.val) (degree_G h.degree nb.1)
      (Words.onSlotG P M (bundledFirst P r + Words.ringLen (deg P) ((ringBundles P r).take t)) n.val (ringPoints P r n.val) k.val
        (l % ringPoints P r n.val))).2.1
    rw [List.getElem!_eq_getElem?_getD]
    rcases e : (coordsG _ _ _)[l / ringPoints P r n.val]? with _ | x
    · exact Nat.two_pow_pos _
    · exact s x (List.mem_of_getElem? e)
  · rename_i c
    refine List.flatMap_eq_nil_iff.2 fun b hb => ?_
    rcases hk : (step P (places P r)[i]!).packed with _ | k
    · rfl
    refine if_neg fun e => c ⟨by rw [hk]; rfl, ?_⟩
    have hb := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hb)
    rw [ringBundles_eq h h1 h2, Words.ringBundles] at hb
    obtain ⟨n, hn, en⟩ := List.mem_map.1 hb
    have := (List.mem_range'_1.1 (List.mem_reverse.1 (List.mem_of_mem_filter hn))).1
    rw [← en] at e
    revert e
    cases (step P (places P r)[i]!).ring <;> simp [Words.bitsIn] <;> omega
omit h1 h2 in
theorem open_rings_spec (W : Words64) (r : Usize) (m : Messages) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (a : Usize) (out : Messages)
    (ha : a.val = bundledFirst P r.val) (lo : out.val.length = (places P r.val).length) (hb : ∀ b ∈ out.val, b.val.length < 2 ^ 58)
    (hm : ringBundles P r.val ≠ [] → m.val.length = P.terms.n.val ∧ ∀ b ∈ m.val, bundled P r.val ≤ b.val.length) :
    bundle.open_rings P r m a out ⦃ e out' => if ringBundles P r.val = [] ∨ ∀ b ∈ owned m.val, RingsFit P r.val b then
      e = .Ok () ∧ owned out'.val = (owned out.val).mapIdx fun i b =>
        let s := step P (places P r.val)[i]!
        b ++ if s.packed.isSome ∧ ∃ n, s.ring = .Z n then encode (deg P) s.ring (unpacked P r.val (owned m.val) i) else []
      else e = .Err .Malformed ⦄ := by
  have eq := ringBundles_eq h h1 h2
  refine spec_mono (Words.opensRings_holds W P r a m out (roundOk h h1 h2) lo hb fun ne => ?_) ?_
  · obtain ⟨l, b⟩ := hm (eq ▸ ne)
    refine ⟨l.ge, fun j hj => ?_⟩
    rw [owned_at (l ▸ hj), bytes_length, ha, ← eq]
    exact b _ (List.getElem_mem _)
  · rintro ⟨e, out'⟩ q
    have iff : Words.RingsFit P r.val (owned m.val) a.val ↔ ringBundles P r.val = [] ∨ ∀ b ∈ owned m.val, RingsFit P r.val b := by
      by_cases c : ringBundles P r.val = []
      · simp [Words.RingsFit, ← eq, c]
      · rw [ha, fit_iff h h1 h2 (by simpa using (hm c).1)]; simp [c]
    simp only [uncurry'_pair] at q ⊢
    split
    · rename_i c
      rw [if_pos (iff.2 c)] at q
      refine ⟨q.1, q.2.trans (List.ext_getElem (by simp) fun i g1 g2 => ?_)⟩
      simp only [List.getElem_mapIdx]
      have hi : i < (places P r.val).length := by rw [List.length_mapIdx, owned_length, lo] at g1; exact g1
      have := reply_eq h h1 h2 (M := owned m.val) (fun ne => (owned_length _).trans (hm ne).1) c hi
      dsimp only at this
      exact congrArg (_ ++ ·) ((congrArg (Words.ringReply P r.val (owned m.val) · i) ha).trans this)
    · rename_i c
      rwa [if_neg (iff.not.2 c)] at q

end Refine.SeedEngine.Batch.Proof.Relay
