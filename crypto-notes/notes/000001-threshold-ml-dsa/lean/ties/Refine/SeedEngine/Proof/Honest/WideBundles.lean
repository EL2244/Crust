import Refine.SeedEngine.Proof.Honest.WideTerms
import Refine.SeedEngine.Proof.Honest.BundlesCurve
import Refine.SeedEngine.Proof.Honest.BundlesBytes
import Refine.SeedEngine.Proof.Relay.OpenRings
import Refine.SeedEngine.Proof.Bundle.Rings
/-! # Bundles modulo 2^n open to the values -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Wide
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)
variable {m n : ℕ}

theorem coords_facts (hm : Degree m) (p : 1 ≤ n) {y : Lam n} (h : Img m n y) :
    (∀ d : ℕ, (coordsZ m n y)[d]! < 2 ^ n) ∧ along (zetaL m n) m ((coordsZ m n y)[·]!) = y := by
  obtain ⟨g, rfl⟩ := (img_iff hm p).1 h
  have s := coordsOn_spec (monic_G hm n) (degree_G hm p) g
  rw [embedL_eq, coordsZ_intoL hm p]
  refine ⟨fun d => ?_, rfl⟩
  rw [List.getElem!_eq_getElem?_getD]
  rcases e : (coordsG m n g)[d]? with _ | x
  · exact Nat.two_pow_pos _
  · exact s.2.1 x (List.mem_of_getElem? e)
/-- The planes of points read back as these points. -/
theorem planes_back (hm : Degree m) (p : 1 ≤ n) {c : ℕ} {y : ℕ → Lam n} (h : ∀ i < c, Img m n (y i)) :
    (unpack n (m * c) (ringPlanes m n ((List.range c).map y))).isSome ∧ ∀ i < c, ringPoint m n c (ringPlanes m n ((List.range c).map y)) i = y i := by
  generalize hL : ((List.range m).flatMap fun d => ((List.range c).map y).map fun y => (coordsZ m n y)[d]!) = L
  have len : L.length = m * c := by simp [← hL, List.length_flatMap]
  have lt : ∀ a ∈ L, a < 2 ^ n := fun a ha => by
    simp only [← hL, List.mem_flatMap, List.mem_map, List.mem_range] at ha
    obtain ⟨d, -, _, ⟨i, hi, rfl⟩, rfl⟩ := ha
    exact (coords_facts hm p (h i hi)).1 d
  have u := Codes.unpack_pack lt
  rw [ringPlanes, hL, ← len, u]
  refine ⟨rfl, fun i hi => ?_⟩
  have e : split n L.length (number (pack n L)) = L := by
    unfold unpack at u
    split at u
    exacts [Option.some.inj u, nomatch u]
  rw [ringPoint, ← len, e, ← (coords_facts hm p (h i hi)).2]
  refine along_congr _ fun d hd => congrArg _ ?_
  have k := Codes.chunk_flatten (n := c) (L := (List.range m).map fun d => ((List.range c).map y).map fun y => (coordsZ m n y)[d]!)
    (by simp) (i := d) (by simpa using hd)
  have := congrArg (·[i]!) k
  rw [← List.flatMap_def, hL] at this
  simpa [hi, Nat.mul_comm c d, List.getElem!_eq_getElem?_getD, List.getElem?_take] using this
theorem piece_flat {α : Type} {l : List α} {g : α × ℕ → Bytes} {t : ℕ} (ht : t < l.length) (a b : Bytes) :
    piece (a ++ l.zipIdx.flatMap g ++ b) (a.length + ((l.zipIdx.take t).map fun x => (g x).length).sum) (g (l[t], t)).length = g (l[t], t) := by
  have e : l.zipIdx = l.zipIdx.take t ++ (l[t], t) :: l.zipIdx.drop (t + 1) := by
    conv_lhs => rw [← List.take_append_drop t l.zipIdx, List.drop_eq_getElem_cons (by simpa using ht)]
    simp
  rw [← List.length_flatMap]
  generalize l.zipIdx.take t = u at e
  rw [e, List.flatMap_append, List.flatMap_cons, piece, ← List.length_append, ← List.append_assoc, List.append_assoc (a ++ _), List.drop_left,
    List.append_assoc, List.take_left]

theorem bundlesWide_holds : BundlesWide := by
  intro P setup seed k r g x M z h A h1 h2 hM msg hs
  have d := degree_of h.terms
  have hm := h.degree
  have hk : ∀ j < P.terms.n.val, Fit (k j) ∧ (k j).terms = P.terms ∧ (k j).me.val = j :=
    fun j hj => ⟨(A.fit j hj).1, (A.fit j hj).2.1, (A.fit j hj).2.2.1⟩
  obtain ⟨cover, hc⟩ := A.covers
  have tape (j) (hj : j < P.terms.n.val) (b) (hb : b < (k j).crews.val.length) : coverTape (k j) b "seed-engine/cover-ring" r g =
      prf (cover (nats (k j).crews.val)[b]!) "seed-engine/cover-ring" (setup ++ le 4 (nats (k j).crews.val)[b]! ++ le 1 r ++ g) := by
    rw [← nats_length] at hb
    rw [coverTape, hc j hj, (A.fit j hj).2.2.2, getElem!_pos (List.map cover _) b (by rwa [List.length_map])]
    rw [List.getElem_map, getElem!_pos _ b hb]
  have place {n s p} (n41 : n < 42) (hp : p ∈ packedIn P (zRing n) s (places P r)) : (∀ j < P.terms.n.val,
      (masked (x j).points (step P p) .none).Points (deg P) n) ∧ (readZ P n).Shares (step P p).count.val s (preparers P) (2 * P.terms.f.val)
        (fun j => masked (x j).points (step P p) .none) (z p ·) := by
    obtain ⟨a, b⟩ := List.mem_filter.1 hp
    obtain ⟨e, b'⟩ := of_decide_eq_true b
    obtain ⟨c, u, rfl⟩ := Option.map_eq_some_iff.1 b'
    have := hs p a (by simp [u]) _ e
    rwa [(zRing_val (by omega)).1 rfl, ← (h.packed ((h.mem_places h1 h2).1 a).1 u).1] at this
  have one {t} (ht : t < (ringBundles P r).length) {n c} (et : (ringBundles P r)[t] = (n, c)) {j} (hj : j < P.terms.n.val) : 1 ≤ n ∧ n < 42 ∧
      ringPiece P r n M[j]! = ringPlanes (deg P) n ((List.range c).map (ringPointAt (k j) P (x j) r g n c
        (ringBundled P ((ringBundles P r).take t)))) ∧ ∀ i, Img (deg P) n (ringPointAt (k j) P (x j) r g n c
          (ringBundled P ((ringBundles P r).take t)) i) := by
    have mem : (n, c) ∈ ringBundles P r := et ▸ List.getElem_mem ht
    have n41 : n < 42 := (Relay.mem_bundles.1 mem).1
    have p : 1 ≤ n := by
      rw [ringBundles_eq h h1 h2, Words.ringBundles] at mem
      obtain ⟨a, ha, e⟩ := List.mem_map.1 mem
      cases e
      exact (List.mem_range'_1.1 (List.mem_reverse.1 (List.mem_of_mem_filter ha))).1
    refine ⟨p, n41, ?_, fun i => (img_iff hm p).2 ?_⟩
    · obtain ⟨a, b, la, e⟩ := msg j hj
      have := Relay.piece_at ht M[j]!
      rw [et] at this
      rw [this, e, ringBundleBytes]
      have f := piece_flat (g := fun ((n, c), i) => ringPlanes (deg P) n ((List.range c).map
        (ringPointAt (k j) P (x j) r g n c (ringBundled P ((ringBundles P r).take i))))) ht a b
      rw [et] at f
      convert f using 2
      · rw [la, Words.ringLen]
        congr 2
        conv_lhs => rw [← List.zipIdx_map_fst 0 (ringBundles P r), ← List.map_take, List.map_map]
        exact List.map_congr_left fun ⟨⟨n, c⟩, i⟩ _ => by simp [RingBundle.planes_length]
      · simp [RingBundle.planes_length]
    · obtain ⟨-, e1, e2⟩ := hk j hj
      have pt (u) : pointZ (deg P) n u ∈ (embedL hm p).range := img_digits hm p _
      have sl (u) : slotZ P.terms n u ∈ (embedL hm p).range := ⟨_, embedL_slot p hm u⟩
      simp only [ringPointAt, coverRing, e1]
      refine add_mem (sum_mem fun s hs => mul_mem (prod_mem fun u hu => mul_mem (sub_mem (pt _) (sl _)) ?_)
        (sum_mem fun b _ => mul_mem (pow_mem (RingHom.mem_range.2 ⟨_, embedL_gen hm p⟩) _) ?_))
        (sum_mem fun b _ => mul_mem ((img_iff hm p).1 ⟨_, rfl⟩) (mul_mem (prod_mem fun u _ => sub_mem (pt _) (sl _))
          (prod_mem fun u _ => sub_mem (pt _) (pt _))))
      · rw [← embedL_slot p hm, ← embedL_slot p hm, ← map_sub]
        have e (s) : slotG P.terms n s = inG _ n (if s = 0 then 0 else P.terms.n.val + s) := by unfold slotG; split <;> simp [inG]
        have := mem_range.1 hs
        have := mem_range.1 (mem_of_mem_erase hu)
        have := ne_of_mem_erase hu
        have := h.terms.1
        have := h.terms.2.1
        rw [e, e]
        exact img_inverse hm p (unit_inG d.1 (by split <;> omega) (by split <;> omega) (by split <;> split <;> omega))
      · rw [List.getD_eq_getElem?_getD]
        rcases e : (slotNumbers P (x j) r n s)[b * c + i]? with _ | y
        · exact zero_mem _
        · obtain ⟨q, hq, hy⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
          exact (img_iff hm p).1 ((place n41 hq).1 j hj y hy)
  refine ⟨fun b hb a ha => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨t, ht, et⟩ := List.getElem_of_mem ha
    obtain ⟨p, -, e, img⟩ := one ht (n := a.1) (c := a.2) et (hM ▸ hj)
    rw [← getElem!_pos M j hj, e]
    exact (planes_back hm p fun i _ => img i).1
  intro i hi s hp n e
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨nb, mem⟩ := Relay.has_bundle h h1 h2 hi hu e
  obtain ⟨t, ht, et⟩ := List.getElem_of_mem mem
  have inp : (places P r)[i]! ∈ places P r := by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem _
  obtain ⟨rfl, hl, two, -⟩ := h.packed ((h.mem_places h1 h2).1 inp).1 hu
  have zr := zRing_self n (by omega)
  have here : (places P r)[i]! ∈ packedIn P (zRing n.val) s.slot.val (places P r) :=
    List.mem_filter.2 ⟨inp, decide_eq_true ⟨zr ▸ e, by rw [hu]; rfl⟩⟩
  have all := Relay.slots_of_bundle h h1 h2 (List.ne_nil_of_mem mem)
  have lt : ∀ j ∈ members (preparers P), j < P.terms.n.val := fun j hj => mem_range.1 (all ▸ hj)
  generalize hcc : ringPoints P r n.val = c at et
  let vals (s : ℕ) : List ℕ := (packedIn P (zRing n.val) s (places P r)).flatMap fun p => (List.range (step P p).count.val).map (z p)
  have on (a) (ha : a < c) : onSlotZ P r M n.val s.slot.val a = along (zetaL (deg P) n.val) (deg P) fun b => (vals s.slot.val).getD (b * c + a) 0 := by
    have first := OnCurve.packed (x := pointZ (deg P) n.val) (S := preparers P) (d := 2 * P.terms.f.val) (b := slotZ P.terms n.val)
      (z := fun t j => ∑ b ∈ range (deg P), zetaL (deg P) n.val ^ b * (slotNumbers P (x j) r n.val t).getD (b * c + a) 0)
      (τ := fun t => ∑ b ∈ range (deg P), zetaL (deg P) n.val ^ b * ((packedIn P (zRing n.val) t (places P r)).flatMap fun p =>
        (List.range (step P p).count.val).map fun i => (z p i : Lam n.val)).getD (b * c + a) 0)
      (fun t ht ne => slotsZ_apart h.terms nb.1 hl ht ne.symm) hl fun t _ => OnCurve.sum _ fun b _ => (OnCurve.flat _ (fun p hp =>
        ⟨fun j hj => ((place (by omega) hp).2.1 j hj).trans (by simp), fun a => by
          by_cases c : a < (step P p).count.val
          · exact ((place (by omega) hp).2.2 a c).congr (fun _ _ => rfl) (Bridge.getD_range (fun i => (z p i : Lam n.val)) c).symm
          · exact (OnCurve.zero ..).congr (fun j hj => (List.getD_eq_default _ _ (((place (by omega) hp).2.1 j hj).trans_le (not_lt.1 c))).symm)
              (List.getD_eq_default _ _ (by simpa using c)).symm⟩) _).mul_left _
    have cov := covers_curve (pointZ (deg P) n.val) (slotZ P.terms n.val) h.preparers_lt hk hl fun B => ringPoint (deg P) n.val c
      (read (prf (cover B) "seed-engine/cover-ring" (setup ++ le 4 B ++ le 1 r ++ g)) (ringBundled P ((ringBundles P r).take t))
        ((deg P * c * n.val + 7) / 8)) a
    have room : P.terms.slots.val - 1 + 2 * P.terms.f.val ≤ P.terms.n.val - 1 ∧ P.terms.n.val - 1 < (members (preparers P)).card := by
      obtain ⟨-, -, -, -, -, a, b⟩ := h.terms
      rw [all, card_range]
      omega
    have both := ((first.mono room.1).add cov).interp (fun a ha b hb ne => apartZ h.terms nb.1 (lt a ha) (lt b hb) ne) room.2
    rw [add_zero] at both
    refine Eq.trans (sum_congr rfl fun j hj => ?_) (both.trans (sum_congr rfl fun b _ => ?_))
    · obtain ⟨-, -, e, img⟩ := one ht et (lt j hj)
      obtain ⟨-, e1, e2⟩ := hk j (lt j hj)
      rw [hcc, e, (planes_back hm nb.1 fun i _ => img i).2 a ha]
      simp only [ringPointAt, coverRing, e1, e2]
      refine congrArg (_ * ·) (congrArg (_ + ·) (sum_congr rfl fun b hb => ?_))
      rewrite [tape j (lt j hj) b (mem_range.1 hb)]
      rfl
    · rw [mul_comm, ← Nat.cast_zero (R := Lam n.val), ← List.getD_map _ _ (Nat.cast : ℕ → Lam n.val)]
      simp only [vals, List.map_flatMap, List.map_map, Function.comp_def, s]
  obtain ⟨fits, lanes⟩ := Bundles.lanes_at (fun p => (List.range (step P p).count.val).map (z p)) 0 hi (fun p _ => by simp) here
  have le := Framed.lanes_le (P := P) (r := r) (ring := zRing n.val) (by simp [zr]) hl
  have b := h.deg_bounds
  have cap : bundle P r (zRing n.val) ≤ deg P * c := by
    rw [← hcc, ringPoints]
    have := Nat.lt_mul_div_succ (bundle P r (zRing n.val) + deg P - 1) (show 0 < deg P by omega)
    rw [Nat.mul_succ] at this
    omega
  simp only [unpacked, show (step P (places P r)[i]!).ring = _ from e, reduceCtorEq, if_false, Codes.numbersOf_eq, hcc]
  rw [← zr]
  refine congrArg (Vec.two n.val) (List.ext_getElem (by simp [s]) fun a a1 a2 => ?_)
  have ha : a < s.count.val := by simpa using a2
  simp only [List.getElem_map, List.getElem_range', List.getElem_range, one_mul]
  have := lanes a ha
  have lt' : lanesIn P (zRing n.val) s.slot.val ((places P r).take i) + a < deg P * c :=
    ((Nat.add_lt_add_left ha _).trans_le fits).trans_le (le.trans cap)
  simp only [s] at lt' on
  generalize lanesIn P (zRing n.val) (step P (places P r)[i]!).slot.val ((places P r).take i) = o at lt' this ⊢
  have pos : 0 < c := Nat.pos_of_ne_zero fun c => by simp [c] at lt'
  rw [on _ (Nat.mod_lt _ pos), coordsZ_along hm nb.1 _ ((Nat.div_lt_iff_lt_mul pos).2 lt'), Nat.div_add_mod', cast_mod_pow (two_pow_L le_rfl),
    show (vals s.slot.val).getD (o + a) 0 = _ from this, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact ha)]
  simp

end Refine.SeedEngine.Batch.Proof.Wide
