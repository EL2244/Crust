import Refine.SeedEngine.Proof.Later.Base
import Refine.SeedEngine.Proof.Honest.BundlesBytes
/-! # The bundle modulo p opens to the values -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Later
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Wide

theorem shortPoints_bundles (k : keys.Keys) (P : Plan) (x : Mem) (r : ℕ) (g rest : Bytes) :
    shortPoints P r (bundles k P x r g ++ rest) = some ((List.range (bundle P r .Short)).map fun i => (shortPoint k P x r g i).val) := by
  have e := Codes.unpackS_pack (l := (List.range (bundle P r .Short)).map fun i => (shortPoint k P x r g i).val) fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact ZMod.val_lt _
  rw [shortPoints, piece, bundles, List.append_assoc, List.drop_left' (by
    rw [List.length_append, planeBytes_length (Framed.eight_dvd (P := P) (r := r)) _ (by simp)]; simp [ringBytes]), List.take_left' (by simp [ringBytes])]
  simpa using e

theorem bundleShort_holds : BundleShort := by
  intro P setup seed k r g x M z h A h1 h2 hM msg hs
  have hk : ∀ j < P.terms.n.val, Fit (k j) ∧ (k j).terms = P.terms ∧ (k j).me.val = j :=
    fun j hj => ⟨(A.fit j hj).1, (A.fit j hj).2.1, (A.fit j hj).2.2.1⟩
  obtain ⟨cover, hc⟩ := A.covers
  have tape (j) (hj : j < P.terms.n.val) (b) (hb : b < (k j).crews.val.length) : coverTape (k j) b "seed-engine/cover-short" r g =
      prf (cover (nats (k j).crews.val)[b]!) "seed-engine/cover-short" (setup ++ le 4 (nats (k j).crews.val)[b]! ++ le 1 r ++ g) := by
    rw [← nats_length] at hb
    rw [coverTape, hc j hj, (A.fit j hj).2.2.2, getElem!_pos (List.map cover _) b (by rwa [List.length_map])]
    rw [List.getElem_map, getElem!_pos _ b hb]
  have place {s p} (hp : p ∈ packedIn P .Short s (places P r)) : readS.Shares (step P p).count.val s (preparers P) (2 * P.terms.f.val)
      (fun j => masked (x j).points (step P p) .none) (z p) := by
    obtain ⟨a, b⟩ := List.mem_filter.1 hp
    obtain ⟨e, b'⟩ := of_decide_eq_true b
    obtain ⟨c, u, rfl⟩ := Option.map_eq_some_iff.1 b'
    have := hs p a (by simp [u]) e
    rwa [← (h.packed ((h.mem_places h1 h2).1 a).1 u).1] at this
  refine ⟨fun b hb => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨c, ec⟩ := msg j (hM ▸ hj)
    rw [← getElem!_pos M j hj, ec, shortPoints_bundles]; rfl
  intro i hi s hp e
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hp
  have inp : (places P r)[i]! ∈ places P r := by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem _
  obtain ⟨rfl, hl, two, -⟩ := h.packed ((h.mem_places h1 h2).1 inp).1 hu
  have here : (places P r)[i]! ∈ packedIn P .Short s.slot.val (places P r) := List.mem_filter.2 ⟨inp, decide_eq_true ⟨e, by rw [hu]; rfl⟩⟩
  have all : members (preparers P) = range P.terms.n.val := by
    have := h.n_le
    rw [h.parties.2.2.2 two h.kind.1]
    ext j
    simp [mem_members]; omega
  have lt : ∀ j ∈ members (preparers P), j < P.terms.n.val := fun j hj => mem_range.1 (all ▸ hj)
  let vals (s : ℕ) : List Fs := (packedIn P .Short s (places P r)).flatMap fun p => (List.range (step P p).count.val).map (z p)
  have on (a) (ha : a < bundle P r .Short) : onSlotS P r M s.slot.val a = (vals s.slot.val).getD a 0 := by
    have first := OnCurve.packed (x := pointS) (S := preparers P) (d := 2 * P.terms.f.val) (b := slotS)
      (z := fun t j => (slotShorts P (x j) r t).getD a 0) (τ := fun t => (vals t).getD a 0)
      (fun t ht ne => slotsS_apart h.terms hl ht ne.symm) hl fun t _ => OnCurve.flat _ (fun p hp =>
        ⟨fun j hj => ((place hp).1 j hj).trans (by simp), fun a => by
          by_cases c : a < (step P p).count.val
          · exact ((place hp).2 a c).congr (fun _ _ => rfl) (Bridge.getD_range (z p) c).symm
          · exact (OnCurve.zero ..).congr (fun j hj => (List.getD_eq_default _ _ (((place hp).1 j hj).trans_le (not_lt.1 c))).symm)
              (List.getD_eq_default _ _ (by simpa using c)).symm⟩) _
    have cov := covers_curve pointS slotS h.preparers_lt hk hl fun B => ((((manyBelowP (prf (cover B) "seed-engine/cover-short"
      (setup ++ le 4 B ++ le 1 r ++ g)) (bundle P r .Short) 0).elim [] (·.1)).getD a 0 : ℕ) : Fs)
    have room : P.terms.slots.val - 1 + 2 * P.terms.f.val ≤ P.terms.n.val - 1 ∧ P.terms.n.val - 1 < (members (preparers P)).card := by
      obtain ⟨-, -, -, -, -, a, b⟩ := h.terms
      rw [all, card_range]
      omega
    have both := ((first.mono room.1).add cov).interp (fun a ha b hb ne => apartS h.terms (lt a ha) (lt b hb) ne) room.2
    rw [add_zero] at both
    rw [← both, onSlotS]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨c, ec⟩ := msg j (lt j hj)
    obtain ⟨-, e1, e2⟩ := hk j (lt j hj)
    rw [ec, shortPoints_bundles, Option.getD_some, getElem!_pos _ a (by simpa using ha), List.getElem_map, List.getElem_range,
      ZMod.natCast_zmod_val]
    simp only [shortPoint, coverShorts, coverDrawS, e1, e2]
    congr 2
    exact sum_congr rfl fun b hb => by rw [tape j (lt j hj) b (mem_range.1 hb)]
  obtain ⟨fits, lanes⟩ := Bundles.lanes_at (fun p => (List.range (step P p).count.val).map (z p)) 0 hi (fun p _ => by simp) here
  have le := Framed.lanes_le (P := P) (r := r) (ring := .Short) (by simp) hl
  simp only [unpacked, show (step P (places P r)[i]!).ring = _ from e, reduceCtorEq, if_false]
  refine congrArg Vec.ten (List.ext_getElem (by simp [s]) fun a a1 a2 => ?_)
  have ha : a < s.count.val := by simpa using a2
  simp only [List.getElem_map, List.getElem_range', List.getElem_range, one_mul]
  rw [on _ (((Nat.add_lt_add_left ha _).trans_le fits).trans_le le)]
  exact (lanes a ha).trans (Bridge.getD_range _ ha)

end Refine.SeedEngine.Batch.Proof.Later
