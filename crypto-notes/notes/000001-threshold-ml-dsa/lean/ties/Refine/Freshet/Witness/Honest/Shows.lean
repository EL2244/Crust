import Refine.Freshet.Witness.Honest.Run
import Refine.Freshet.Witness.Honest.Spares
/-! # Showings stand -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes shuffled bodyOf blend lagrange points inner packedLen numbers)
open Refine.RangeKeys.Honest (Curve Low cut_flatMap length_flatMap map_at)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! cut_length lagrange_length pack_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get)
open Refine.Nilas (label byteList bodyBytes)
open Sharing
variable {R : Run}

/-- The showing of l for dealer i. -/
def Run.showing (R : Run) (i l : ℕ) : Bytes :=
  let k := sieve R.O R.sid i l (R.secret i l)
  leaves R.O R.g R.sh k (R.high i l) ++ (R.lots i).spare.flatMap (salted R.O R.g k (R.high i l))
theorem salted_length (V : R.Values) (k : Bytes) (i l : ℕ) : ∀ a ∈ (R.lots i).spare,
    (salted R.O R.g k (R.high i l) a).length = 32 + R.g.s.shareLen := fun a ha => by
  have := lot_room (spare_lt (V.sorted i).1 a ha)
  rw [salted, List.length_append, bytesG_length, pack_length, cut_length, V.highLen, min_eq_left (by omega), packedLen, Setting.width,
    Setting.shareLen]
  omega
theorem leaves_length (k : Bytes) (v : Vals) : (leaves R.O R.g R.sh k v).length = 48 * R.sh.lots R.g :=
  flat_length fun _ _ => bytesG_length ..
theorem showing_length (V : R.Values) (i l : ℕ) : (R.showing i l).length = R.sh.showingLen R.g := by
  rw [Run.showing, List.length_append, leaves_length, length_flatMap (salted_length V _ i l), (V.sorted i).1.2.1, Shape.showingLen]
theorem shown_eq (V : R.Values) (i l : ℕ) : shown R.O R.g R.sh (pair R.sid i l)
    (root R.O (leaves R.O R.g R.sh (sieve R.O R.sid i l (R.secret i l)) (R.high i l))) (R.lots i).spare (R.showing i l) =
      some (gather R.g (R.high i l) (R.lots i).spare) := by
  generalize hk : sieve R.O R.sid i l (R.secret i l) = k
  have names : k.take 66 = pair R.sid i l := by
    rw [← hk, sieve, List.take_left' (by simp only [pair, List.length_append, le_length, Run.sid, sessionId, bytesG_length])]
  have e : R.showing i l = leaves R.O R.g R.sh k (R.high i l) ++ (R.lots i).spare.flatMap (salted R.O R.g k (R.high i l)) := by
    rw [Run.showing, hk]
  have part : ∀ j < (R.lots i).spare.length, cut (R.showing i l) (48 * R.sh.lots R.g + (32 + R.g.s.shareLen) * j) (32 + R.g.s.shareLen) =
      salted R.O R.g k (R.high i l) (R.lots i).spare[j]! := fun j hj => by
    rw [e, ← cut_drop, List.drop_left' (leaves_length ..), cut_flatMap (salted_length V k i l) hj]
  have read : ∀ j < (R.lots i).spare.length, readVals ((salted R.O R.g k (R.high i l) (R.lots i).spare[j]!).drop 32) R.g.s.width =
      .ok (cut (R.high i l) (R.g.s.width * (R.lots i).spare[j]!) R.g.s.width) := fun j hj => by
    have := lot_room (spare_lt (V.sorted i).1 _ (Laying.pick_mem hj))
    rw [salted, List.drop_left' (bytesG_length ..), readVals_pack (by rw [cut_length, V.highLen]; omega)]
  have leafs : ∀ j < (R.lots i).spare.length, leaf R.O (pair R.sid i l) (salted R.O R.g k (R.high i l) (R.lots i).spare[j]!) =
      cut (R.showing i l) (48 * (R.lots i).spare[j]!) 48 := fun j hj => by
    have ha := spare_lt (V.sorted i).1 _ (Laying.pick_mem hj)
    have := cut_within [] (leaves R.O R.g R.sh k (R.high i l)) ((R.lots i).spare.flatMap (salted R.O R.g k (R.high i l))) (m := 0)
      (k := 48 * (R.lots i).spare[j]!) (n := 48) rfl (by rw [leaves_length]; omega)
    rw [Nat.zero_add, List.nil_append] at this
    rw [e, this, leaves, flat_cut (m := 48) (fun _ _ => by rw [leaf, bytesG_length]) ha, names]
  simp only [shown]
  rw [if_pos ⟨by rw [e, List.take_left' (leaves_length ..)], fun j hj =>
    ⟨by rw [part j hj, leafs j hj], by rw [part j hj, read j hj]; rfl⟩⟩, gather, ← flat_places (R.lots i).spare]
  exact congrArg some (List.flatMap_congr fun j hj => by rw [part j (List.mem_range.1 hj), read j (List.mem_range.1 hj)]; rfl)

theorem shows (h : R.Deals) (V : R.Values) (C : R.Checks) : R.Shows := fun l hl D sub => by
  have F := h.toFair
  have s4 := F.ok.2
  have rise : R.g.s.Rising D := ⟨F.rising.1.sublist sub, fun p hp => F.rising.2 p (sub.subset hp)⟩
  have nb : numbers (byteList D) = D := by
    rw [numbers, byteList, List.map_map]
    exact (List.map_congr_left fun i hi => Nat.mod_eq_of_lt (by have := rise.2 i hi; omega)).trans (List.map_id _)
  refine ⟨D.flatMap (R.showing · l), ?_, length_flatMap fun i _ => showing_length V i l, fun k hk => ⟨hl, ?_⟩⟩
  · have on : (R.spared l).earlier.session.on R.g = .ok () := if_pos rfl
    simp only [Spared.show, nb, on, bind, Except.bind, pure, Except.pure]
    rw [if_neg (not_or.2 ⟨not_not.2 rise, not_not.2 (show D ⊆ (R.spared l).earlier.counted from sub.subset)⟩)]
    refine congrArg Except.ok (List.flatMap_congr fun i hi => ?_)
    have hi := sub.subset hi
    have a : (R.spared l).earlier.held.sieves[i - 1]! = sieve R.O R.sid i l (R.secret i l) := on_mem F.rising _ _ hi
    have b : (R.spared l).earlier.held.high[i - 1]! = R.high i l := on_mem F.rising _ _ hi
    have c : (R.spared l).sorted[i - 1]! = R.lots i := (V.sorted i).2 hi
    rw [a, b, c]; rfl
  · have hi : D[k]! ∈ R.S := sub.subset (Laying.pick_mem hk)
    rw [cut_flatMap (fun i _ => showing_length V i l) hk]
    generalize D[k]! = i at hi
    have hj : R.S.idxOf i < R.S.length := List.idxOf_lt_length_iff.2 hi
    have ei : R.S[R.S.idxOf i]! = i := by rw [getElem!_pos R.S _ hj, List.getElem_idxOf]
    have a : R.judging.counted.dealt.fronts[i - 1]! = R.front i := on_mem F.rising _ _ hi
    have b : R.judging.counted.sorted[i - 1]! = R.lots i := (V.sorted _).2 hi
    have ix : R.S.idxOf l < R.S.length := List.idxOf_lt_length_iff.2 hl
    have c : R.judging.sums[R.S.idxOf l]! = R.S.flatMap (R.sums · l) := by
      refine (map_at _ ix).trans ?_
      rw [getElem!_pos R.S _ ix, List.getElem_idxOf]
    rw [show R.judging.counted.dealers[R.S.idxOf i]! = i from ei]
    refine ⟨gather R.g (R.high i l) (R.lots i).spare, ?_, ?_⟩
    · show shown R.O R.g R.sh (pair R.sid i l) (cut R.judging.counted.dealt.fronts[i - 1]! _ 48)
        R.judging.counted.sorted[i - 1]!.spare _ = _
      rw [a, b, (C.parts _ hi).2.2 l hl, shown_eq V]
    · show R.sums i l = cut R.judging.sums[R.S.idxOf l]! _ 2
      rw [c, cut_flatMap (fun i _ => sums_length i l) hj, ei]

end Refine.Freshet.Prepare.Honest
