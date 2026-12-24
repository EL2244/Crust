import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundPack
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundSides
import Refine.MoulinMajorityFull.Proof.PackedGivenGame
import Refine.MoulinMajorityFull.Proof.PackedProgReadyKind
import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardShows
open Common Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Shared.Games Moulin.Proof moulin_majority_full
open moulin_majority_full.packed.reveal (Kind)
open Refine.MoulinMajorityFull.Packed (sidesL)
variable {G : Setup} {t : MoulinMajority.Task G} {j : Party G} {b : Board G} {m : ℕ} {r : Broadcast G} {l : List Reveal} {x : Party G → ByteBlame.Parts G}

def vec (l : List Fp) : Bytes := MoulinMajority.pack [(false, l.length)] (ofP fun i => l.getD i 0)
theorem vec_map {α : Type} (l : List α) (f : α → Fp) {v : Vals} (h : ∀ y (hy : y < l.length), (v y).1 = f l[y]) : vec (l.map f) = MoulinMajority.pack [(false, l.length)] v := by
  rw [vec, List.length_map]
  exact pack_congr fun e he => by simp [ofP, List.getElem?_eq_getElem (show e < l.length from he), h e he]
theorem vec_nil : vec [] = [] := List.eq_nil_of_length_eq_zero (by rw [vec, plen]; rfl)
theorem read_vec (l : List Fp) : ((List.range (8 * (vec l).length / 44)).map fun y => (MoulinMajority.unpack [(false, 8 * (vec l).length / 44)] (vec l) y).1) = l := by
  have : 8 * (vec l).length / 44 = l.length := by rw [vec, plen, Bits.size_one]; simp [MoulinMajority.width]; omega
  rw [this, vec, Byte.unpack_pack]
  refine List.ext_getElem (by simp) fun i a _ => ?_
  have : i < l.length := by simpa using a
  simp [cut, Form.span, span, this, ofP]
theorem joined_vec (xs : List (List Fp)) : joined (xs.map vec) = [vec xs.flatten] := by
  have : ((xs.map vec).flatMap fun y => (List.range (8 * y.length / 44)).map fun x => (MoulinMajority.unpack [(false, 8 * y.length / 44)] y x).1) = xs.flatten := by
    rw [List.flatMap_map, List.flatMap_congr fun y _ => read_vec y, List.flatMap_id']
  rw [joined, this]; rfl
theorem chunks_congr {k} {v w : ℕ → Fp} : ∀ (l : List Reveal) a, (∀ y < k * (a + (lensOf l).sum), v y = w y) → chunks k v a l = chunks k w a l
  | [], _, _ => rfl
  | s :: l, a, h => by
    have sp : (lensOf (s :: l)).sum = s.covers.val.length + (lensOf l).sum := by simp [lensOf]
    rw [chunks, chunks, chunks_congr l _ fun y hy => h y (by rw [sp, ← Nat.add_assoc]; exact hy),
      List.map_congr_left fun y hy => h y ((List.mem_range'_1.1 hy).2.trans_le (by rw [sp, Nat.mul_add, Nat.mul_add]; omega))]
theorem filter_lt {P : ℕ → Prop} [DecidablePred P] {N a : ℕ} (h : ∀ y < N, P y ↔ y < a) (le : a ≤ N) : (List.range' 0 N).filter (fun y => decide (P y)) = List.range' 0 a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← List.range'_append_1, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil] <;> intro y u <;>
    have := List.mem_range'_1.1 u <;> simp [h y (by omega)] <;> omega
theorem filter_ge {P : ℕ → Prop} [DecidablePred P] {N a : ℕ} (h : ∀ y < N, P y ↔ a ≤ y) (le : a ≤ N) : (List.range' 0 N).filter (fun y => decide (P y)) = List.range' a (N - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← List.range'_append_1, List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.nil_append, Nat.zero_add, Nat.add_sub_cancel_left] <;> intro y u <;>
    have := List.mem_range'_1.1 u <;> simp [h y (by omega)] <;> omega
def slotOf (b : Board G) (t : MoulinMajority.Task G) (x : Party G → ByteBlame.Parts G) (y : ℕ) : Fp := b.read t x (y / t.slots) (y % t.slots)
theorem slot_at (z : t.slots ≠ 0) {g s} (hs : s < t.slots) : slotOf b t x (t.slots * g + s) = b.read t x g s := by
  rw [slotOf, Nat.mul_add_div (Nat.pos_of_ne_zero z), Nat.mul_add_mod, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs, Nat.add_zero]
variable (ok : Ok t) (h3 : 3 ≤ m) (h11 : m ≤ 11) (sw : Shows t r m l)
include ok h3 h11 sw
theorem shows_kinds : kinds l = (List.range' 0 (lensOf l).sum).map (Packed.kindOf t m) := by
  have := congrArg (List.map Prod.fst) sw.flat
  rw [List.map_flatMap, Packed.opensIn, List.map_map] at this
  rw [lens_sum sw, ← List.range_eq_range', kinds, ← List.map_congr_left fun j u => kindAt_eq ok r h3 h11 (List.mem_range.1 u)]
  refine Eq.trans (List.flatMap_congr fun s _ => ?_) this
  simp [List.map_map, Function.comp_def]
theorem shows_cover : ∀ s ∈ l, ∀ c ∈ s.covers.val, c.val < coverCount t := fun s u c w => by
  have : (s.kind, c.val) ∈ Packed.opensIn t r m := sw.flat ▸ List.mem_flatMap.2 ⟨s, u, List.mem_map_of_mem w⟩
  obtain ⟨j, hj, e⟩ := List.mem_map.1 this
  exact (Prod.mk.inj e).2 ▸ coverOf_lt_count ok r (Finset.mem_Icc.2 ⟨h3, h11⟩) (List.mem_range.1 hj)
theorem held_slots (cv : b.covers = (Packed.opensIn t r m).map (·.2)) : heldAll t.slots l ((List.range (t.slots * openedIn t m)).map fun y =>
      (through G.point t.parties (fun i => ((x i).body t i).covered) (slotAt (y % t.slots)) (y / t.slots)).1)
    ((List.range (t.slots * coverCount t)).map fun y => (MoulinMajority.unpack [(false, t.slots * coverCount t)] b.sums y).1) = chunks t.slots (slotOf b t x) 0 l := by
  have k0 := Nat.pos_of_ne_zero ok.packed
  have cf : (l.flatMap fun s => s.covers.val.map (·.val)) = b.covers := by
    rw [cv, ← sw.flat, List.map_flatMap]; simp [List.map_map, Function.comp_def]
  rw [heldAll_chunks k0, cf]
  refine chunks_congr l 0 fun y hy => ?_
  rw [Nat.zero_add, lens_sum sw] at hy
  have lt : y / t.slots < openedIn t m := (Nat.div_lt_iff_lt_mul k0).2 (by rwa [Nat.mul_comm])
  have c1 : b.covers.getD (y / t.slots) 0 < coverCount t := by
    rw [cv, Packed.opensIn, List.map_map, List.getD_eq_getElem _ _ (by simpa using lt)]
    simpa [coverCount, Packed.coverCount] using coverOf_lt_count ok r (Finset.mem_Icc.2 ⟨h3, h11⟩) lt
  have := Nat.mod_lt y k0
  rw [List.getD_eq_getElem _ _ (by simpa using hy), List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; nlinarith)]
  simp [slotOf, Board.read]
theorem sides_late (h4 : m ≠ 3) (v : ℕ → Fp) : sidesL t.slots l (chunks t.slots v 0 l) =
    if m = 11 then ([], [], (List.range' 0 (t.slots * openedIn t m)).map v)
    else if m = 6 then ((List.range' (t.slots * polysPerVector t) (t.slots * zeroed t 6)).map v, (List.range' 0 (t.slots * polysPerVector t)).map v, [])
    else ((List.range' 0 (t.slots * openedIn t m)).map fun y => if m = 5 ∧ y / t.slots < polysPerVector t then mixAt t.slots v y else v y, [], []) := by
  have k0 := Nat.pos_of_ne_zero ok.packed
  have S := Packed.sizes G t ok
  have := sides_chunks (val := v) k0 S.units.1 (κ := Packed.kindOf t m) (fun j => by unfold Packed.kindOf; split_ifs <;> simp_all)
    (fun i j le => by unfold Packed.kindOf; split_ifs <;> simp_all; omega) l 0 (shows_kinds ok h3 h11 sw) sw.each fun _ => Nat.dvd_zero _
  dsimp only at this
  rw [this, lens_sum sw, Nat.mul_zero]
  have dv (y) : y / t.slots < polysPerVector t ↔ y < t.slots * polysPerVector t := by rw [Nat.div_lt_iff_lt_mul k0, Nat.mul_comm]
  split_ifs with a a'
  · subst a
    rw [filter_lt (a := 0) (fun y _ => by unfold Packed.kindOf; split_ifs <;> simp_all) (Nat.zero_le _), filter_lt (a := 0) (fun y _ => by unfold Packed.kindOf; split_ifs <;> simp_all) (Nat.zero_le _),
      filter_lt (fun y u => by unfold Packed.kindOf; split_ifs <;> simp_all) le_rfl]; rfl
  · subst a'
    have e : openedIn t 6 = polysPerVector t + zeroed t 6 := rfl
    rw [filter_ge (a := t.slots * polysPerVector t) (fun y _ => by simp only [Packed.kindOf, dv]; split_ifs <;> simp_all) (by rw [e, Nat.mul_add]; omega),
      filter_lt (a := t.slots * polysPerVector t) (fun y _ => by simp only [Packed.kindOf, dv]; split_ifs <;> simp_all) (by rw [e, Nat.mul_add]; omega),
      filter_lt (a := 0) (fun y _ => by simp only [Packed.kindOf]; split_ifs <;> simp_all) (Nat.zero_le _), e, Nat.mul_add, Nat.add_sub_cancel_left,
      List.map_congr_left (g := v) fun y _ => if_neg (by unfold Packed.kindOf; split_ifs <;> simp_all)]; rfl
  · rw [filter_lt (fun y u => by simp only [Packed.kindOf, u]; split_ifs <;> simp_all) le_rfl,
      filter_lt (a := 0) (fun y _ => by simp only [Packed.kindOf]; split_ifs <;> simp_all) (Nat.zero_le _),
      filter_lt (a := 0) (fun y _ => by simp only [Packed.kindOf]; split_ifs <;> simp_all) (Nat.zero_le _)]
    refine Prod.ext (List.map_congr_left fun y _ => ?_) rfl
    unfold Packed.kindOf; split_ifs <;> simp_all
theorem no_square (h4 : m ≠ 3) : ¬ ∃ s ∈ l, s.kind = .Square := by
  rintro ⟨s, u, e⟩
  have : Kind.Square ∈ kinds l := List.mem_flatMap.2 ⟨s, u, e ▸ List.mem_replicate.2 ⟨(sw.each s u).1.ne', rfl⟩⟩
  rw [shows_kinds ok h3 h11 sw] at this
  obtain ⟨j, -, w⟩ := List.mem_map.1 this
  revert w; unfold Packed.kindOf; split_ifs <;> simp_all
omit h3 h11 in
theorem one_square (e : m = 3) : ∃ s, l = [s] ∧ s.kind = .Square ∧ s.covers.val.length = roots t := by
  subst e
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 (sw.three rfl)
  have n : s.covers.val.length = openedIn t 3 := by simpa [lensOf] using lens_sum sw
  have := shows_kinds ok le_rfl (by omega) sw
  refine ⟨s, rfl, ?_, n.trans (Nat.zero_add _)⟩
  have u : s.kind ∈ kinds [s] := List.mem_flatMap.2 ⟨s, by simp, List.mem_replicate.2 ⟨(sw.each s (by simp)).1.ne', rfl⟩⟩
  rw [this] at u
  obtain ⟨j, -, w⟩ := List.mem_map.1 u
  exact w.symm
theorem squared_iff (n : b.n + 1 = m) (mem : m = 3 → Field.packed 3 ∈ b.fields) :
    ((¬ ∃ s ∈ l, s.kind = .Square) ∨ rootedL l (chunks t.slots (slotOf b t x) 0 l)) ↔ (m = 3 → b.Squared t x) := by
  by_cases e : m = 3
  swap; · simp [e, no_square ok h3 h11 sw e]
  obtain ⟨s, rfl, sq, ln⟩ := one_square ok sw e
  have k0 := Nat.pos_of_ne_zero ok.packed
  simp only [e, List.mem_singleton, exists_eq_left, sq, not_true, false_or, rootedL, chunks, List.zip_cons_cons, List.zip_nil_left, forall_eq, true_imp_iff,
    firstBad, List.findIdx?_eq_none_iff, List.mem_map, ln, Board.Squared, mem e, Nat.mul_zero]
  constructor
  · intro h g hg s hs
    simpa [slot_at ok.packed hs, Rooted] using h _ ⟨t.slots * g + s, List.mem_range'_1.2 ⟨Nat.zero_le _, by nlinarith⟩, rfl⟩
  · rintro h _ ⟨y, hy, rfl⟩
    have lt : y / t.slots < roots t := (Nat.div_lt_iff_lt_mul k0).2 (by have := (List.mem_range'_1.1 hy).2; nlinarith)
    have : Rooted (slotOf b t x y) := h _ lt _ (Nat.mod_lt y k0)
    simp [this]
omit ok h3 h11 sw in
theorem give_congr {d w g} {v v' : ℕ → Fp} (h : ∀ s < w, v s = v' s) : givenPoint t d w v g j = givenPoint t d w v' g j := by
  unfold givenPoint through
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun e u => ?_
  rcases e with s | i
  · rw [Sum.elim_inl, Sum.elim_inl, h s (Finset.mem_range.1 (Finset.inl_mem_disjSum.1 u))]
  · rfl
def _root_.Refine.MoulinMajorityFull.Coordinator.Board.given (b : Board G) (t : MoulinMajority.Task G) (x : Party G → ByteBlame.Parts G) (j : Party G) (e : ℕ) : Bytes :=
  (vectors t e).flatMap fun y => let g := gotAt t j e y; MoulinMajority.pack [(y.2.1, g.length)] fun z => b.gives t x y.1 j (g.getD z 0)
variable [X : MoulinMajority.Rust.Ext] in
theorem sides_given (n : b.n + 1 = m) (sq : m = 3 → Field.packed 3 ∈ b.fields ∧ b.Squared t x) (hj : j ∈ t.parties) :
    let S := sidesL t.slots l (chunks t.slots (slotOf b t x) 0 l)
    partBytes t (t.partyList.idxOf j) S.1 S.2.1 = b.given t x j m ∧
      vec S.2.2 = if m = 11 then MoulinMajority.pack [(false, t.slots * openedIn t m)] (ofP (slotOf b t x)) else [] := by
  have k0 := Nat.pos_of_ne_zero ok.packed
  have Z := Packed.sizes G t ok
  have k63 := Z.sizes.2.2.1
  have two : m ≠ 2 := by omega
  have n1 : b.n ≠ 1 := by omega
  intro S
  suffices S.1.length = t.slots * gives t false m ∧ S.2.1.length = gives t true m ∧
      (∀ g < gives t false m, (b.gives t x false j g).1 = givenPoint t false t.slots (fun s => S.1.getD (t.slots * g + s) 0) g j) ∧
      (∀ g < gives t true m, S.2.1.getD g 0 = slotOf b t x g) ∧
      vec S.2.2 = if m = 11 then MoulinMajority.pack [(false, t.slots * openedIn t m)] (ofP (slotOf b t x)) else [] by
    obtain ⟨a1, a2, a3, a4, a5⟩ := this
    refine ⟨?_, a5⟩
    have lt {d c} {y} (hy : y < (gotAt t j m (d, false, c)).length) : (gotAt t j m (d, false, c))[y] < c :=
      List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hy)).1
    have w := given_wide_game ok hj two S.1
    have u := given_kept_game ok hj two S.2.1
    rw [a1, Nat.mul_div_cancel_left _ k0] at w; rw [a2] at u
    show vec (givenWide t ((holders t false).idxOf j) S.1) ++ vec (givenKept t ((holders t false).idxOf j) S.2.1) = _
    rw [w, u, vec_map _ _ (v := fun z => b.gives t x false j ((gotAt t j m (false, false, gives t false m)).getD z 0)) fun y hy => by
        rw [List.getD_eq_getElem _ _ hy, a3 _ (lt hy)],
      vec_map _ _ (v := fun z => b.gives t x true j ((gotAt t j m (true, false, gives t true m)).getD z 0)) fun y hy => by
        rw [List.getD_eq_getElem _ _ hy, a4 _ (lt hy)]; simp only [Board.gives, if_neg n1, if_true]; rfl]
    have : MoulinMajority.pack [(true, (gotAt t j m (true, true, 0)).length)] (fun z => b.gives t x true j ((gotAt t j m (true, true, 0)).getD z 0)) = [] :=
      List.eq_nil_of_length_eq_zero (by rw [plen]; simp [gotAt, Form.size])
    simp only [Board.given, vectors, if_neg two, List.flatMap_cons, List.flatMap_nil, this, List.append_nil]
  have gv (g) : (b.gives t x false j g).1 = givenPoint t false t.slots (fun s =>
      if m = 3 then if g < roots t then sqrtLow (b.read t x g s) else (sqrtLow (b.read t x (g - roots t) s))⁻¹ else if m = 5 then
        if g < polysPerVector t then mix (fun p => b.read t x (g - g % polysPerUnit t + p % polysPerUnit t) (p / polysPerUnit t)) (polysPerUnit t * s + g % polysPerUnit t) else b.read t x g s
      else if m = 6 then b.read t x (polysPerVector t + g) s else b.read t x g s) g j := by
    simp only [Board.gives, if_neg n1, Bool.false_eq_true, if_false, n, ofP]
    refine give_congr fun s _ => ?_
    split <;> simp_all
  have get {a N : ℕ} (f : ℕ → Fp) {y} (h : y < N) : ((List.range' a N).map f).getD y 0 = f (a + y) := by
    rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  have up {g s N} (hg : g < N) (hs : s < t.slots) : t.slots * g + s < t.slots * N := by nlinarith
  by_cases e : m = 3
  · obtain ⟨s, rfl, ks, ln⟩ := one_square ok sw e
    obtain ⟨mem, sq'⟩ := sq e
    subst e
    have eS : S = (((List.range' 0 (t.slots * roots t)).map (slotOf b t x)).map rootOr ++ ((List.range' 0 (t.slots * roots t)).map (slotOf b t x)).map invRootOr,
        [], []) := by simp [S, sidesL, chunks, contrib, ks, ln]
    rw [eS]
    refine ⟨by simp [gives_false]; ring, by simp [gives_true], fun g hg => (gv g).trans (give_congr fun s hs => ?_), by simp [gives_true], vec_nil⟩
    replace hg : g < 2 * roots t := by simpa [gives_false] using hg
    rw [if_pos rfl, List.map_map, List.map_map]
    split_ifs with lt
    · rw [List.getD_append _ _ _ _ (by simpa using up lt hs), get _ (up lt hs), Nat.zero_add, Function.comp, slot_at ok.packed hs, rootOr, if_pos (show Rooted _ from sq' mem g lt s hs)]
    · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 lt)
      have lt : g < roots t := by omega
      rw [List.getD_append_right _ _ _ _ (by simp; nlinarith), List.length_map, List.length_range', show t.slots * (roots t + g) + s - t.slots * roots t = t.slots * g + s by
        rw [Nat.mul_add]; omega, get _ (up lt hs), Nat.zero_add, Function.comp, slot_at ok.packed hs, invRootOr, if_pos (show Rooted _ from sq' mem g lt s hs), Nat.add_sub_cancel_left]
  have eS := sides_late ok h3 h11 sw e (slotOf b t x)
  change S = _ at eS
  split_ifs at eS with a a' <;> rw [eS]
  · subst a
    exact ⟨by simp [gives_false], by simp [gives_true], by simp [gives_false], by simp [gives_true],
      by rw [if_pos rfl, vec_map _ _ (v := ofP (slotOf b t x)) fun y hy => by simp [ofP]]; simp⟩
  · subst a'
    have g6 : gives t false 6 = zeroed t 6 := by simp [gives]
    refine ⟨by simp [g6], by simp [gives_true], fun g hg => (gv g).trans (give_congr fun s hs => ?_),
      fun g hg => (get _ (by simpa [gives_true] using hg)).trans (by rw [Nat.zero_add]), vec_nil⟩
    rw [if_neg nofun, if_neg nofun, if_pos rfl, get _ (up (g6 ▸ hg) hs), ← Nat.add_assoc, ← Nat.mul_add, slot_at ok.packed hs]
  · have gm : gives t false m = openedIn t m := by
      have : m < 11 := by omega
      interval_cases m <;> simp_all [gives, openedIn, Packed.ahead, add_comm]
    refine ⟨by simp [gm], by simp [gives_true, two, a'], fun g hg => (gv g).trans (give_congr fun s hs => ?_), by simp [gives_true, two, a'],
      by rw [if_neg a]; exact vec_nil⟩
    have d1 : (t.slots * g + s) / t.slots = g := by rw [Nat.mul_add_div k0, Nat.div_eq_of_lt hs, Nat.add_zero]
    have d2 : (t.slots * g + s) % t.slots = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    rw [get _ (up (gm ▸ hg) hs), Nat.zero_add, d1, slot_at ok.packed hs]
    by_cases five : m = 5
    swap; · rw [if_neg e, if_neg five, if_neg a', if_neg fun u => five u.1]
    subst five
    rw [if_neg e, if_pos rfl]
    simp only [true_and]
    split_ifs with lt
    swap; · rfl
    have c0 : 0 < polysPerUnit t := Nat.pos_of_ne_zero fun z => by have := Z.units.1; rw [z] at this; omega
    have gc := Nat.mod_lt g c0
    rw [mixAt, d1, d2, slot_at ok.packed hs]
    change _ = if polysPerUnit t * s + g % polysPerUnit t < 256 then mix (fun v => slotOf b t x (t.slots * (polysPerUnit t * (g / polysPerUnit t) + v % polysPerUnit t) + v / polysPerUnit t))
      (polysPerUnit t * s + g % polysPerUnit t) else _
    have e1 : g - g % polysPerUnit t = polysPerUnit t * (g / polysPerUnit t) := by have := Nat.div_add_mod g (polysPerUnit t); omega
    split_ifs with p
    · refine mix_congr (fun v hv => ?_) p
      rw [slot_at ok.packed ((Nat.div_lt_iff_lt_mul c0).2 (by have := Z.units.1; rw [Nat.mul_comm]; omega)), e1]
    · rw [mix, if_neg p, Nat.mul_add_mod, Nat.mod_mod, Nat.mul_add_div c0, Nat.div_eq_of_lt gc, Nat.add_zero, Nat.sub_add_cancel (Nat.mod_le _ _)]
end Refine.MoulinMajorityFull.Coordinator.Cf
