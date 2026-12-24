import Refine.MoulinMajorityFull.Proof.PackedDealRunDraw
import Refine.MoulinMajorityFull.Proof.PackedDealRunPairs
import Refine.MoulinMajorityFull.Proof.PackedDealRunPoly
import Refine.MoulinMajorityFull.Proof.PackedSumsList
open Common
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinMajority.Task G}

def rowSide (b : Bool) : quorum.Side := if b then .Signers else .Old

theorem packed_allParties (ht : Ok t) : allParties t = t.partyList := by
  simp [allParties, Task.receiverList, Task.new_packed ht.packed]

theorem parties_take (_ht : Ok t) (b : Bool) : holders t b = t.partyList.take (placesOf t (rowSide b)).2 := by
  cases b
  · simp [rowSide, placesOf, holders, Task.partyList]
  · simp only [rowSide, if_true, placesOf]; exact signers_sort t

theorem filter_range_map {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (d : α) {me : ℕ} (hme : me < l.length) :
    ∀ n ≤ l.length, ((List.range n).filter (· ≠ me)).map (fun j => l.getD j d) = (l.take n).filter (· ≠ l[me]) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.filter_append, List.map_append, ih (by omega), List.take_succ_eq_append_getElem (by omega),
      List.filter_append]
    congr 1
    by_cases e : n = me
    · subst e; simp
    · have e' : l[n] ≠ l[me] := fun h => e ((hl.getElem_inj_iff).1 h)
      simp [e, e', List.getElem?_eq_getElem (show n < l.length by omega)]

theorem others_places (ht : Ok t) (b : Bool) {me : ℕ} (hme : me < t.partyList.length) :
    ((List.range' 0 (placesOf t (rowSide b)).2).filter (· ≠ me)).map (fun j => t.partyList.getD j (t.partyList[me]'hme)) =
      othersS t b (t.partyList[me]'hme) := by
  have hle : (placesOf t (rowSide b)).2 ≤ t.partyList.length := by
    have := placesOf_le_length t (rowSide b); rwa [packed_allParties ht] at this
  unfold othersS
  rw [parties_take ht b, List.range'_eq_map_range]
  simp only [Nat.zero_add, List.map_id']
  exact filter_range_map t.partyList (Finset.sort_nodup _ _) _ hme _ hle

variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem pairs_ok (ht : Ok t) {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (htt : H.l.task = t)
    (hr64 : ∀ j ∈ t.partners H.l.party, (H.runs j).length = 64) (b from_me : Bool)
    (p : List (Array Usize 2#usize)) (hp : p.map pairOf = pairsN 0 (placesOf t (rowSide b)).2 x.place.val from_me) :
    ∀ a ∈ p, DealPairOk H x a := by
  subst htt
  obtain ⟨hpl, hseat⟩ := place_of hx
  have hall := packed_allParties ht
  have hle : (placesOf H.l.task (rowSide b)).2 ≤ (allParties H.l.task).length := placesOf_le_length _ _
  intro a ha
  have hm : pairOf a ∈ pairsN 0 (placesOf H.l.task (rowSide b)).2 x.place.val from_me := by rw [← hp]; exact List.mem_map_of_mem ha
  simp only [pairsN, List.mem_map, List.mem_filter, List.mem_range'] at hm
  obtain ⟨j, ⟨⟨_, hj⟩, hjm⟩, e⟩ := hm
  have hjm' : j ≠ x.place.val := by simpa using hjm
  have hjl : j < (allParties H.l.task).length := by omega
  have hpart : (allParties H.l.task)[j] ∈ H.l.task.partners H.l.party := by
    unfold Task.partners
    rw [if_pos (.inr ht.packed)]
    refine (List.mem_erase_of_ne ?_).2 (List.getElem_mem hjl)
    intro e'
    rw [← hseat] at e'
    exact hjm' ((allParties_nodup ht.task).getElem_inj_iff.1 e')
  unfold DealPairOk
  simp only [pairOf] at e
  cases from_me
  · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [← e1, ← e2]
    dsimp only
    rw [if_neg hjm']
    exact ⟨hjl, hpl, hjm', .inr rfl, by rw [placeParty_eq _ hjl]; exact hpart, by rw [placeParty_eq _ hjl]; exact hr64 _ hpart⟩
  · simp only [if_true, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [← e1, ← e2]
    dsimp only
    rw [if_pos rfl]
    exact ⟨hpl, hjl, Ne.symm hjm', .inl rfl, by rw [placeParty_eq _ hjl]; exact hpart, by rw [placeParty_eq _ hjl]; exact hr64 _ hpart⟩

theorem rows_spec {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (hm : m = Moulin.P ∨ m = q)
    (ht : Ok t) {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (htt : H.l.task = t)
    (hr64 : ∀ j ∈ t.partners H.l.party, (H.runs j).length = 64) (b sb from_me : Bool) {label : Str} {w : String}
    (hw : Spells label w) (nm : Slice U8) (hname : Rust.bytes nm.val = text (if b then "kept" else "plain"))
    (pairs : Slice (Array Usize 2#usize))
    (hp : pairs.val.map pairOf = pairsN 0 (placesOf t (rowSide sb)).2 x.place.val from_me)
    (D : Usize) (hD : D.val ≤ 2 ^ 21) (hbig : D.val * pairs.val.length ≤ Usize.max)
    (hu : ∀ j ∈ othersS t sb H.l.party,
      (runStream t H.runs H.l.party w (if from_me then H.l.party else j) (if from_me then j else H.l.party)
        (dealMore b (m == q))).Unspent' m 0 D.val) :
    packed.deal.streams I x label nm pairs D ⦃ r => r.val.length = D.val * (othersS t sb H.l.party).length ∧ Goods L r.val ∧
      ∀ o (ho : o < (othersS t sb H.l.party).length), ∀ g < D.val, (r.val.map L.val).getD (D.val * o + g) 0 =
        ((runStream t H.runs H.l.party w (if from_me then H.l.party else (othersS t sb H.l.party)[o])
          (if from_me then (othersS t sb H.l.party)[o] else H.l.party) (dealMore b (m == q))).draw m g : ZMod m) ⦄ := by
  subst htt
  obtain ⟨hpl, hseat⟩ := place_of hx
  have hall := packed_allParties ht
  have hpl' : x.place.val < H.l.task.partyList.length := by rw [← hall]; exact hpl
  have hseat' : H.l.task.partyList[x.place.val]'hpl' = H.l.party := by simpa [hall] using hseat
  have hle : (placesOf H.l.task (rowSide sb)).2 ≤ H.l.task.partyList.length := by
    have := placesOf_le_length H.l.task (rowSide sb); rwa [hall] at this
  have hoth := others_places ht sb hpl'
  rw [hseat'] at hoth
  obtain ⟨J, hJ⟩ : ∃ J, J = (List.range' 0 (placesOf H.l.task (rowSide sb)).2).filter (· ≠ x.place.val) := ⟨_, rfl⟩
  rw [← hJ] at hoth
  unfold pairsN at hp
  rw [Nat.sub_zero, ← hJ] at hp
  have hJb : ∀ y ∈ J, y < (placesOf H.l.task (rowSide sb)).2 := by
    intro y hy; rw [hJ] at hy; have := List.mem_range'.1 (List.mem_of_mem_filter hy); omega
  have hJlen : J.length = (othersS H.l.task sb H.l.party).length := by rw [← hoth, List.length_map]
  have hlen : pairs.val.length = J.length := by
    have := congrArg List.length hp; simp only [List.length_map] at this; exact this
  have hJo : ∀ o (ho : o < J.length), H.l.task.partyList[J[o]]'(by
      have := hJb _ (List.getElem_mem ho); omega) =
      (othersS H.l.task sb H.l.party)[o]'(by rw [← hJlen]; exact ho) := by
    intro o ho
    have e := congrArg (·[o]?) hoth
    simp only [List.getElem?_map, List.getElem?_eq_getElem ho, List.getElem?_eq_getElem (show o < (othersS H.l.task sb H.l.party).length by omega),
      Option.map_some, Option.some.injEq] at e
    rw [← e, List.getD_eq_getElem]
  have hpo : ∀ o (ho : o < pairs.val.length), pairOf pairs.val[o] =
      if from_me then (x.place.val, J[o]'(by omega)) else (J[o]'(by omega), x.place.val) := by
    intro o ho
    have e := congrArg (·[o]?) hp
    simp only [List.getElem?_map, List.getElem?_eq_getElem ho, List.getElem?_eq_getElem (show o < J.length by omega),
      Option.map_some, Option.some.injEq] at e
    exact e
  have hdps : ∀ o (ho : o < pairs.val.length), dealPairStream H w b m pairs.val o =
      runStream H.l.task H.runs H.l.party w (if from_me then H.l.party else (othersS H.l.task sb H.l.party)[o]'(by omega))
        (if from_me then (othersS H.l.task sb H.l.party)[o]'(by omega) else H.l.party) (dealMore b (m == q)) := by
    intro o ho
    have e := hpo o ho
    have hJlt : J[o]'(by omega) < (allParties H.l.task).length := by
      rw [hall]; have := hJb _ (List.getElem_mem (show o < J.length by omega)); omega
    unfold dealPairStream
    rw [List.getD_eq_getElem _ _ ho]
    simp only [pairOf, Prod.ext_iff] at e
    cases from_me
    · simp only [Bool.false_eq_true, if_false] at e ⊢
      rw [e.1, e.2, placeParty_eq _ hJlt, placeParty_eq _ hpl, hseat]
      congr 1; simp only [hall]; exact hJo o (by omega)
    · simp only [if_true] at e ⊢
      rw [e.1, e.2, placeParty_eq _ hJlt, placeParty_eq _ hpl, hseat]
      congr 1; simp only [hall]; exact hJo o (by omega)
  refine spec_mono (pk_streams_spec L hm f hx hl hn hw nm hname pairs (pairs_ok ht hx rfl hr64 sb from_me pairs.val (by unfold pairsN; rw [Nat.sub_zero, ← hJ]; exact hp)) D hD
    hbig (fun k hk => by rw [hdps k hk]; exact hu _ (List.getElem_mem _))) ?_
  rintro r ⟨r1, r2, r3⟩
  refine ⟨by rw [r1, hlen, hJlen], r2, fun o ho g hg => ?_⟩
  rw [r3 o (by omega) g hg, hdps o (by omega)]
end Refine.MoulinMajorityFull.Packed
