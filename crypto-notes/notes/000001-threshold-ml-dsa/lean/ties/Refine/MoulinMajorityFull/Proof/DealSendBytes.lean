import Refine.MoulinMajorityFull.Proof.DealGame
import Refine.MoulinMajorityFull.Proof.DealRowsLoops
import Refine.MoulinMajorityFull.Proof.DealSendCode
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem pack_deal (nP nQ : ℕ) (v : Vals) : MoulinMajority.pack [(false, nP), (true, nQ)] v =
    Bits.wrote 44 ((List.range nP).map fun i => (v i).1.val) ++ Bits.wrote 23 ((List.range nQ).map fun i => (v i).2.val) := by
  have e1 : MoulinMajority.pack [(false, nP), (true, nQ)] v = MoulinMajority.pack [(false, nP)] v ++ MoulinMajority.pack [(true, nQ)] (skip (span (false, nP)) v) := by
    simp [MoulinMajority.pack]
  rw [e1, Bits.pack_one, Bits.pack_one]
  simp [Bits.wordsOf, width, span, skip]

theorem row_bytes_entry (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hdealer : x.place.val < dealersEnd H.l.task) {b : Bool} (hk : DealKeys H b) (sent : List ℕ)
    (hsent : ∀ j ∈ sent, j < (allParties H.l.task).length ∧ j ≠ x.place.val)
    (hUns : ∀ j ∈ sent, H.l.task.Unseeded b H.l.party (placeParty H.l.task j H.l.party)) (e0 : ℕ)
    (hc21 : ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ≤ 2 ^ 21 ∧ ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ≤ 2 ^ 21)
    (RP : List (ZMod Moulin.P)) (RQ : List (ZMod q))
    (hlP : RP.length = ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width * (1 + sent.length))
    (hlQ : RQ.length = ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width * (1 + sent.length))
    (hRP : ∀ r < 1 + sent.length, ∀ g < ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width,
      RP.getD (ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width * r + g) 0 =
        rowVal Moulin.P H b x.place.val (seededOf H.l.task (dealSide H.l.task b) x.place.val) sent e0 r g)
    (hRQ : ∀ r < 1 + sent.length, ∀ g < ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width,
      RQ.getD (ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width * r + g) 0 =
        rowVal q H b x.place.val (seededOf H.l.task (dealSide H.l.task b) x.place.val) sent e0 r g)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 1 + sent.length) :
    Bits.wrote 44 ((rowOf (ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width) k RP).map ZMod.val) ++
      Bits.wrote 23 ((rowOf (ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width) k RQ).map ZMod.val) =
      MoulinMajority.pack (dealForm H.l.task b) (H.l.task.plan.entry H.l.task H.l.party H.own b (placeParty H.l.task (sent.getD (k - 1) 0) H.l.party)) := by
  set cP := ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width with hcP
  set cQ := ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width with hcQ
  have hj : sent.getD (k - 1) 0 ∈ sent := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  set j := placeParty H.l.task (sent.getD (k - 1) 0) H.l.party with hjdef
  have hpt : (e0 :: sent.map (pointAt H.l.task)).getD k 0 = G.point j := by
    have hk' : k - 1 < sent.length := by omega
    conv_lhs => rw [show k = (k - 1) + 1 by omega, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map, hjdef, List.getD_eq_getElem _ _ hk',
      placeParty_eq _ (hsent _ (List.getElem_mem hk')).1, pointAt_eq]
  have hent : H.l.task.plan.entry H.l.task H.l.party H.own b j = cut (cP, cQ) (H.own.curve H.l.task H.l.party b (G.point j) +
      nth ((H.own.streams j).1 (.deal b))) := by
    unfold Plan.entry; rw [if_pos (hUns _ hj)]
  unfold dealForm
  rw [hent, pack_deal]
  congr 1
  · congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, rowOf, List.length_take, List.length_drop, hlP]
      have : cP * k + cP ≤ cP * (1 + sent.length) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    · intro g h1 h2
      have hg : g < cP := by simpa using h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      have e := hRP k hk2 g hg
      rw [rowVal_fst ok hx ht hdealer hk sent hsent e0 k g hk2 (lt_of_lt_of_le hg hc21.1), if_neg (by omega), hpt] at e
      unfold rowOf
      rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0, e]
      simp only [cut, if_pos hg]
      rfl
  · congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, rowOf, List.length_take, List.length_drop, hlQ]
      have : cQ * k + cQ ≤ cQ * (1 + sent.length) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    · intro g h1 h2
      have hg : g < cQ := by simpa using h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      have e := hRQ k hk2 g hg
      rw [rowVal_snd ok hx ht hdealer hk sent hsent e0 k g hk2 (lt_of_lt_of_le hg hc21.2), if_neg (by omega), hpt] at e
      unfold rowOf
      rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0, e]
      simp only [cut, if_pos hg]
      rfl

omit X in
theorem sentOf_targets (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (b : Bool) {p : ℕ} (hp : p < (allParties t).length)
    (hd : p < dealersEnd t) :
    (sentOf t b p (placesOf t (dealSide t b)).1 (placesOf t (dealSide t b)).2).map (fun j => placeParty t j (allParties t)[p]) =
      (Field.deal b).targets t (allParties t)[p] := by
  have hpl := placesOf_le_length t (dealSide t b)
  have hle := placesOf_le t (dealSide t b)
  set pa := (placesOf t (dealSide t b)).1
  set pe := (placesOf t (dealSide t b)).2
  have e1 : t.holders b = (List.range' pa (pe - pa)).map (fun j => placeParty t j (allParties t)[p]) := by
    rw [← dealSide_parties, ← placesOf_parties]
    apply List.ext_getElem
    · simp [allParties] at hpl ⊢; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range', List.getElem_take, List.getElem_drop, Nat.one_mul]
      rw [placeParty_eq _ (by simp at h2; omega)]; rfl
  unfold sentOf
  simp only [Field.targets]
  rw [e1, List.filter_map]
  apply congrArg
  apply List.filter_congr
  intro j hj
  simp only [List.mem_range'_1] at hj
  have hjl : j < (allParties t).length := by omega
  rw [Function.comp_apply, placeParty_eq _ hjl]
  exact decide_eq_decide.2 (deals_unseeded ok ht b hp hjl)

omit X in
theorem range_getD (l : List ℕ) : (List.range l.length).map (fun k => l.getD k 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

omit X in
theorem flatMap_rows {α : Type} (l : List ℕ) (F : ℕ → List α) :
    (List.range' 1 l.length).flatMap (fun k => F (l.getD (k - 1) 0)) = l.flatMap F := by
  conv_rhs => rw [← range_getD l]
  rw [List.flatMap_map, List.range'_eq_map_range, List.flatMap_map]
  congr 1; funext k; simp

omit X in
theorem sentOf_mem (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (b : Bool) {p : ℕ} (hp : p < (allParties t).length) {j : ℕ}
    (hj : j ∈ sentOf t b p (placesOf t (dealSide t b)).1 (placesOf t (dealSide t b)).2) :
    j < (allParties t).length ∧ j ≠ p ∧ t.Unseeded b (allParties t)[p] (placeParty t j (allParties t)[p]) := by
  have hpl := placesOf_le_length t (dealSide t b)
  unfold sentOf at hj
  simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hj
  have hjl : j < (allParties t).length := by omega
  refine ⟨hjl, fun e => hj.2.2.2.1 e.symm, ?_⟩
  rw [placeParty_eq _ hjl]
  exact (deals_unseeded ok ht b hp hjl).1 hj.2
end Refine.MoulinMajorityFull
