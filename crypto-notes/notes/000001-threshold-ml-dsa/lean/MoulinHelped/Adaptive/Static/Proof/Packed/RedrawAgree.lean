-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.RedrawAgree`.
import MoulinHelped.Adaptive.Static.Proof.Packed.FlowHands
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawSums
open Moulin MoulinMajority MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Affine)
variable {G : Setup}
namespace Packed.Redraw
variable {t : Task G} {i : Party G} {o o' : PartyState G}
theorem affine_sum {M N ι : Type} [AddCommGroup M] [Module Fp M] [AddCommGroup N] [Module Fp N] {f : M → N} (hf : Check.Affine f)
    (a : M) (s : Finset ι) (z : ι → Fp) (T T' : ι → M) (h : ∀ e ∈ s, f (T' e) = f (T e)) : f (a + ∑ e ∈ s, z e • (T' e - T e)) = f a := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | insert e s he ih =>
    rw [sum_insert he, ← add_assoc, ih _ fun e' h' => h e' (mem_insert_of_mem h'), hf.move, h e (mem_insert_self _ _), sub_self,
      smul_zero, add_zero]
theorem fitOf_move (r : Kp × Kq) (b : Bool) {μ : Vals} (h : points t i o' b = points t i o b + μ) (h4 : 8 ≤ (count t b).1)
    (hμ : ∀ e, (count t b).1 ≤ e → (μ e).1 = 0) (h0 : fitSum ((count t b).1 - 8, (count t b).2 - 32) r μ = 0) :
    fitOf t i r b o' = fitOf t i r b o := by
  simp only [fitOf, h, ← skipL_apply, map_add, cat_add, ← fitSumL_apply]
  simp only [skipL_apply, fitSumL_apply]
  refine add_eq_left.2 (Eq.trans ?_ h0)
  simp only [fitSum]
  congr 2
  · congr 1
    funext e
    simp only [skip, cat]
    refine Prod.ext ?_ ?_
    · simp only [if_neg (by omega : ¬ (count t b).1 - 8 + (place t b 11 - (count t b).1) + e < (count t b).1 - 8)]
      rw [if_neg (by omega)]; congr 3; omega
    · simp
  · refine Prod.ext ?_ ?_ <;> dsimp only
    swap
    · exact sum_congr rfl fun e he => by simp only [cat, if_pos (mem_range.1 he)]
    rw [sum_range_add, sum_eq_zero (s := range (place t b 11 - (count t b).1)) fun e he => ?_, add_zero]
    · exact sum_congr rfl fun e he => by simp only [cat, if_pos (mem_range.1 he)]
    · simp only [cat, skip, Nat.add_sub_cancel_left, if_pos (mem_range.1 he), if_neg (by omega : ¬ (count t b).1 - 8 + e < (count t b).1 - 8)]
      rw [hμ _ (by omega), zero_smul]
theorem plan_free (h : t.slots ≠ 0) (P P' : Plan) : P.roundingMessage t i = P'.roundingMessage t i ∧ P.audit t i = P'.audit t i := by
  have cx (o) : P.nonceMask t i o = P'.nonceMask t i o := by rw [Plan.cx_packed h, Plan.cx_packed h]
  have sh (o) : P.additiveShare t i o = P'.additiveShare t i o := by funext n; simp only [Plan.additiveShare, Plan.weightedMask, cx]
  exact ⟨by funext o; simp only [Plan.roundingMessage, Plan.roundedShare, Plan.weightedMask, cx, sh], by funext o r; simp only [Plan.audit, cx]⟩
end Packed.Redraw
open MoulinHelped.Adaptive.Packed.Redraw
namespace Scene
variable {X : Scene G} {ω ω' : Draw G} {δ : Bool → Vals} {π : Table G} {ε : Party G → Vals} {j : Party G}
variable (hsum : Summed) (hX : X.Packed) (hK : X.Known) (hM : X.Turned δ π ε ω.1 ω'.1) (hs : X.Sound ω) (hF : X.FairK ω ω' δ ε)
include hX hM hF
theorem coins_move (hj : j ∈ X.d.task.parties \ G.corrupt) (hW : j ∈ X.d.task.holders) :
    (∀ n, n + 8 ≤ 32 → ch X.d.task (vals X.d.task j (X.holds ω j)) true n = ch X.d.task (vals X.d.task j (X.holds ω' j)) true n) ∧
    (wide (skip (0, 2816 * X.d.task.candidates + X.d.task.macCount.2 + 16) (Packed.points X.d.task j (X.holds ω j) true))).2 =
      (wide (skip (0, 2816 * X.d.task.candidates + X.d.task.macCount.2 + 16) (Packed.points X.d.task j (X.holds ω' j) true))).2 := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ hj
  refine ⟨fun n hn => congrArg ofCoords (funext fun c => ?_), congrArg coordsq.symm (funext fun c => ?_)⟩
  · simp only [vals, pointsK_eq hh, kept_move hM hj hW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.fst_mul, cut,
      add_assoc, hF.coins.1 (n + c) (by omega), ite_self, mul_zero, add_zero]
  · simp only [skip, pointsK_eq hh, kept_move hM hj hW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add, Prod.snd_mul, cut,
      hF.coins.2, ite_self, mul_zero, add_zero]
include hK
theorem gate_move (hj : j ∈ X.d.task.parties \ G.corrupt) : gate X.d.task (course X.d.task X.d.reply) j (X.holds ω j) =
    gate X.d.task (course X.d.task X.d.reply) j (X.holds ω' j) := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ hj
  have seat : j ∈ dealtTo X.d.task false := mem_seats.2 (mem_sdiff.1 hj).1
  have tf := top_false (t := X.d.task); have tt := top_true (t := X.d.task)
  set y := course X.d.task X.d.reply
  have sw : Shows X.d.task y (X.values ω) (X.values ω') := hF.shows
  let z (s : ℕ) := (Zs X.d.task s (G.point j)).1
  let W := vals X.d.task j (X.holds ω j) +
    ∑ s ∈ range X.d.task.slots, z s • (atSlot X.d.task (X.values ω') s - atSlot X.d.task (X.values ω) s)
  have plain : vals X.d.task j (X.holds ω' j) false = W false := by
    funext n
    simp only [W, vals, pointsK_eq hh, hM.points j hj false seat, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      Prod.fst_add, moveAt, cut, Bool.false_eq_true, if_false, atSlot, smul_eq_mul]
    congr 1
    refine Eq.trans ?_ (sum_congr rfl fun s hs => by
      rw [(values_move hX hM _).2, (slot_div (mem_range.1 hs) n).1, add_sub_cancel_left]).symm
    split_ifs <;> simp [z, Prod.fst_sum]
  have c5 := c₅_congr hK.sized hK.lists (ahead_of_eq plain).1 (ahead_of_eq plain).2 (G.point j)
  have ex : (c₅ X.d.task y (vals X.d.task j (X.holds ω' j)) (G.point j)).x 0 = (c₅ X.d.task y (vals X.d.task j (X.holds ω j)) (G.point j)).x 0 := by
    rw [c5]
    exact affine_sum ((c₅_affine X.d.task y _).1 0) _ _ _ _ _ fun s hs => by
      rw [(c₅_point _ y _ 0 _ (slotAt s)).1, (c₅_point _ y _ 0 (G.point j) (slotAt s)).1]
      exact (sw.2.2.1 s (mem_range.1 hs)).1
  have ey : (c₅ X.d.task y (vals X.d.task j (X.holds ω' j)) (G.point j)).y 0 = (c₅ X.d.task y (vals X.d.task j (X.holds ω j)) (G.point j)).y 0 := by
    rw [c5]
    exact affine_sum ((c₅_affine X.d.task y _).2.1 0) _ _ _ _ _ fun s hs => sub_eq_zero.1
      ((c₅_point _ y _ _ _ (slotAt s)).2.trans (sub_eq_zero.2 (sw.2.2.1 s (mem_range.1 hs)).2))
  have fp : fitOf X.d.task j y.r₀ false (X.holds ω' j) = fitOf X.d.task j y.r₀ false (X.holds ω j) := by
    refine fitOf_move _ _ (by rw [pointsK_eq hh, pointsK_eq hh, hM.points j hj false seat]) (by omega)
      (fun e he => by simp only [moveAt, cut, if_neg (not_lt.2 he)]) ?_
    have e : moveAt X.d.task δ false (G.point j) = ∑ s ∈ range X.d.task.slots, Zs X.d.task s (G.point j) •
        cut (count X.d.task false) fun n => δ false (X.d.task.slots * n + s) := by
      simp only [moveAt, Bool.false_eq_true, if_false, ← cutL_apply, ← map_smul, ← map_sum]
      congr 1; funext n; simp [Finset.sum_apply]
    rw [e, ← fitSumL_apply, map_sum]
    exact sum_eq_zero fun s hs => by rw [map_smul, fitSumL_apply]; exact (congrArg _ (hF.plain s (mem_range.1 hs))).trans (smul_zero _)
  simp only [gate, ex, ey, fp]
  split_ifs with hW
  swap
  · rfl
  have kept : vals X.d.task j (X.holds ω' j) true =
      (vals X.d.task j (X.holds ω j) + (vanishing X.d.task.committee j).1 • (X.values ω' - X.values ω)) true := funext (valsK_kept hX hM hj hW)
  have fk : fitOf X.d.task j y.r₀ true (X.holds ω' j) = fitOf X.d.task j y.r₀ true (X.holds ω j) :=
    fitOf_move _ _ (by rw [pointsK_eq hh, pointsK_eq hh, kept_move hM hj hW]) (by omega)
      (fun e he => by simp only [Pi.smul_apply, smul_eq_mul, Prod.fst_mul, cut, if_neg (not_lt.2 he), mul_zero])
      (by rw [← fitSumL_apply, map_smul, fitSumL_apply, hF.kept, smul_zero])
  have a := c₅'_affine X.d.task y
  have s := sw.2.2.2
  rw [c₅'_congr hK.sized hK.lists (ahead_of_eq kept).1 (ahead_of_eq kept).2, fk, (a.1 0).move, (a.2.1 0).move, a.2.2.move, s.1, s.2.1, s.2.2]
  simp only [sub_self, smul_zero, add_zero]
theorem field_moveK (hj : j ∈ X.d.task.parties \ G.corrupt) : X.P.roundingMessage X.d.task j (X.holds ω j) = X.P.roundingMessage X.d.task j (X.holds ω' j) := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ hj
  simp only [Plan.roundingMessage]
  split_ifs with hR
  swap
  · rfl
  have hj' := mem_sdiff.2 ⟨hR, (mem_sdiff.1 hj).2⟩
  have cap := hK.sized.units.2.2.2.2.2.2
  funext n
  simp only [cut, Nat.not_lt_zero, if_false]
  split_ifs with lt
  swap
  · rfl
  have e := (round_moveK hX hM hK.sized hj' (n := n) (by omega)).2
  refine Prod.ext rfl ?_
  simp only [Pi.add_apply, Pi.sub_apply, ofQ, Prod.snd_add, Prod.snd_sub] at e ⊢
  linear_combination -e - hF.field j hj' n lt
omit hK in
theorem audit_moveK (hj : j ∈ X.d.task.parties \ G.corrupt) :
    X.P.audit X.d.task j (X.holds ω j) (X.d.reply 3) = X.P.audit X.d.task j (X.holds ω' j) (X.d.reply 3) := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ hj
  have h3 : #(X.d.reply 3).audited = X.d.task.audits := (hX.goes 3 (by omega)).1
  simp only [Plan.audit, Message.mk.injEq, true_and, and_true]
  constructor
  · refine congrArg (cut _) (funext fun g => sum_congr rfl fun n hn' => ?_)
    have lt : n / 2816 < ((X.d.reply 3).audited.sort (· ≤ ·)).length := by
      have := mem_range.1 (mem_filter.1 hn').1
      rw [length_sort, h3]; omega
    have mem : ((X.d.reply 3).audited.sort (· ≤ ·)).getD (n / 2816) 0 ∈ (X.d.reply 3).audited := by
      rw [List.getD_eq_getElem _ _ lt]; exact (mem_sort _).1 (List.getElem_mem lt)
    by_cases hW : j ∈ X.d.task.holders
    · rw [cx_move hX hM hj hW, Pi.add_apply, Pi.smul_apply, (hF.audited _ mem).1 _ (Nat.mod_lt _ (by omega)), smul_zero, add_zero]
    · have zero (o : PartyState G) : Packed.points X.d.task j o true = 0 := if_neg (mt mem_seats.1 hW)
      simp only [Plan.cx_packed hX.ok.packed, nonceMask, zero]
  · funext c
    split_ifs with h
    · simp only [dith_eq hh]; split_ifs
      · rw [(hF.audited c h.2).2 j]
      · rfl
    · rfl
include hsum hs
theorem same_moveK : X.Same ω ω' := fun j hh s hs' => by
  have hj : j ∈ X.d.task.parties \ G.corrupt := honestK hX ▸ hh
  rw [hX.sent] at hs'
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hs'
  have sh (n) (hn : n ∈ Icc 3 11) := showing_move hX hK hM hs hF hj hn
  have base (x : PartyState G → Vals) (h : j ∈ X.d.task.holders → x (X.holds ω j) = x (X.holds ω' j)) :
      (listSent j X.d.task.dealers.toFinset ∅ x).body (X.holds ω j) = (listSent j X.d.task.dealers.toFinset ∅ x).body (X.holds ω' j) := by
    simp only [listSent]
    split_ifs with hD
    · rw [h (hK.sized.sizes.2.2.2.2.2.2.2.1 hD)]
    · rfl
  have free := plan_free (i := j) hX.ok.packed X.d.task.plan X.P
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l]
  · have e (ω : Draw G) : (fun b => entry X.d.task j (X.holds ω j) b) = (fun b => entry X.d.task j (X.crew.holds ω.1 j) b) ∧
        toldCovers X.d.task j (X.holds ω j) = toldCovers X.d.task j (X.crew.holds ω.1 j) := by rw [holds, if_pos hh]; exact ⟨rfl, rfl⟩
    simp only [sentAt_two, (e _).1, (e _).2, hM.entry j hj, (covers_move hX hK hM hs hF hj).1]
  · have e (o : PartyState G) : covered X.d.task j {} 3 (showsAt X.d.task {} 3) o =
        covered X.d.task j (X.d.reply 3) 3 (showsAt X.d.task (X.d.reply 3) 3) o := by
      simp only [covered, showsAt, coverOf_cases, if_true, Nat.reduceEqDiff, false_and, or_self, if_false]
    simp only [sentAt_three, free.1, field_moveK hX hK hM hF hj, e, sh 3 (by simp)]
  · simp only [sentAt_show l l', free.2, audit_moveK hX hM hF hj, sh n (mem_Icc.2 ⟨by omega, by omega⟩), u_move hsum hX hK hM hs hF hj]
  · simp only [sentAt_eleven, sh 11 (by simp)]
  · rw [sentAt_twelve]
    exact base _ fun hW => by
      rw [(coins_move hX hM hF hj hW).1 0 (by omega), (coins_move hX hM hF hj hW).1 8 (by omega), (coins_move hX hM hF hj hW).2]
  · rw [sentAt_thirteen]; exact c2_move hsum hX hK hM hs hF hj
  · rw [sentAt_fourteen]; exact base _ fun hW => by rw [(coins_move hX hM hF hj hW).1 16 (by omega)]
  · rw [sentAt_fifteen]; exact c4_move hsum hX hK hM hs hF hj
  · rw [sentAt_sixteen]; exact base _ fun hW => by rw [(coins_move hX hM hF hj hW).1 24 (by omega)]
  · simp only [sentAt_seventeen, listSent, gate_move hX hK hM hF hj]
  · rw [sentAt_lock l]
end Scene
end MoulinHelped.Adaptive
