-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.RedrawMoved`.
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawTurn
import MoulinHelped.Adaptive.Static.Proof.Redraw.Moved
open MoulinMajority MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}
theorem Packed.Redraw.moveAt_true (t : Task G) (δ : Bool → Vals) (j : Party G) :
    moveAt t δ true (G.point j) = vanishing t.committee j • cut (count t true) (δ true) := by
  rw [moveAt, if_pos rfl, ← cutL_apply, map_smul]; rfl
theorem Packed.Redraw.mem_seats {t : Task G} {j : Party G} {b : Bool} : j ∈ dealtTo t b ↔ j ∈ if b then t.holders else t.parties := mem_sort _
namespace Scene
variable {X : Scene G} {ω ω' : Draw G} {δ : Bool → Vals} {π : Table G} {ε : Party G → Vals} {j : Party G}
def dealtK (X : Scene G) (ω : Draw G) (b : Bool) (e : ℕ) : Vals := through G.point (core X.d.task b) (X.on ω.1 b) e
abbrev along (X : Scene G) (ω : Draw G) : ℕ → Dealt := Packed.along X.d.task (X.on ω.1)
theorem pointsK_eq (hj : j ∈ X.d.task.honest) (b : Bool) : Packed.points X.d.task j (X.holds ω j) b = X.on ω.1 b j := by
  rw [holds, if_pos hj]; rfl
variable (hX : X.Packed) (hM : X.Turned δ π ε ω.1 ω'.1)
include hX
theorem honestK : X.d.task.honest = X.d.task.parties \ G.corrupt := honest_eq (Task.new_packed hX.ok.packed)
theorem coreK (b : Bool) {j : Party G} (hj : j ∈ core X.d.task b) : j ∈ dealtTo X.d.task b ∧ j ∈ X.d.task.parties \ G.corrupt :=
  have m := mem_sdiff.1 ((core_facts hX.ok b).1 hj)
  ⟨List.mem_toFinset.1 m.1, mem_sdiff.2 ⟨seats_sub b m.1, m.2⟩⟩
theorem through_core (b : Bool) (e : ℕ) : through G.point (core X.d.task b) (X.pointsK ω b) e = X.dealtK ω b e :=
  sum_congr rfl fun j hj => by rw [pointsK, pointsK_eq (honestK hX ▸ (coreK hX b hj).2)]
theorem values_eq : X.values ω = Packed.values X.d.task (X.on ω.1) := by
  funext b n; simp only [values, Packed.values, through_core hX]; rfl
theorem curvesK (ω : Draw G) : Curves X.d.task (X.along ω) (X.values ω) :=
  values_eq hX ▸ curves_values hX.ok _
theorem values_true (n : ℕ) : X.values ω true n = (X.dealtK ω true 0 n).1 := by rw [values_eq hX]; rfl
include hM
theorem dealtK_move (b : Bool) (e : ℕ) : X.dealtK ω' b e = X.dealtK ω b e + moveAt X.d.task δ b e := by
  have c := core_facts hX.ok b
  have inj := (point_injOn_old hX.ok).mono (coe_subset.2 fun j hj => (mem_sdiff.1 (coreK hX b hj).2).1)
  rw [← through_deg inj (fun j _ => (point_le hX.ok.setup j).2) c.2.ge (moveAt_deg hX.ok.setup hX.ok δ b) e,
    dealtK, dealtK, through, through, through, ← sum_add_distrib]
  exact sum_congr rfl fun j hj => by rw [hM.points j (coreK hX b hj).2 b (coreK hX b hj).1, smul_add]
theorem along_move (e : ℕ) (b : Bool) (n : ℕ) : X.along ω' e b n = X.along ω e b n + (moveAt X.d.task δ b e n).1 :=
  congrArg (fun v : Vals => (v n).1) (dealtK_move hX hM b e)
theorem along_corrupt {c : Party G} (hc : c ∈ X.d.task.parties ∩ G.corrupt) : X.along ω' (G.point c) = X.along ω (G.point c) := by
  funext b n
  rw [along_move hX hM, moveAt_corrupt hX.ok.setup δ b
    (mem_inter.2 ⟨old_subset hX.ok.task (mem_inter.1 hc).1, (mem_inter.1 hc).2⟩)]
  exact add_zero _
theorem values_move (n : ℕ) : X.values ω' true n = X.values ω true n + (cut (count X.d.task true) (δ true) n).1 ∧
    X.values ω' false n = X.values ω false n + if n / X.d.task.slots < (count X.d.task false).1 then (δ false n).1 else 0 := by
  have k : n % X.d.task.slots < X.d.task.slots := Nat.mod_lt _ (Nat.pos_of_ne_zero hX.ok.packed)
  refine ⟨by rw [values_true hX, values_true hX, dealtK_move hX hM, moveAt_zero]; rfl, ?_⟩
  have e (ω : Draw G) : X.values ω false n = X.along ω (slotAt (n % X.d.task.slots)) false (n / X.d.task.slots) := by rw [values_eq hX]; rfl
  rw [e, e, along_move hX hM, moveAt_slot hX.ok.setup hX.ok δ k]
  simp only [cut, Nat.div_add_mod]
omit hX in
theorem kept_move (hj : j ∈ X.d.task.parties \ G.corrupt) (hW : j ∈ X.d.task.holders) :
    X.on ω'.1 true j = X.on ω.1 true j + vanishing X.d.task.committee j • cut (count X.d.task true) (δ true) := by
  rw [hM.points j hj true (Redraw.mem_seats.2 hW), Redraw.moveAt_true]
theorem valsK_kept (hj : j ∈ X.d.task.parties \ G.corrupt) (hW : j ∈ X.d.task.holders) (n : ℕ) : vals X.d.task j (X.holds ω' j) true n =
    (vals X.d.task j (X.holds ω j) + (vanishing X.d.task.committee j).1 • (X.values ω' - X.values ω)) true n := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ hj
  simp only [vals, pointsK_eq hh, kept_move hM hj hW, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, (values_move hX hM n).1,
    smul_eq_mul, Prod.fst_add, Prod.fst_mul, add_sub_cancel_left]
theorem cx_move (hj : j ∈ X.d.task.parties \ G.corrupt) (hW : j ∈ X.d.task.holders) : X.P.nonceMask X.d.task j (X.holds ω' j) =
    X.P.nonceMask X.d.task j (X.holds ω j) + vanishing X.d.task.committee j • Redraw.cxMove X.d.task (δ true) := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ hj
  funext n
  simp only [Plan.cx_packed hX.ok.packed, nonceMask, pointsK_eq hh, kept_move hM hj hW, Redraw.cxMove, Redraw.cxAt, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.ext_iff, and_self]

theorem round_moveK (hS : Sized X.d.task) (hj : j ∈ X.d.task.rounders \ G.corrupt) {n : ℕ} (lt : n < 2 ^ 21) :
    X.P.additiveShare X.d.task j (X.holds ω' j) n = X.P.additiveShare X.d.task j (X.holds ω j) n + (if j = X.h then (Redraw.cxMove X.d.task (δ true) n).1 else 0) + (X.lean ε j n).1 ∧
    (padOver j X.d.task.rounders (X.holds ω' j).streams .rounding n - X.P.weightedMask X.d.task j (X.holds ω' j) n).2 =
      (padOver j X.d.task.rounders (X.holds ω j).streams .rounding n - X.P.weightedMask X.d.task j (X.holds ω j) n).2 -
        (if j = X.h then (Redraw.cxMove X.d.task (δ true) n).2 else 0) + (X.lean ε j n).2 := by
  have W : j ∈ X.d.task.holders := hS.sizes.2.2.2.2.2.2.2.1 (hS.sizes.2.2.2.2.2.2.2.2.1 (mem_sdiff.1 hj).1)
  have ho := mem_sdiff.2 ⟨X.d.task.holders_subset W, (mem_sdiff.1 hj).2⟩
  have hh : j ∈ X.d.task.honest := honestK hX ▸ ho
  have one := rounder_weights hX.ok.setup hX.ok.task (Task.new_packed hX.ok.packed)
  simp only [Plan.additiveShare, Plan.weightedMask, keys_eq hh, hM.round j hj, cx_move hX hM ho W,
    Pi.add_apply, against_apply _ _ _ _ lt, Pi.smul_apply, smul_eq_mul]
  by_cases e : j = X.h
  · subst e
    rw [← add_sum_erase _ _ hj] at one
    have one1 := congrArg Prod.fst one; have one2 := congrArg Prod.snd one
    simp only [Prod.fst_add, Prod.fst_sum, Prod.snd_add, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one] at one1 one2
    simp only [if_true, lean, roundMoveK, Pi.neg_apply, Finset.sum_apply, Pi.add_apply, sum_add_distrib, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.fst_mul, Prod.snd_mul, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_sum, Prod.snd_sum, ← sum_mul]
    constructor
    · linear_combination (Redraw.cxMove X.d.task (δ true) n).1 * one1
    · linear_combination -(Redraw.cxMove X.d.task (δ true) n).2 * one2
  · simp only [e, if_false, lean, roundMoveK, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.snd_sub]
    constructor <;> ring

omit hX hM
def outOnK (X : Scene G) (v : Dealt) (x : Vals) : OutputShares := fun z k => ((outs X.d.task X.d.reply).shared z k v, match z with
  | .nonce τ => if (coinOf X.d.task X.d.reply τ).isSome ∧ k < 2816 then (x (2816 * candidateOf X.d.task (X.d.reply 3) τ + k)).2 else 0
  | .macKeys => if k < X.d.task.macCount.2 then (x (2816 * X.d.task.candidates + k)).2 else 0
  | _ => 0)
variable (sh : Shaped X.d.task X.d.reply)
include hX
theorem out_eq (j : Party G) (o : PartyState G) : X.κ.out j o = X.outOnK (vals X.d.task j o) (Packed.points X.d.task j o true) := by
  rw [hX.out]; funext z k; cases z <;> rfl
include sh
theorem totals_eqK (ω : Draw G) : X.totals ω = X.outOnK (X.values ω) (X.dealtK ω true 0) := by
  funext z k
  have hn := Task.new_packed hX.ok.packed
  have c := core_facts hX.ok true
  have inj := (point_injOn_old hX.ok).mono (coe_subset.2 fun j hj => (mem_sdiff.1 (coreK hX true hj).2).1)
  have one := weights_sum (card_pos.1 (by omega : 0 < #(core X.d.task true))) inj (fun j _ => (point_le hX.ok.setup j).2) 0
  have pts : ∀ j ∈ core X.d.task true, Packed.points X.d.task j (X.holds ω j) true = X.on ω.1 true j := fun j hj =>
    pointsK_eq (honestK hX ▸ (coreK hX true hj).2) true
  have least : (((X.d.task.holders \ G.corrupt).sort (· ≤ ·)).take (X.d.task.f + 1)).toFinset = core X.d.task true := by
    rw [(core_true hX.ok).1, core_total (X.d.task.after_new.trans hn) (hX.ok.task.after hX.ok.setup), Task.after_old, Task.after_f]
  simp only [totals, hn, ne_eq, not_true, and_false, if_false, secretOf, least, through,
    Finset.sum_apply, Pi.smul_apply, out_eq hX, smul_eq_mul, outOnK]
  refine Prod.ext ?_ ?_
  · have c := (read_affine ((outs X.d.task X.d.reply).shared z k)).comb (core X.d.task true)
      (fun j => (weight G.point (core X.d.task true) j 0).1) (by rw [← Prod.fst_sum, one]; rfl) fun j => vals X.d.task j (X.holds ω j)
    simp only [read, smul_eq_mul] at c
    simp only [Prod.fst_sum, Prod.fst_mul, ← c]
    refine sh.outs z k _ _ fun n _ _ => ?_
    rw [values_true hX]
    simp only [dealtK, through, Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, vals]
    exact sum_congr rfl fun j hj => by rw [pts j hj]
  · simp only [Prod.snd_sum, Prod.snd_mul]
    cases z <;> simp only [mul_zero, sum_const_zero]
    all_goals
      split_ifs
      · simp only [dealtK, through, Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, smul_eq_mul, Prod.snd_mul]
        exact sum_congr rfl fun j hj => by rw [pts j hj]
      · simp
include hM
theorem out_moveK (hj : j ∈ X.d.task.parties \ G.corrupt) (hW : j ∈ X.d.task.holders) (z : Output) : X.κ.out j (X.holds ω' j) z =
    X.κ.out j (X.holds ω j) z + vanishing X.d.task.committee j • (X.totals ω' z - X.totals ω z) := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ hj
  funext k
  simp only [totals_eqK hX sh, out_eq hX, outOnK, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · have c := (read_affine ((outs X.d.task X.d.reply).shared z k)).move (vals X.d.task j (X.holds ω j)) (X.values ω) (X.values ω')
      (vanishing X.d.task.committee j).1
    simp only [read, smul_eq_mul] at c
    simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_sub, ← c]
    exact sh.outs z k _ _ fun n _ _ => valsK_kept hX hM hj hW n
  · simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_sub]
    cases z <;> simp only [sub_zero, mul_zero, add_zero]
    all_goals
      split_ifs
      · simp [pointsK_eq hh, kept_move hM hj hW, dealtK_move hX hM, moveAt_zero]
      · simp
theorem takes_backK (hj : j ∈ X.d.task.enters) : X.takes ω 0 j = X.takes ω' (X.added ω' (X.totals ω) (-π)) j := by
  have hh := X.d.task.enters_subset hj
  have ho : j ∈ X.d.task.parties \ G.corrupt := honestK hX ▸ hh
  have hW : j ∈ X.d.task.holders := by simpa [Task.new_packed hX.ok.packed] using (mem_sdiff.1 hj).1
  have aim (z : Output) : shiftTo X.d.task (X.totals ω') (X.totals ω) j z = vanishing X.d.task.committee j • (X.totals ω z - X.totals ω' z) := by
    obtain ⟨S, key, K, k, w, T, e⟩ := Task.packed hX.ok.packed
    rw [e]; rfl
  have hn := Task.new_packed hX.ok.packed
  have hW' : j ∈ X.d.task.holders \ G.corrupt := mem_sdiff.2 ⟨hW, (mem_sdiff.1 ho).2⟩
  have pads : X.pads j = X.d.task.holders \ G.corrupt := pads_old (by rw [hn]; exact notMem_empty j)
  have neg : padOver j (X.d.task.holders \ G.corrupt) (fun i => ((-π) j i, (-π) i j)) .online =
      -padOver j (X.d.task.holders \ G.corrupt) (fun i => (π j i, π i j)) .online := by
    simp only [padOver, if_pos hW', Pi.neg_apply, nth_neg_fun, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> rfl
  funext z
  simp only [takes, carried, added, Pi.add_apply, Pi.zero_apply, keys_eq hh, Task.side_of_new hn, pads, hM.late j hW', out_moveK hX hM sh ho hW, aim, neg,
    Pi.single_apply, smul_sub]
  split_ifs <;> abel
end Scene
end MoulinHelped.Adaptive
