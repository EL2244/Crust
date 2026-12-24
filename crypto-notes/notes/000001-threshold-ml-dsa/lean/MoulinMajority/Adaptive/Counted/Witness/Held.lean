import MoulinMajority.Adaptive.Counted.Witness.AlikeBase
import MoulinMajority.Adaptive.Static.Proof.AlgSeats
/-! # A party's values do not move when what it holds is trimmed -/
noncomputable section
namespace MoulinMajority.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Front
variable {G : Setup} {t : Task G} {i j : Party G} (P : Plan) (o : PartyState G) (b : Bool)

theorem held_streams (h : j ∈ participants t) : (held t o).streams j = o.streams j := if_pos h
theorem held_received (h : j ∈ participants t) {n : ℕ} (hn : n < 2 ^ 22) : (held t o).received b j n = o.received b j n :=
  (congrFun (if_pos h) n).trans (head_at _ hn)
theorem held_dither {c : ℕ} (h : c < 64) : (held t o).dither c = o.dither c := if_pos h
theorem joins_party (h : j ∈ t.parties) : j ∈ participants t := mem_participants.2 (.inl h)
theorem joins_rounder (h : j ∈ t.rounders) : j ∈ participants t := joins_party ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h)))
theorem joins_dealer (h : j ∈ t.dealers) : j ∈ participants t := by
  cases t
  exacts [joins_party ((mem_sort _).1 (List.mem_of_mem_take h)), joins_party ((mem_sort _).1 (List.mem_of_mem_take h)), joins_party ((mem_sort _).1 h)]
theorem joins_holder {b} (h : j ∈ t.holders b) : j ∈ participants t := by
  unfold Task.holders at h
  split_ifs at h
  exacts [joins_party ((mem_sort _).1 h), mem_participants.2 (.inr ((mem_sort _).1 h)), joins_dealer h]
theorem held_padOver {s : Finset (Party G)} (hs : ∀ j ∈ s, j ∈ participants t) (i u) : padOver i s (held t o).streams u = padOver i s o.streams u := by
  unfold padOver
  rw [sum_congr rfl fun j hj => by rw [held_streams o (hs j (mem_of_mem_erase hj))]]
theorem held_padded (i n m x) : (held t o).padded t i n m x = o.padded t i n m x := by
  simp only [PartyState.padded, held_padOver o fun j h => joins_dealer (List.mem_toFinset.1 h)]
theorem held_curve (i x) : (held t o).curve t i b x = o.curve t i b x := by
  unfold PartyState.curve through
  refine sum_congr rfl fun j hj => ?_
  have := List.mem_rotate.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
  beta_reduce
  rw [held_streams o (by split_ifs at this; exacts [joins_dealer this, joins_holder this])]
theorem held_entry (i) : P.entry t i (held t o) b = P.entry t i o b := funext fun j => by
  unfold Plan.entry
  split_ifs with h
  · rw [held_curve, held_streams o (joins_holder h.2.1)]
  · rfl
theorem cut_congr {m : ℕ × ℕ} {x y : Vals} (h₁ : m.1 ≤ 2 ^ 22) (h₂ : m.2 ≤ 2 ^ 22) (h : ∀ n < 2 ^ 22, x n = y n) : MoulinMajority.cut m x = MoulinMajority.cut m y :=
  funext fun n => by
    unfold MoulinMajority.cut
    by_cases c : n < 2 ^ 22
    · rw [h n c]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem held_points (h : (P.count t b).1 ≤ 2 ^ 22 ∧ (P.count t b).2 ≤ 2 ^ 22) (i) : P.points t i (held t o) b = P.points t i o b := by
  unfold Plan.points Plan.outputs
  split_ifs
  · refine cut_congr h.1 h.2 fun n hn => sum_congr rfl fun j hj => congrArg _ ?_
    have s := joins_dealer (List.mem_toFinset.1 hj)
    beta_reduce
    rw [held_curve, held_streams o s]
    split_ifs
    exacts [rfl, by rw [Pi.sub_apply, Pi.sub_apply, held_received o b s ((Nat.div_le_self ..).trans_lt hn)], rfl]
  · rfl
theorem wide_near {x y : Vals} (h : ∀ k < 16, x k = y k) : wide x = wide y := by
  simp only [wide]
  congr 2 <;> funext c <;> rw [h c (by omega)]
theorem dealers_many (hG : G.Fit) (ht : t.Ok) : t.dealers.toFinset ⊆ G.members t.committee ∧ t.f + 1 ≤ #t.dealers.toFinset := by
  let _ := Bad.of (G := G) ∅
  have := dealers_card hG ht; have := parties_many hG ht
  exact ⟨(dealers_subset t).trans ht.1, by split_ifs at * <;> omega⟩
theorem alike_openCoin (hG : G.Fit) (ht : t.Ok) (i) {x x' : PartyState G → Vals} (h : ∀ o, x' (held t o) = x o) :
    Front.Alike t (held t) (fun y y' => y' = y) (openCoin t i x) (openCoin t i x') :=
  Front.Alike.bind (fun l _ e => e ▸ (alike_fitted_heads hG (dealers_many hG ht).1 (dealers_many hG ht).2 (fun _ m => joins_dealer (List.mem_toFinset.1 m)) l).map
    fun _ _ u => wide_near fun k hk => by rw [u 0 (Nat.zero_le _), head_at _ (by omega)]) (alike_listing i _ _ h)
variable {P o} (hn : P.nonceMask t i (held t o) = P.nonceMask t i o)
include hn
theorem held_rounding (hc : t.candidates ≤ 64) : P.roundingMessage t i (held t o) = P.roundingMessage t i o := by
  have p := held_padOver o (fun j h => joins_rounder (t := t) h) i .rounding
  have a : P.additiveShare t i (held t o) = P.additiveShare t i o := funext fun n => by simp only [Plan.additiveShare, Plan.weightedMask, hn, p]
  simp only [Plan.roundingMessage, Plan.weightedMask, Plan.roundedShare, hn, p, a]
  split_ifs
  · funext n
    simp only [MoulinMajority.cut, Nat.not_lt_zero, if_false]
    split_ifs with c
    · simp only [Pi.add_apply, Pi.sub_apply, ofQ, held_dither o (show n / 2816 < 64 by omega)]
    · rfl
  · rfl
theorem held_audit (ha : t.audits ≤ 32) {r : Broadcast G} (hr : r.audited ⊆ range 64) : P.audit t i (held t o) (trimmed t r) = P.audit t i o r := by
  unfold Plan.audit
  rw [hn]
  congr 1
  · funext g
    by_cases hg : g < 40
    · simp only [MoulinMajority.cut]
      rw [filter_congr (p := fun n => (trimmed t r).rows g n) (q := fun n => r.rows g n) fun n h => decide_eq_true_iff.trans
        ((and_iff_right hg).trans (and_iff_right (show n < 2 ^ 17 by have := mem_range.1 h; omega)))]
      rfl
    · simp only [MoulinMajority.cut, if_neg hg]
  · funext c
    exact ite_congr rfl (fun h => congrArg some (held_dither o (mem_range.1 (hr h.2)))) fun _ => rfl
end MoulinMajority.Adaptive.Counted.Witness
