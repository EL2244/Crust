import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallDefs
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreStopCore
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMark
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (corrupt_at ok_bears lookup_of_mem lookup_mem)
variable {w : Both W} {m : ℕ} {j : Party G}
namespace Both
section
variable [Bad]
/-- The record of a standing party holds its seal among the set that the books compute. -/
theorem Inv.among (h : w.Inv m) {l v k f} (hk : k ∉ G.corrupt) (e : w.B.formed.lookup (l, v, k) = some f) : ∃ y, w.Held l v k (among f l) f.seat.ring y := by
  cases l with
  | view =>
    obtain ⟨o, r, H, a, -, -, sn, -, -, fo, -, -, fp, sh, -, -, hd, -⟩ := h.records.view v k f hk e
    have b : f.seat.proc.memory.batch.isSome := by
      have := (Sent.stage a.2.2.1 (a.1 ▸ a.2.2.2.1) sn).2.2.2.2.1
      rcases sh.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
      · rw [e] at this; cases this
      · rw [e]; rfl
    have : f.seat.proc.depth = H.length + 1 + 1 := by simp [Proc.depth, b, fp]
    exact ⟨_, by rw [Moves.among, fo.1, this, fo.2.2]; exact hd⟩
  | failed =>
    obtain ⟨o, u, H, -, -, -, -, -, -, -, fo, -, hd, -⟩ := h.records.fail v k f hk e
    exact ⟨_, by rw [Moves.among, fo.1, fo.2.2]; exact hd⟩
/-- The record of a standing party is free once its own key is out. -/
theorem Inv.free (h : w.Inv m) (A : w.s.seen.Apart) {l v k f} (hk : k ∉ G.corrupt) (e : w.B.formed.lookup (l, v, k) = some f) :
    w.B.Free ((l, v, k), f) ↔ w.B.Out l v (Moves.among f l) k f.seat.ring := by
  cases l with
  | view => rfl
  | failed =>
    obtain ⟨o, u, H, a, bt, rfl, -, -, -, -, fo, -⟩ := h.records.fail v k f hk e
    have mem : k ∈ o.t.parties := everyone_batch bt ▸ a.2.2.2.1
    show w.B.Whole .failed o.x.rid f.seat.proc.t.parties ↔ w.B.Out .failed o.x.rid f.seat.proc.t.parties k f.seat.ring
    rw [fo.1]
    refine ⟨fun c => let ⟨_, e', c⟩ := c k (mem_sdiff.2 ⟨mem, hk⟩); Option.mem_unique e' e ▸ c, fun c i mi => ?_⟩
    have all (i) (mi : i ∈ o.t.parties \ G.corrupt) : w.B.Gave .failed o.x.rid i := by
      by_cases q : i = k
      · rw [q, Books.Gave, e]; rfl
      · obtain ⟨x, ex, -⟩ := c i (by simp only [mem_sdiff, mem_erase] at mi ⊢; exact ⟨⟨q, mi.1⟩, mi.2⟩)
        rw [Books.Gave, ex]; rfl
    obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (all i mi)
    obtain ⟨o', _, _, a', bt', e', -, -, -, -, fo', -⟩ := h.records.fail _ i x (mem_sdiff.1 mi).2 ex
    refine ⟨x, ex, ?_⟩
    rw [fo'.2.2, ← e']
    exact (Fair.out h A (h.fair _) a' bt').2 fun q mq => e' ▸ all q (mem_sdiff.2 ⟨mem_of_mem_erase (mem_sdiff.1 mq).1, (mem_sdiff.1 mq).2⟩)
/-- A record that is not free is held. -/
theorem Inv.shut_held (h : w.Inv m) (A : w.s.seen.Apart) {l v k f} (hk : k ∉ G.corrupt) (e : w.B.formed.lookup (l, v, k) = some f) (n : ¬ w.B.Free ((l, v, k), f)) :
    (w.s.held.lookup (l, v, k)).isSome := by
  obtain ⟨y, -, u | u⟩ := h.among hk e
  · rw [u]; rfl
  · exact (n ((h.free A hk e).2 (h.seals.out.1 u.2))).elim
end
theorem Falls.chest (h : w.Falls m j) : w.B.chest = w.s.toChest := 
  letI := OnBytes.Core.at' w.F; h.inv.static.chest
/-- After the fall too, the record of a standing party is free once its own key is out. -/
theorem Falls.free (h : w.Falls m j) {l v k f} (hk : k ∉ w.F ++ [j]) (e : w.B.formed.lookup (l, v, k) = some f) :
    @Books.Free G W w.B (OnBytes.Core.at' (w.F ++ [j])) ((l, v, k), f) ↔ @Mid.Out G w.s (OnBytes.Core.at' (w.F ++ [j])) l v (among f l) k f.seat.ring := by
  let _ := OnBytes.Core.at' w.F
  have I := h.inv
  have down {i} (c : i ∉ @Setup.corrupt (OnBytes.Core.at' (w.F ++ [j])) G) : i ∉ G.corrupt := fun u => c (corrupt_at.2 (List.mem_append_left _ (corrupt_at.1 u)))
  have hk' := mt corrupt_at.1 hk
  have out {S κ} : @Books.Out G W w.B (OnBytes.Core.at' (w.F ++ [j])) l v S k κ ↔ @Mid.Out G w.s (OnBytes.Core.at' (w.F ++ [j])) l v S k κ :=
    forall₂_congr fun _ _ => I.seals.met.symm
  refine Iff.trans ?_ out
  cases l with
  | view => rfl
  | failed =>
    obtain ⟨o, u, H, a, bt, rfl, -, -, -, -, fo, -⟩ := I.records.fail v k f (down hk') e
    have mem : k ∈ o.t.parties := everyone_batch bt ▸ a.2.2.2.1
    show @Books.Whole G W w.B (OnBytes.Core.at' (w.F ++ [j])) .failed o.x.rid f.seat.proc.t.parties ↔
      @Books.Out G W w.B (OnBytes.Core.at' (w.F ++ [j])) .failed o.x.rid f.seat.proc.t.parties k f.seat.ring
    rw [fo.1]
    refine ⟨fun c => let ⟨_, e', c⟩ := c k (mem_sdiff.2 ⟨mem, hk'⟩); Option.mem_unique e' e ▸ c, fun c i mi => ?_⟩
    have all (i) (mi : i ∈ o.t.parties \ @Setup.corrupt (OnBytes.Core.at' (w.F ++ [j])) G) : ∃ x, w.B.formed.lookup (.failed, o.x.rid, i) = some x := by
      by_cases q : i = k
      · exact ⟨f, q ▸ e⟩
      · exact let ⟨x, ex, _⟩ := c i (by simp only [mem_sdiff, mem_erase] at mi ⊢; exact ⟨⟨q, mi.1⟩, mi.2⟩); ⟨x, ex⟩
    obtain ⟨x, ex⟩ := all i mi
    obtain ⟨o', _, _, a', bt', e', -, -, -, -, fo', -⟩ := I.records.fail _ i x (down (mem_sdiff.1 mi).2) ex
    refine ⟨x, ex, fun q mq => ?_⟩
    obtain ⟨y, ey⟩ := all q (mem_sdiff.2 ⟨mem_of_mem_erase (mem_sdiff.1 mq).1, (mem_sdiff.1 mq).2⟩)
    obtain ⟨o₂, _, _, a₂, -, e₂, -, -, -, -, fo₂, -⟩ := I.records.fail _ q y (down (mem_sdiff.1 mq).2) ey
    exact ⟨y, ey, by rw [fo₂.2.2, fo'.2.2]; exact (I.ring_batch h.apart.seen a' a₂ (e₂.trans e'.symm) bt' (mem_erase.1 (mem_sdiff.1 mq).1).1.symm).symm⟩
theorem fallen_after : (w.stocked j).chest.vault.fallen = w.F ++ [j] := rfl
theorem Falls.mem_shut (h : w.Falls m j) {y} : y ∈ shutIn w.F (w.stocked j) ↔ w.B.formed.lookup y.1 = some y.2 ∧ ¬ @Books.Free G W w.B (OnBytes.Core.at' w.F) y := by
  let _ := OnBytes.Core.at' w.F
  rw [shutIn, List.mem_filter, decide_eq_true_eq]
  exact and_congr_left' ⟨lookup_of_mem h.inv.seals.once, lookup_mem⟩
theorem mem_ripe {y} : y ∈ w.ripe j ↔ y ∈ shutIn w.F (w.stocked j) ∧ y.1.2.2 ∉ w.F ++ [j] ∧ @Books.Free G W w.B (OnBytes.Core.at' (w.F ++ [j])) y := by
  rw [ripe, ripeIn, List.mem_filter, decide_eq_true_eq]; rfl
theorem Falls.ripe_nodup (h : w.Falls m j) : ((w.ripe j).map (·.1)).Nodup := by
  let _ := OnBytes.Core.at' w.F
  exact h.inv.seals.once.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
theorem Falls.bears (h : w.Falls m j) : G.Bears (w.F ++ [j]).toFinset := by
  let _ := OnBytes.Core.at' w.F
  have := h.budget.1
  refine fun ρ => le_trans (card_le_card (inter_subset_inter_left fun i mi => ?_)) (this ρ)
  rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at mi
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases mi with mi | rfl
  · exact .tail _ (h.inv.static.log ▸ (h.inv.static.bad i).2 (corrupt_at.2 mi))
  · exact .head _
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
