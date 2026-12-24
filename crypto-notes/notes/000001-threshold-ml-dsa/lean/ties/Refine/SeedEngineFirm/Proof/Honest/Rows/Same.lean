import Refine.SeedEngineFirm.Proof.Honest.Rows.Steps
import Refine.SeedEngineFirm.Proof.Plans.Bundles
/-! # Honest runs: a later plan reads past rounds as the earlier one -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
variable {P Q : Plan} {d r : ℕ}

/-- P reads wires, places, lines and checks of Q as Q does, and adds nothing up to round d. -/
structure Older (Q P : Plan) (d : ℕ) : Prop where
  fixed : P.terms = Q.terms ∧ P.parties = Q.parties ∧ P.run = Q.run ∧ span P = span Q ∧ (IsAudit P ↔ IsAudit Q)
  slot : ∀ w < Q.nodes.val.length, (node P w).slot = (node Q w).slot
  step : ∀ p < Q.steps.val.length, step P p = step Q p ∧ (IsBare P p ↔ IsBare Q p)
  line : ∀ i < Q.lines.val.length, ∃ u, line P i = { line Q i with rule := u }
  tally : ∀ c < (tallies Q).length, c < (tallies P).length ∧ (tallies P)[c]!.tests = (tallies Q)[c]!.tests
  rounds : ∀ r ≤ d, (1 ≤ r → places P r = places Q r) ∧ commitIn P r = commitIn Q r
theorem Older.refl : Older P P d := ⟨⟨rfl, rfl, rfl, rfl, .rfl⟩, fun _ _ => rfl, fun _ _ => ⟨rfl, .rfl⟩, fun _ _ => ⟨_, rfl⟩,
  fun _ h => ⟨h, rfl⟩, fun _ _ => ⟨fun _ => rfl, rfl⟩⟩
theorem older_bent (b : Bool) : Older P (bent P b) d := ⟨by cases b <;> exact ⟨rfl, rfl, rfl, rfl, .rfl⟩, fun w _ => Mirror.bent_slot w,
  fun _ _ => by cases b <;> exact ⟨rfl, .rfl⟩, fun _ _ => by cases b <;> exact ⟨_, rfl⟩, fun _ h => by cases b <;> exact ⟨h, rfl⟩,
  fun _ _ => by cases b <;> exact ⟨fun _ => rfl, rfl⟩⟩
theorem older_grow (F : FirmOk Q) (F' : FirmOk P) (E : Extends P Q d) (hd : d ≤ rounds Q) : Older Q P d := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 F'.kind.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 F.kind.1
  refine ⟨⟨E.runs.2.2.1, E.runs.2.2.2.1, E.runs.1.trans E.runs.2.1.symm, ?_, ?_⟩, fun w h => by rw [Safe.node_old E h],
    fun p h => ⟨Safe.step_old E h, E.kinds.1.bare p h⟩, fun i h => ?_, fun c h => ⟨(Safe.tally_old E h).1, (Safe.tally_old E h).2.1⟩,
    fun r h => ⟨fun h1 => ?_, ?_⟩⟩
  · simp [span, ha, hb, (E.kinds.1.fixed a ha b hb).1]
  · have := E.kinds.1.kind
    simp only [ha, hb, Option.map_some, Option.some.injEq] at this
    simp [IsAudit, ha, hb, this]
  · have pr := E.earlier.2.2.2.2.1
    have le : i < P.lines.val.length := h.trans_le (by simpa [bareLines] using pr.length_le)
    have := pr.getElem (i := i) (by simpa [bareLines] using h)
    simp only [bareLines, List.getElem_map, line_eq h, line_eq le] at this
    exact ⟨(line P i).rule, by rw [show line P i = { { line P i with rule := 0#u64 } with rule := (line P i).rule } from rfl, ← this]⟩
  · refine List.Pairwise.eq_of_mem_iff (F'.places_sorted h1 (h.trans (hd.trans E.runs.2.2.2.2))) (F.places_sorted h1 (h.trans hd)) fun p => ?_
    rw [F'.mem_places h1 (h.trans (hd.trans E.runs.2.2.2.2)), F.mem_places h1 (h.trans hd)]
    exact ⟨fun ⟨a, b⟩ => have o := Safe.step_new E a (b ▸ h); ⟨o, Safe.step_old E o ▸ b⟩,
      fun ⟨a, b⟩ => ⟨a.trans_le E.earlier.2.1.length_le, Safe.step_old E a ▸ b⟩⟩
  · unfold commitIn
    congr 1
    refine List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _) (List.pairwise_lt_range.filter _) fun c => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ⟨(Safe.tally_old E a).1, (Safe.tally_old E a).2.2 ▸ b⟩⟩
    have old : c < (tallies Q).length := by
      by_contra n
      have T := Safe.tally_ok F' a
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ T.rings.1
      have := E.kinds.1.tallies.2 _ (Safe.post (l := tallies P) (Nat.le_of_not_lt n) a) t ht
      have := (T.tests t ht).weighed.1
      omega
    exact ⟨old, (Safe.tally_old E old).2.2 ▸ b⟩

namespace Older
variable (h : Older Q P d)
include h
theorem deg_eq : deg P = deg Q := by rw [deg, h.fixed.1, deg]
theorem prep : preparers P = preparers Q := by rw [preparers, h.fixed.2.1, preparers]
theorem test {c} (hc : c < (tallies Q).length) (i) : testAt P c i = testAt Q c i := by rw [testAt, (h.tally c hc).2, testAt]
theorem rings {c} (hc : c < (tallies Q).length) : ringsOf P c = ringsOf Q c := by rw [ringsOf, (h.tally c hc).2, ringsOf]
theorem ring {z} (r : IsRing Q z) : IsRing P z := ⟨(h.tally _ r.1).1, h.rings r.1 ▸ r.2⟩
theorem reveal (hr : r ≤ d + 1) : revealIn P r = revealIn Q r := by rw [revealIn, (h.rounds _ (by omega)).2, revealIn]
theorem loads (F : Framed Q) (h1 : 1 ≤ r) (hr : r ≤ d) (h2 : r ≤ Batch.rounds Q) : loads P r = loads Q r := by
  have st {p} (hp : p ∈ places Q r) := h.step p ((F.mem_places h1 h2).1 hp).1
  have pl := (h.rounds r hr).1 h1
  have b (ring a n) : bundleOn P r ring a n = bundleOn Q r ring a n := by
    have e : Plans.packedOn P ring a n (places Q r) = Plans.packedOn Q ring a n (places Q r) :=
      List.filterMap_congr fun p hp => by rw [(st hp).1]
    have l (k s) : Plans.lanesAt P ((Plans.packedOn Q ring a n (places Q r)).take k) s =
        Plans.lanesAt Q ((Plans.packedOn Q ring a n (places Q r)).take k) s := congrArg _ (List.map_congr_left fun x hx => by
      rw [(st ((Plans.firsts_sub ring a n _).subset (List.mem_map_of_mem (List.mem_of_mem_take (List.mem_of_mem_filter hx))))).1])
    have f : Plans.lanesAt P (Plans.packedOn Q ring a n (places Q r)) = Plans.lanesAt Q (Plans.packedOn Q ring a n (places Q r)) :=
      funext fun s => by simpa using l (Plans.packedOn Q ring a n (places Q r)).length s
    simp only [Plans.bundleOn_eq, pl, e, Plans.fullest, f, Plans.withLanes, l, Plans.bundleOf, h.deg_eq, h.prep]
    congr
  unfold SeedEngineFirm.loads bundles
  simp only [pl, b, h.fixed.1, h.fixed.2.2.1, h.fixed.2.2.2.1]
  rw [List.filter_congr fun p hp => by rw [(st hp).1]]
  refine List.foldl_ext _ _ _ fun out p hp => ?_
  have := st (List.mem_of_mem_filter hp)
  simp only [single, this.1, this.2, h.deg_eq, h.fixed.2.2.1]
theorem committed (hr : r ≤ d) : committed P r = committed Q r := by
  unfold SeedEngineFirm.committed
  rw [(h.rounds r hr).2]
  cases e : commitIn Q r
  exacts [rfl, h.rings (Safe.commit_some e).1]
theorem worded (F : Framed Q) (hr : r ≤ d) (h2 : r ≤ Batch.rounds Q) : worded P r = worded Q r := by
  unfold SeedEngineFirm.worded
  split
  exacts [rfl, by rw [h.loads F (by omega) hr h2]]
theorem asks (F : Framed Q) (hr : r ≤ d) (h2 : r ≤ Batch.rounds Q) : asks P r = asks Q r := by
  rw [SeedEngineFirm.asks, h.worded F hr h2, h.committed hr, h.deg_eq, SeedEngineFirm.asks]
end Older

end Refine.SeedEngineFirm.Honest.Rows
