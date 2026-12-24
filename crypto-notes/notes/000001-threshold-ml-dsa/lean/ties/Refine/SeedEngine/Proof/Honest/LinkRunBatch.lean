import Refine.SeedEngine.Proof.Honest.LinkRun
import Refine.SeedEngine.Proof.Honest.PlaceRows
import Refine.SeedEngine.Proof.Honest.Whole
/-! # An honest batch passes if the claims and ties of its callers hold -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.LinkRun
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Proof.Whole
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {done : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}
  {c c' : Coordinator} {d : Dealer}
open Refine.SeedEngine.Batch.Check

theorem holds_of {R : Type} [CommRing R] {C : Checks R} {v : Mem} {L : Line} (h : ∀ i, row C v L i = 0) : LineHolds C P v L := by
  unfold LineHolds
  split
  · exact fun r _ => h r
  · exact Finset.sum_eq_zero fun s _ => h s
theorem dealer_line {L : Line} (o : OfDealer d L) (h : DealerRows P T.values d) : LineHolds checkK P T.mem L := by
  obtain ⟨a1, a5, a7, ⟨a0, a2, a3, a4, a6⟩ | ⟨a2, a3, a4, a6⟩⟩ := o
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 a6
    simp only [LineHolds, hs]
    intro r hr
    have := h.1 r (a0 ▸ hr)
    simp only [List.getD_eq_getElem?_getD] at this
    simp [row, plain, entry, checkK, a1, a2, a3, a4, a5, a7, Table.mem, this]
  · simp only [LineHolds, a6]
    rw [← h.2]
    exact Finset.sum_congr rfl fun s _ => by simp [row, plain, entry, checkK, a1, a2, a3, a4, a5, a7, Table.mem]

/-- After all rounds the table is sound, and the gap of the ties is zero. -/
theorem sound_after (ok : RunOk P) (hP : OnFields P) (F : FlowOk P) (pl : Placed P) (pa : Panels P) (dl : Dealing P) (wi : T.Wired P)
    (bl : ∀ f ∈ P.folds.val, ∀ w ∈ f.further.val, T.values w.val = T.values f.blinds.val) (me : ∀ j ∈ allTargets P, (k j).me.val = j)
    (go : Going aes P k T x c) (e : ∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem)
    (S : ∀ j ∈ allTargets P, (z j).done + 1 = rounds P + 1 ∧ (z j).g = c.g) (cl : ClaimsHold P T.mem)
    (ti : P.link.isSome → ∃ y, HoldAll P z y ∧ (∀ j ∈ allTargets P, ∀ l ∈ (z j).link, l.weights = y.weights) ∧ ∀ m ≤ 1, TiesHold P y T.mem m) :
    T.Sound P ∧ ∀ j ∈ allTargets P, ∀ y ∈ (z j).link, ∑ s ∈ Finset.range P.terms.slots.val, gapOf P y T.mem s = 0 := by
  obtain ⟨done, nx, dn, -⟩ := Places.going_holds hP pl pa wi.shared go
  obtain rfl : rounds P = done := by
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) hP.preparers_card)
    have := (S j (target_of hj)).1
    rw [Places.prepare_done (e j (target_of hj)).1, dn j (target_of hj)] at this
    omega
  have link : ∀ l ∈ P.link, ∃ y, (∀ j ∈ allTargets P, ∀ l ∈ (z j).link, l.weights = y.weights) ∧ (∀ d ∈ dealers P, DealerRows P T.values d) ∧
      ∑ s ∈ Finset.range P.terms.slots.val, gapOf P y T.mem s = 0 := fun l hl => by
    obtain ⟨y, h1, h2, h3⟩ := ti (by rw [hl]; rfl)
    obtain ⟨⟨g, χ, a⟩, b, -⟩ := link_runs ok hP F pl dl wi me go e S h1 hl (by
      have := (F.link l hl).1; have := F.weighed.2; omega)
    exact ⟨y, h2, fun d hd => (a d hd).2, b (h3 0 (by omega))⟩
  refine ⟨⟨wi.shared, wi.spread, bl, fun f hf => ?_⟩, fun j hj y hy => ?_⟩
  · have each : ∀ i ∈ order f, if f.ring = .K then LineHolds checkK P T.mem (line P i) else LineHolds checkF P T.mem (line P i) := fun i hi => by
      by_cases c1 : ∃ s ∈ P.steps.val, Repeats (line P i) s
      · obtain ⟨s, hs, rp⟩ := c1
        have := (placeRows_holds aes P k T x c _ hP pl pa wi.shared go nx s hs (by
          obtain ⟨p, hp, rfl⟩ := Safe.exists_step hs
          have := (hP.steps p hp).2.2.2.2.1; omega)).2 _ rp
        split
        · exact holds_of fun r => (this r).1
        · exact holds_of fun r => (this r).2
      by_cases c2 : ∃ d ∈ dealers P, OfDealer d (line P i)
      · obtain ⟨d, hd, o⟩ := c2
        split
        · cases hl : P.link with
          | none => simp [dealers, hl] at hd
          | some l => exact dealer_line o ((link l hl).choose_spec.2.1 d hd)
        · rename_i r
          have fo := Check.Proof.foldsF ok.check hf ((hP.rings_whole (List.mem_map_of_mem hf)).resolve_left r)
          rw [order, (fo.all ok.batch).1, (fo.all ok.batch).2, linesIn, linesIn, List.mem_append, List.mem_filter, List.mem_filter, o.1] at hi
          simp [checkF] at hi
      exact cl f hf i hi (fun s hs r => c1 ⟨s, hs, r⟩) fun d hd o => c2 ⟨d, hd, o⟩
    split <;> rename_i r <;> simp only [r, if_true, if_false] at each <;> exact each
  · cases hl : P.link with
    | none =>
      have t : P.ties.val = [] := by have := ok.link; rwa [if_neg (by simp [hl])] at this
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => ?_
      have : gapAt Fq P y T.mem 0 s a = 0 := by simp [gapAt, dealers, hl, t]
      rw [this, ← toF_eq, map_zero, zero_mul]
    | some l =>
      obtain ⟨y', h1, -, h3⟩ := link l hl
      rw [← h3]
      exact Finset.sum_congr rfl fun s _ => gap_congr (h1 j hj y hy) (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) s

theorem _root_.Refine.SeedEngine.Batch.Proof.honestBatch_holds : HonestBatch := by
  intro aes P k T c z x' m ok hP F pl pa dl wi bl ⟨⟨x, go, e⟩, S⟩ cov cl ti
  obtain ⟨so, gap⟩ := sound_after ok hP F pl pa dl wi bl (fun j hj => (S.outgoing.keys j hj).1) go e
    (fun j hj => ⟨(S.state j hj).2.1, (S.state j hj).2.2.1⟩) cl ti
  exact batchPasses_holds aes P k T x c z x' m ok hP pl so go (fun j hj => ⟨(e j hj).1, (e j hj).2, cov j hj, gap j hj⟩) S

end Refine.SeedEngine.Batch.Proof.LinkRun
