import MoulinHelped.Witness.Controls.RunFitNine
import MoulinHelped.Witness.Controls.RunFitPassFacts
import MoulinHelped.Witness.Controls.RunFitSteps
import MoulinHelped.Witness.Controls.RunFitTake
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem stage_nine (j : Party G3) : stage 9 0 j = 9 := by simp [stage]

theorem take_nine (T : Table G3) (hB : ¬ BadT T) {w : World G3} (h : Inv4 T 9 0 w) :
    ∃ (a : PrepRun G3) (k : Broadcast G3 → (Party G3 → MoulinMajority.Vals) → PreCommit G3 (PrepResult G3)) (κ : PrepResult G3), w.runs[0]? = some a ∧ a.party = s0 ∧ a.transcript = ⟨t3, pastOf T 9⟩ ∧ a.own = ownRun T 9 s0 ∧
      a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) (common3 false (bodies T 9))
        (priv3 (seatOf 0) (bodies T 9)) = some (.inr (k (common3 false (bodies T 9)) (common3 false (bodies T 9)).list)) ∧
      k (common3 false (bodies T 9)) (common3 false (bodies T 9)).list = .done κ := by
  obtain ⟨a0, ha0, hs0, hd0, ho0, hk0, s, k, hsk, hw0, hl0⟩ := h.runs s0
  rw [stage_nine] at hd0 ho0 hsk hl0
  obtain ⟨K, h9, hK⟩ := flows_nine_eq T hB s0
  obtain ⟨s', k', hs', hlock, hk'⟩ := hK ()
  rw [h9, hs'] at hsk
  injection hsk with e1 e2
  subst e1
  subst e2
  obtain ⟨κ, hκ⟩ := hk' (common3 false (bodies T 9)) (common3 false (bodies T 9)).list
  refine ⟨a0, k', κ, ha0, hs0, hd0, ho0, ?_, hκ⟩
  subst hlock
  refine take_go a0 w.tags _ _ _ hw0 hl0 rfl rfl (fun j hj => ?_) (fun h => absurd h (by simp)) (fun j hj => ?_)
  · rw [hd0, pastOf_len3] at hj; exact absurd hj.1 (by decide)
  · obtain ⟨Kj, h9j, hKj⟩ := flows_nine_eq T hB j
    obtain ⟨sj, kj, hsj, hlj, -⟩ := hKj ()
    have hfj : walkFlows T 9 j = .send sj kj := h9j.trans hsj
    subst hlj
    have hjo : j ∈ t3.parties := (Finset.mem_erase.1 hj).2
    have hmem := h.tags j 9 (by rw [stage_nine]) _ _ hfj hjo
    refine ⟨_, hmem, rfl, hd0.symm, ?_⟩
    show _ = (bodies T 9 j).entry j
    simp only [bodies, hfj, sentBody]
    rfl
theorem tables_nine {T : Table G3} {w : World G3} (h : Inv4 T 9 0 w) : w.tables.lookup (rid3 T) = some T := by
  rw [h.tables]; simp [List.lookup]

theorem own_held (T : Table G3) (W : World G3) (x : PrepRun G3) (hr : x.transcript.sid = some (rid3 T))
    (hl : W.tables.lookup (rid3 T) = some T) (ho : x.own = ownRun T 9 x.party) : W.own x = heldT T x.party := by
  simp only [World.own, hr, Option.bind_some, hl, Option.getD_some, ho, ownRun, heldT]
  congr 1

theorem holds_nine (T : Table G3) {w : World G3} (h : Inv4 T 9 0 w) (b : PrepRun G3) (hbs : b.party = s0)
    (hbd : b.transcript = ⟨t3, common3 false (bodies T 9) :: pastOf T 9⟩) (hbo : b.own = ownRun T 9 s0) (j : Party G3) :
    ({ w with runs := w.runs.set 0 b } : World G3).holds b.transcript j = heldT T j := by
  obtain ⟨a, hw, ha⟩ := runs_four h
  have hrid : b.transcript.sid = some (rid3 T) := by rw [hbd]; exact rid_pastOf T 9
  have hj : ∀ i : Party G3, (a i).party = i ∧ (a i).transcript = ⟨t3, pastOf T 9⟩ ∧ (a i).own = ownRun T 9 i := fun i => by
    obtain ⟨a', ha', hs', hd', ho', -⟩ := h.runs i
    rw [ha i] at ha'; cases ha'
    rw [stage_nine] at hd' ho'
    exact ⟨hs', hd', ho'⟩
  have hrid' : ∀ i, (a i).transcript.sid = some (rid3 T) := fun i => by
    rw [(hj i).2.1]; exact (rid_pastOf T 8 : (⟨t3, pastOf T (8 + 1)⟩ : Transcript G3).sid = _)
  have hl : w.tables.lookup (rid3 T) = some T := tables_nine h
  have hW : ({ w with runs := w.runs.set 0 b } : World G3).runs = [b, a s1, a s2, a s3] := by
    show w.runs.set 0 b = _; rw [hw]; rfl
  have hmate : ∃ x, ({ w with runs := w.runs.set 0 b } : World G3).peerRun b.transcript j = some x ∧ x.party = j ∧
      x.transcript.sid = some (rid3 T) ∧ x.own = ownRun T 9 x.party := by
    have h10 : s1 ≠ s0 := by decide
    have h20 : s2 ≠ s0 := by decide
    have h30 : s3 ≠ s0 := by decide
    have h21 : s2 ≠ s1 := by decide
    have h31 : s3 ≠ s1 := by decide
    have h32 : s3 ≠ s2 := by decide
    unfold World.peerRun
    rw [hW]
    rcases (show j = s0 ∨ j = s1 ∨ j = s2 ∨ j = s3 by fin_cases j <;> simp [s0, s1, s2, s3]) with rfl | rfl | rfl | rfl
    · exact ⟨b, by simp [List.find?, hbs, hrid], hbs, hrid, by rw [hbo, hbs]⟩
    · refine ⟨a s1, ?_, (hj s1).1, hrid' s1, by rw [(hj s1).2.2, (hj s1).1]⟩
      simp [List.find?, hbs, hrid, hrid', (hj _).1, h10.symm]
    · refine ⟨a s2, ?_, (hj s2).1, hrid' s2, by rw [(hj s2).2.2, (hj s2).1]⟩
      simp [List.find?, hbs, hrid, hrid', (hj _).1, h20.symm, h21.symm]
    · refine ⟨a s3, ?_, (hj s3).1, hrid' s3, by rw [(hj s3).2.2, (hj s3).1]⟩
      simp [List.find?, hbs, hrid, hrid', (hj _).1, h30.symm, h31.symm, h32.symm]
  obtain ⟨x, hx, hxs, hxr, hxo⟩ := hmate
  unfold World.holds
  rw [hx]
  exact (own_held T _ x hxr hl hxo).trans (by rw [hxs])

theorem pass_lost' (T : Table G3) (hB : ¬ BadT T) {w : World G3} (h : Inv4 T 9 0 w) :
    ∀ y ∈ (stepC noFit true ρ0 (μS.fixT 0 T)
      (.reply 0 (common3 false (bodies T 9)) (priv3 (seatOf 0) (bodies T 9))) ((w, false) : World G3 × (U3 G3).σ)).support,
      y.2.2 = true := by
  obtain ⟨a, k, κ, ha, hs, hd, ho, ht, hκ⟩ := take_nine T hB h
  have hr : (⟨a.transcript.task, common3 false (bodies T 9) :: a.transcript.past⟩ : Transcript G3).sid = some (rid3 T) := by
    rw [hd]; exact rid_pastOf T 9
  have hl := tables_nine h
  have hn : a.transcript.past.length = 9 := by rw [hd]; exact pastOf_len3 T 9
  intro y hy
  simp only [stepC, answerC, ha] at hy
  rw [ht] at hy
  simp only [Task.hands_plain (show a.transcript.task.slots = 0 by rw [hd]; rfl), hn, hr, hl, Option.isSome_some, if_true, OfNat.ofNat_ne_zero, false_and, if_false, pure_bind,
    show ¬ ((9 : ℕ) = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0) from fun h => absurd h.1 (by decide), hκ,
    settle_done] at hy
  rw [pass_eq (h := hr)] at hy
  have hns := unsound_at T ({ w with runs := w.runs.set 0 ⟨a.party, ⟨a.transcript.task, common3 false (bodies T 9) :: a.transcript.past⟩, (⟨a.own.1.named, (if 9 = 1 then (priv3 (seatOf 0) (bodies T 9)).received else a.own.1.received), ∅⟩, a.own.2), a.log, none, some κ⟩ } : World G3)
    { task := a.transcript.task, past := common3 false (bodies T 9) :: a.transcript.past } (by rw [hd])
    (holds_nine T h _ hs (by show (⟨a.transcript.task, _ :: a.transcript.past⟩ : Transcript G3) = _; rw [hd]) (by show ((⟨a.own.1.named, (if 9 = 1 then _ else a.own.1.received), ∅⟩ : Private G3), a.own.2) = _; rw [if_neg (by decide), ho]; rfl))
  simp only [World.firstAt, h.passed, List.lookup, Option.isSome_none, Bool.false_eq_true, if_false] at hy
  rw [h.passed] at hns
  simp only [Mode.fixT, mode', hns, not_false_eq_true, and_true, if_true] at hy
  simp [Functor.map, StateT.map, bind, StateT.bind, StateT.run, pure, StateT.pure, U3] at hy
  rw [hy]
end MoulinHelped.Ablation.Game.Fit
