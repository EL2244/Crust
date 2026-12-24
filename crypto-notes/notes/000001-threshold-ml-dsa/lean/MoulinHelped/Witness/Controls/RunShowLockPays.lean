import MoulinHelped.Witness.Controls.RunShowCopyWalkFly
import MoulinHelped.Witness.Controls.RunShowLockDone
import MoulinHelped.Witness.Controls.RunShowLockRounds
import MoulinHelped.Witness.Controls.RunShowLockWalk
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem second_flight_not_lock (T : Table G3) (δ : Party G3 → ℕ → Pair) (j : Party G3) {m : Outgoing G3 (PartyState G3)}
    {k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3)} (h : Witness.after t3 j (LC t3 T δ walkR 2) = .send m k) :
    ¬ m.step matches .commit := by
  have hn : t3.receivers = ∅ := rfl
  have e : Witness.after t3 j (LC t3 T δ walkR 2) = t3.plan.engine t3 j := by
    show (t3.plan.party t3 j).after ((LC t3 T δ walkR 2).map fun r => (r, r.list)) = _
    unfold Plan.party
    rw [if_neg (show ¬ t3.slots ≠ 0 from fun h => h rfl)]
    simp only [LC, replies, List.nil_append, List.singleton_append, List.map_cons, List.map_nil]
    simp only [exchange, bind, PartySteps.bind, PartySteps.after_fly_cons]
    rw [if_pos hn]
    simp only [PartySteps.after_nil]
  rw [e] at h
  unfold Plan.engine at h
  simp only [exchange, bind, PartySteps.bind] at h
  obtain ⟨rfl, -⟩ := PartySteps.send.inj h
  simp

theorem copyPays_lock' (T : Table G3) (δ : Party G3 → ℕ → Pair) (hb : ¬ BadAt T) :
    worthC (memberC false true true) true Task.plan (copyMode T δ) (pay1 G3) A2 s1 = 1 := by
  have hm (j : Party G3) : ∃ k, memberC false true true (Task.plan t3) t3 j = .send {} k :=
    memberC_first false true true (Task.plan t3) t3 j
  unfold worthC
  rw [val_starts (α := Unit) (memberC false true true) true T δ (fun g z => pay1 G3 g z.2) s1 hm, bodies_zero T δ,
    w3_skip]
  have haud : #(walkR 2).audited = t3.attempts ∧ (walkR 2).audited ⊆ range (2 * t3.attempts) := by
    refine ⟨?_, ?_⟩
    · simp [walkR, t3, Task.attempts, show (4 : Size).attempts = 4 from rfl]
    · intro x hx
      simp [walkR, t3, Task.attempts, show (4 : Size).attempts = 4 from rfl] at hx ⊢
      omega
  have hbad : ¬ Find.Bad t3 (Find.totals t3 (ownOf t3 T (dC t3 δ))) := by
    have e : Find.totals t3 (ownOf t3 T (dC t3 δ)) = Find.totals t3 (ownOf t3 T 0) := rfl
    rw [e]; exact hb
  obtain ⟨N, κ, hN30, hdone, hmin⟩ := walk_batch_first planned ok3 t3 t3_ok (by decide) rfl T (dC t3 δ) walkR haud hbad
  have hdone' : ∀ j ∈ t3.parties, Witness.after t3 j (LC t3 T δ walkR N) = .done κ := hdone
  have hmin' : ∀ n < N, ∀ j ∈ t3.parties, ∀ κ', Witness.after t3 j (LC t3 T δ walkR n) ≠ .done κ' := hmin
  have hcalm : CalmC t3 T δ walkR N := calm_of_doneC t3 T δ walkR rfl rfl (fun _ => κ) hdone' hmin'
  have hold (j : Party G3) : j ∈ t3.parties := by simp [t3_old]
  have hN3 : 3 ≤ N := by
    by_contra h
    push Not at h
    interval_cases N
    · obtain ⟨k, hk⟩ := member_first t3 s0
      have := hdone' s0 (hold s0)
      simp only [Witness.after, LC, replies, List.map_nil, PartySteps.after_nil, hk] at this
      cases this
    · obtain ⟨k, hk⟩ := afterC_one t3 T δ walkR rfl s0; rw [hdone' s0 (hold s0)] at hk; cases hk
    · obtain ⟨m, k, hk⟩ := fly2 T δ s0; rw [hdone' s0 (hold s0)] at hk; cases hk
  obtain ⟨mL, kL, hfL, -, -⟩ := hcalm.fly (N - 1) (by omega) s1' (hold s1')
  have hkL : kL (VC t3 T δ walkR (N - 1)).broadcast (VC t3 T δ walkR (N - 1)).broadcast.list = .done κ := by
    have := hdone' s1' (hold s1')
    rw [show N = N - 1 + 1 by omega, afterC_succ, hfL] at this
    simpa [PartySteps.after_nil] using this
  obtain ⟨hlockL, hconstL⟩ := lock_at_last T δ s1' (N - 1) hfL hkL
  have hN4 : 4 ≤ N := by
    by_contra h
    have hN : N - 1 = 2 := by omega
    rw [hN] at hfL
    exact second_flight_not_lock T δ s1' hfL hlockL
  obtain ⟨w', hw', hl', hp', hv⟩ := val_rounds_skip T δ (fun g z => pay1 G3 g z.2) s1 hcalm (w3 own)
    (half_start T δ walkR) rfl (N - 2) (by omega) (33 - N)
  rw [show (31 : ℕ) = 33 - N + (N - 2) by omega, hv, show 33 - N = 32 - N + 1 by omega]
  obtain ⟨m1, k1, hf1, -, -⟩ := hcalm.fly (N - 2) (by omega) s1' (hold s1')
  obtain ⟨m0, k0, hf0, -, -⟩ := hcalm.fly (N - 2) (by omega) s0 (hold s0)
  obtain ⟨m2, k2, hf2, -, -⟩ := hcalm.fly (N - 2) (by omega) s2 (hold s2)
  have hk1 : k1 (VC t3 T δ walkR (N - 2)).broadcast (VC t3 T δ walkR (N - 2)).broadcast.list = .send mL kL := by
    have := hfL
    rw [show N - 1 = N - 2 + 1 by omega, afterC_succ, hf1] at this
    simpa [PartySteps.after_nil] using this
  have hr (j : Party G3) : w'.runs[cIdx j]? = some (runAtC t3 T δ walkR (N - 2) j) := by
    simpa using hw'.runs j (hold j)
  have hr' (j : Party G3) : (skipW w').runs[cIdx j]? = some (skipRun (runAtC t3 T δ walkR (N - 2) j)) := by
    rw [skipW_get, hr]; rfl
  have hlen (j : Party G3) : (runAtC t3 T δ walkR (N - 2) j).transcript.past.length = N - 2 := runAtC_len t3 T δ walkR _ j
  have htake := take_halfC t3 T δ walkR cIdx (N := N) (n := N - 2) (by omega) hcalm hw' (hold s1') (notMem_empty _) hf1
  rw [hk1] at htake
  have hap : (fun j => (skipRun (runAtC t3 T δ walkR (N - 2) s1')).transcript.past.length = 2 ∧
      (skipW w').KeysDiffer (skipRun (runAtC t3 T δ walkR (N - 2) s1')) j) =
      (fun j => (runAtC t3 T δ walkR (N - 2) s1').transcript.past.length = 2 ∧ w'.KeysDiffer (runAtC t3 T δ walkR (N - 2) s1') j) :=
    funext fun j => propext (and_congr_right' (skipW_apart w' _ j))
  have htake' : (skipRun (runAtC t3 T δ walkR (N - 2) s1')).take (skipW w').tags
      (fun j => (skipRun (runAtC t3 T δ walkR (N - 2) s1')).transcript.past.length = 2 ∧
        (skipW w').KeysDiffer (skipRun (runAtC t3 T δ walkR (N - 2) s1')) j)
      (walkReply (N - 2) (bodies T δ (N - 2))) (walkPriv (N - 2) (bodies T δ (N - 2)) s1') = some (.inr (.done κ)) := by
    rw [show (skipW w').tags = w'.tags from rfl, hap, take_skip]
    erw [htake]
    simp only [Option.map_some, Sum.map_inr, skipLock_lock hlockL, hconstL]
    rfl
  have hlen' (j : Party G3) : (skipRun (runAtC t3 T δ walkR (N - 2) j)).transcript.past.length = N - 2 := hlen j
  have ht (j : Party G3) : (skipRun (runAtC t3 T δ walkR (N - 2) j)).transcript.task = t3 := by
    show (runAtC t3 T δ walkR (N - 2) j).transcript.task = t3; rw [runAtC_dg]; rfl
  have hridj (j : Party G3) : (skipRun (runAtC t3 T δ walkR (N - 2) j)).transcript.sid = some (rid₀C t3 T δ walkR) := by
    show (runAtC t3 T δ walkR (N - 2) j).transcript.sid = _
    rw [runAtC_dg, show N - 2 = N - 3 + 1 by omega, DC_rid]
  have hdgN : (⟨(skipRun (runAtC t3 T δ walkR (N - 2) s1')).transcript.task, (VC t3 T δ walkR (N - 2)).broadcast ::
      (skipRun (runAtC t3 T δ walkR (N - 2) s1')).transcript.past⟩ : Transcript G3) = DC t3 T δ walkR (N - 2 + 1) := by
    show (⟨(runAtC t3 T δ walkR (N - 2) s1').transcript.task, (VC t3 T δ walkR (N - 2)).broadcast ::
      (runAtC t3 T δ walkR (N - 2) s1').transcript.past⟩ : Transcript G3) = _
    rw [runAtC_dg]; simp [DC, LC_succ]
  have hpne (j : Party G3) : (skipRun (runAtC t3 T δ walkR (N - 2) j)).transcript.past ≠ [] := by
    intro h; have := hlen' j; rw [h] at this; simp at this; omega
  have hwait (j : Party G3) (m : Outgoing G3 (PartyState G3)) (k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3))
      (h : Witness.after t3 j (LC t3 T δ walkR (N - 2)) = .send m k) :
      (skipRun (runAtC t3 T δ walkR (N - 2) j)).wait.isSome := by
    simp only [skipRun, (runAtC_wait t3 T δ walkR h (fun h0 => by omega)).1]; rfl
  have hlog (j : Party G3) (m : Outgoing G3 (PartyState G3)) (k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3))
      (h : Witness.after t3 j (LC t3 T δ walkR (N - 2)) = .send m k) :
      ∀ y ∈ (skipRun (runAtC t3 T δ walkR (N - 2) j)).log.head?, ¬ y.1.step matches .commit := by
    intro y hy
    have hh := (runAtC_wait t3 T δ walkR h (fun h0 => by omega)).2
    have hy' : y ∈ (runAtC t3 T δ walkR (N - 2) j).log.head? := hy
    rw [hh, Option.mem_some_iff] at hy'
    subst hy'
    exact no_lock_before hcalm (n := N - 3) (by omega) (hold j) (by rw [show N - 3 + 1 = N - 2 by omega]; exact h)
  have hnm (j : Party G3) : (skipRun (runAtC t3 T δ walkR (N - 2) j)).own.1.named = fun _ => none := by
    have h := hw'.named (runAtC t3 T δ walkR (N - 2) j) (List.mem_of_getElem? (hr j))
    exact h
  have htries (j : Party G3) : (skipRun (runAtC t3 T δ walkR (N - 2) j)).transcript.task.attempts ≠ 0 := by rw [ht]; decide
  exact copy_last_round (memberC false true true) true T δ (32 - N) (N - 2) (bodies T δ (N - 2)) (skipW w') _ _ _ κ
    (rid₀C t3 T δ walkR) (hr' s0) (hr' s1') (hr' s2) (runAtC_seat ..) (runAtC_seat ..) (runAtC_seat ..) (ht s1') htake'
    (by rw [hlen']; omega) (fun h => absurd h.1 (by rw [hlen']; omega))
    ((congrArg Transcript.sid hdgN).trans (DC_rid t3 T δ walkR (N - 2))) (hridj s0) (hridj s2)
    (hw'.table (.inl (by omega))) (by show w'.committed = []; rw [hp']; rfl)
    (hnm s0) (hnm s1') (hnm s2)
    (fun o => kept_pad_zero univ _ 4 s1' _ (hdone' s1' (hold s1')) s1' o 0)
    (hwait s0 m0 k0 hf0) (htries s0) (hpne s0) (fun _ => hlog s0 m0 k0 hf0)
    (hwait s2 m2 k2 hf2) (htries s2) (hpne s2) (fun _ => hlog s2 m2 k2 hf2)

theorem copyPays_lock_done : CopyPays (memberC false true true) true := fun T δ hb => copyPays_lock' T δ hb
end MoulinHelped.Ablation.Game
