import MoulinMajority.Witness.Controls.RunFitNine
import MoulinMajority.Witness.Controls.RunFitReplyTake
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem pastOf_length (T : Table G3) : ∀ n, (pastOf T n).length = n
  | 0 => rfl
  | n + 1 => by simp [pastOf, pastOf_length T n]

theorem last_pastOf (T : Table G3) : ∀ n, (walkReply T n (walkFlows T n) :: pastOf T n).getLast? =
    some (walkReply T 0 (walkFlows T 0))
  | 0 => rfl
  | n + 1 => by
    show (walkReply T (n + 1) (walkFlows T (n + 1)) :: walkReply T n (walkFlows T n) :: pastOf T n).getLast? = _
    rw [List.getLast?_cons_cons]; exact last_pastOf T n

theorem rid_succ (T : Table G3) (n : ℕ) :
    (⟨t3, walkReply T n (walkFlows T n) :: pastOf T n⟩ : Transcript G3).sid = some (rid3 T) := by
  simp only [Transcript.sid, last_pastOf T n, Option.map_some, rid3]

theorem flows_one_deal (T : Table G3) (d c : Party G3) (o : PartyState G3) (b : Bool) :
    (sentBody (walkFlows T 1 d) o).deal b c = P0.entry t3 d o b c := rfl

theorem own_of_fields (T : Table G3) (w : World G3) (b : PrepRun G3) (j : Party G3) (hrid : b.transcript.sid = some (rid3 T))
    (hT : w.tables.lookup (rid3 T) = some T) (hn : b.own.1.named = fun _ => none) (hs : b.party = j) :
    w.own b = ⟨fun i => (T j i, T i j), b.own.1.received, b.own.2⟩ := by
  simp only [World.own, hrid, Option.bind_some, hT, Option.getD_some, hn, Option.getD_none, hs]
  congr 1

theorem inv_flown (T : Table G3) {n : ℕ} (c : Fin 4) {w : World G3} (h : Inv4 T n c.val w) (w1 : World G3)
    (h1runs : w1.runs = w.runs) (h1tags : w1.tags = w.tags) (h1tab : w1.tables = [(rid3 T, T)]) (h1pass : w1.committed = [])
    (B : PrepRun G3) (hBs : B.party = seatOf c) (hBdg : B.transcript = ⟨t3, pastOf T (n + 1)⟩)
    (hBown : B.own = ownRun T (n + 1) (seatOf c)) (hBk : B.result = none) {s' : Outgoing G3 (PartyState G3)} {k'}
    (hk' : walkFlows T (n + 1) (seatOf c) = .send s' k') (hO : w1.own B = ownAt T (n + 1) (seatOf c)) :
    Inv4 T n (c.val + 1) (w1.flown c.val B s' k') := by
  have hc4 : c.val < w1.runs.length := by rw [h1runs, h.len]; exact c.isLt
  have hst (j : Party G3) (hj : j.val ≠ c.val) : stage n (c.val + 1) j = stage n c.val j := by
    unfold stage; split_ifs <;> omega
  have hsc : stage n (c.val + 1) (seatOf c) = n + 1 := by simp [stage, seatOf]
  have hsub : ∀ x ∈ w.tags, x ∈ (w1.flown c.val B s' k').tags := by
    intro x hx
    simp only [World.flown, h1tags]
    split_ifs
    · exact List.mem_cons_of_mem _ hx
    · exact hx
  refine ⟨?_, fun j => ?_, fun j m hm s k hf he => ?_, ?_, ?_⟩
  · simp only [World.flown, List.length_set, h1runs, h.len]
  · by_cases hj : j.val = c.val
    · have hjc : j = seatOf c := Fin.ext hj
      subst hjc
      rw [hsc]
      refine ⟨{ B with wait := some k', log := (s', s'.body (w1.own B)) :: B.log }, ?_, hBs, hBdg, hBown, hBk, s', k', hk',
        rfl, ?_⟩
      · simp only [World.flown]
        exact List.getElem?_set_self hc4
      · simp only [hO]; rfl
    · rw [hst j hj]
      obtain ⟨a, ha, rest⟩ := h.runs j
      refine ⟨a, ?_, rest⟩
      simp only [World.flown]
      rw [List.getElem?_set_ne (Ne.symm hj), h1runs]
      exact ha
  · by_cases hj : j.val = c.val
    · have hjc : j = seatOf c := Fin.ext hj
      subst hjc
      rw [hsc] at hm
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · exact hsub _ (h.tags (seatOf c) m (by rw [stage_self]; omega) s k hf he)
      · obtain rfl : m = n + 1 := by omega
        rw [hk'] at hf
        cases hf
        simp only [World.flown]
        rw [if_pos (by rw [hBs]; exact he), hBs, hBdg, hO]
        exact List.mem_cons_self
    · rw [hst j hj] at hm
      exact hsub _ (h.tags j m hm s k hf he)
  · simp only [World.flown, h1tab]
    rw [if_neg (by omega)]
  · simp only [World.flown, h1pass]

theorem reply_step' (T : Table G3) (hB : ¬ BadT T) {n : ℕ} (hn : n ≤ 8) (c : Fin 4) {w : World G3}
    (h : Inv4 T n c.val w) : ∃ w', stepC noFit true ρ0 (μS.fixT 0 T)
      (.reply c.val (common3 (decide (n = 0)) (bodies T n)) (priv3 (seatOf c) (bodies T n))) (w, false) =
      PMF.pure (.sent (bodies T (n + 1) (seatOf c)), w', false) ∧ Inv4 T n (c.val + 1) w' := by
  have hc := h.runs (seatOf c)
  rw [stage_self] at hc
  obtain ⟨a, ha, hs, hdg, hown, hkept, s, k, hflow, hw, hl⟩ := hc
  have ha' : w.runs[c.val]? = some a := ha
  have ht := take_c T c h ha' hflow hw hl hs hdg
  have hlen : a.transcript.past.length = n := by rw [hdg]; exact pastOf_length T n
  rw [hlen] at ht
  have hnon : ¬ (n = 0 ∧ ¬ ((common3 (decide (n = 0)) (bodies T n)).nonces a.party = .inl c.val ∧
      ∀ j i, (common3 (decide (n = 0)) (bodies T n)).nonces j = .inl i → i < w.runs.length)) := by
    rintro ⟨h0, hne⟩
    apply hne
    subst h0
    refine ⟨by rw [hs]; rfl, fun j i hj => ?_⟩
    simp only [common3, decide_true, if_true, Sum.inl.injEq] at hj
    rw [← hj, h.len]; exact j.isLt
  have htr : a.transcript.task.attempts = 0 := by rw [hdg]; rfl
  simp only [stepC, answerC, ha', ht, hlen, if_neg hnon, htr, ne_eq, not_true_eq_false, and_false, if_false]
  have hrid : ({ task := a.transcript.task, past := common3 (decide (n = 0)) (bodies T n) :: a.transcript.past } : Transcript G3).sid =
      some (rid3 T) := by rw [hdg]; exact rid_succ T n
  obtain ⟨s', k', hk'⟩ := (walkRuns_of T hB).1 (n + 1) (by omega) (seatOf c)
  have hk : k (common3 (decide (n = 0)) (bodies T n)) (common3 (decide (n = 0)) (bodies T n)).list = .send s' k' := by
    rw [← hk', flows_succ, hflow]; rfl
  simp only [hrid, hk, settle_fly]
  by_cases hA : n = 0 ∧ c.val = 0
  · obtain ⟨h0, hc0⟩ := hA
    have htab : w.tables = [] := by rw [h.tables, if_pos ⟨h0, hc0⟩]
    simp only [htab, List.lookup_nil, Option.isSome_none, Bool.false_eq_true, if_false, Mode.fixT, List.length_nil,
      if_true]
    simp only [hown, hs, hdg, ownRun, priv3, ite_self, map_pure, pure_bind]
    have hH : (if n = 1 then fun b j => (bodies T n j).deal b (seatOf c) + moved3 (seatOf c) b j
        else if 2 ≤ n then (heldT T (seatOf c)).received else 0) = (ownAt T (n + 1) (seatOf c)).received := by
      subst h0; simp [ownAt, ownT]
    have hoa : (⟨fun i => (T (seatOf c) i, T i (seatOf c)), (ownAt T (n + 1) (seatOf c)).received, 0⟩ : PartyState G3) =
        ownAt T (n + 1) (seatOf c) := by
      simp only [ownAt, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      split_ifs <;> rfl
    have hOR : (ownAt T (n + 1) (seatOf c)).received = if 2 ≤ n + 1 then (heldT T (seatOf c)).received else 0 := by
      subst h0; simp [ownAt, ownT]
    have hT1 : List.lookup (rid3 T) [(rid3 T, T)] = some T := by simp [List.lookup]
    subst h0
    simp only [Nat.zero_ne_one, if_false, show ¬ (2 ≤ 0) from by omega]
    let W1 : World G3 := ⟨w.runs, w.tags, [(rid3 T, T)], w.committed⟩
    let B : PrepRun G3 := ⟨seatOf c, ⟨t3, pastOf T 1⟩, (⟨fun _ => none, 0, ∅⟩, 0), a.log, none, a.result⟩
    refine ⟨W1.flown c.val B s' k', ?_, ?_⟩
    · show PMF.map _ (PMF.pure _) = _
      rw [PMF.pure_map]
      show PMF.pure (Response.sent (s'.body (W1.own B)), W1.flown c.val B s' k', false) = _
      rw [own_of_fields T W1 B (seatOf c) (rid_succ T 0) hT1 rfl rfl]
      show PMF.pure (Response.sent (s'.body ⟨fun i => (T (seatOf c) i, T i (seatOf c)), 0, 0⟩), _, false) =
        PMF.pure (Response.sent (sentBody (walkFlows T (0 + 1) (seatOf c)) (ownAt T (0 + 1) (seatOf c))), _, false)
      rw [hk']; rfl
    · refine inv_flown T c h W1 rfl rfl rfl h.passed B rfl rfl rfl ?_ hk' ?_
      · exact hkept
      · rw [own_of_fields T W1 B (seatOf c) (rid_succ T 0) hT1 rfl rfl]; rfl
  · have hlk : (List.lookup (rid3 T) w.tables).isSome = true := by
      rw [h.tables, if_neg hA]; simp [List.lookup]
    simp only [hlk, if_true, pure_bind]
    simp only [hown, hs, hdg, ownRun, priv3, ite_self, Task.hands_plain (show t3.slots = 0 from rfl)]
    have hT : w.tables.lookup (rid3 T) = some T := by rw [h.tables, if_neg hA]; simp [List.lookup]
    have hH : (if n = 1 then fun b j => (bodies T n j).deal b (seatOf c) + moved3 (seatOf c) b j
        else if 2 ≤ n then (heldT T (seatOf c)).received else 0) = (ownAt T (n + 1) (seatOf c)).received := by
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · interval_cases n
        · simp [ownAt, ownT]
        · simp only [if_true, ownAt, heldT, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
            show (1 + 1 = 1) = False from by simp]
          funext b d
          rw [bodies, flows_one_deal]
          rfl
      · rw [if_neg (by omega), if_pos h2]
        simp only [ownAt, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
          show (n + 1 = 1) = False from by simp; omega]
    have hoa : (⟨fun i => (T (seatOf c) i, T i (seatOf c)), (ownAt T (n + 1) (seatOf c)).received, 0⟩ : PartyState G3) =
        ownAt T (n + 1) (seatOf c) := by
      simp only [ownAt, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      split_ifs <;> rfl
    refine Exists.intro ?w' (And.intro ?eq ?inv)
    case eq =>
      show PMF.map _ (PMF.pure _) = _
      rw [PMF.pure_map, own_of_fields T w _ (seatOf c) ?_ hT ?_ ?_]
      · dsimp only
        rw [hH, hoa]
        show PMF.pure (Response.sent (s'.body (ownAt T (n + 1) (seatOf c))), _, false) = PMF.pure (Response.sent
          (sentBody (walkFlows T (n + 1) (seatOf c)) (ownAt T (n + 1) (seatOf c))), _, false)
        rw [hk']; rfl
      · exact rid_succ T n
      · rfl
      · rfl
    case inv =>
      have hOR : (ownAt T (n + 1) (seatOf c)).received = if 2 ≤ n + 1 then (heldT T (seatOf c)).received else 0 := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp [ownAt, ownT]
        · simp only [ownAt, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
            if_neg (show n + 1 ≠ 1 by omega), if_pos (show 2 ≤ n + 1 by omega)]
      refine inv_flown T c h w rfl rfl ?_ h.passed _ rfl rfl ?_ ?_ hk' ?_
      · rw [h.tables, if_neg hA]
      · show ((⟨fun _ => none, _, ∅⟩, 0) : Private G3 × (ℕ → Pair)) = ownRun T (n + 1) (seatOf c)
        first | (rw [hH, hOR]; rfl) | (rw [hOR]; rfl)
      · exact hkept
      · rw [own_of_fields T w _ (seatOf c) (rid_succ T n) hT rfl rfl]
        dsimp only
        first | rw [hH, hoa] | rw [hoa] | exact hoa
end MoulinMajority.Ablation.Game.Fit
