import MoulinHelped.Proof.Blame.Plan
import MoulinHelped.Proof.Findings.DealAudit
import MoulinHelped.Proof.Findings.Empty
import MoulinHelped.Proof.Findings.Run
import MoulinHelped.Proof.Findings.Starts
open Moulin.Proof MoulinMajority
noncomputable section
namespace MoulinHelped.Find
open Classical Finset
variable {G : Setup} {t : Task G} {h : RoundLog G} {w : Party G → Response G}

abbrev Made (t : Task G) (h : RoundLog G) : Prop := ∀ n y, h.rounds[n]? = .some y → Formed t { h with rounds := h.rounds.take n } y
abbrev Drawn' (t : Task G) (h : RoundLog G) : Prop := ∀ y ∈ h.rounds[2]?, #y.2.broadcast.audited = t.audits ∧ y.2.broadcast.audited ⊆ range t.candidates
theorem fold_hands {α : Type} (l : List α) (f : α → Bool → Party G → Vals) (a : α) :
    (l ++ [a]).zipIdx.foldl (fun x y => t.receives y.2 x (f y.1)) 0 = t.receives l.length (l.zipIdx.foldl (fun x y => t.receives y.2 x (f y.1)) 0) (f a) := by
  simp [List.zipIdx_append]
theorem fold_plain (hk : t.slots = 0) {α : Type} (l : List α) (f : α → Bool → Party G → Vals) :
    l.zipIdx.foldl (fun x y => t.receives y.2 x (f y.1)) 0 = l[1]?.elim 0 f := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [fold_hands, ih, Task.hands_plain hk]
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp

theorem sentOf_one (hk : t.slots = 0) (h : RoundLog G) (i : Party G) (hl : 2 ≤ h.rounds.length) :
    h.sentOf t i 1 = some { body := fun o => { deal := fun b => t.plan.entry t i o b } } := by
  unfold RoundLog.sentOf
  rcases hf : h.rounds with _ | ⟨y0, _ | ⟨y1, l⟩⟩
  · simp [hf] at hl
  · simp [hf] at hl
  · simp only [Plan.party, hk, ne_eq, not_true, if_false]; rfl

theorem clean_agree (hk : t.slots = 0) (hc : h.Clean t w) (hf : Made t h) (hl : 2 ≤ h.rounds.length) :
    Agree t (h.shownOwn t w) := by
  refine ⟨hc.pairs, fun b i hi j hj => ?_⟩
  obtain ⟨k, d, hw⟩ := hc.shown j hj
  obtain ⟨y1, hy1⟩ : ∃ y1, h.rounds[1]? = some y1 := ⟨h.rounds[1], List.getElem?_eq_getElem (by omega)⟩
  have e1 : (h.shownOwn t w j).received = (y1.2.priv j).received := by
    simp only [RoundLog.shownOwn, hw]
    rw [fold_plain hk h.rounds fun y => (y.2.priv j).received, hy1]; rfl
  obtain ⟨a, -, hp, -⟩ := hf 1 y1 hy1
  obtain ⟨s, hs, y, hy, hb⟩ := hc.replay i hi 1 le_rfl (by omega)
  rw [sentOf_one hk h i hl] at hs
  cases hs
  rw [hy1, Option.mem_some_iff] at hy
  have hb' : y1.1 i = { deal := fun b => t.plan.entry t i (h.shownOwn t w i) b } := by rw [hy]; exact hb.symm
  rw [e1, hp]
  simp only [hk, if_true]
  show (y1.1 i).deal b j = _
  rw [hb']

theorem dealers_old (t : Task G) : ∀ j ∈ t.dealers, j ∈ t.parties := by
  intro j hj
  unfold Task.dealers at hj
  split at hj
  · exact (Finset.mem_sort _).1 hj
  · exact t.holders_subset ((Finset.mem_sort _).1 (List.mem_of_mem_take hj))

theorem clean_replies (hk : t.slots = 0) (hc : h.Clean t w) (hf : Made t h)
    (haud : ∀ y ∈ h.rounds[2]?, #y.2.broadcast.audited = t.attempts ∧ y.2.broadcast.audited ⊆ range (2 * t.attempts)) :
    Replies t (h.shownOwn t w) (h.rounds.map (·.2.broadcast)) := by
  intro n r hn hr
  rw [List.getElem?_map, Option.map_eq_some_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have hlt : n < h.rounds.length := (List.getElem?_eq_some_iff.1 hy).1
  obtain ⟨a, hr', -⟩ := hf n y hy
  have hb : ∀ j ∈ t.parties, y.1 j = sentAt t (h.shownOwn t w) (h.rounds.map (·.2.broadcast)) j n := by
    intro j hj
    obtain ⟨s, hs, y', hy', he⟩ := hc.replay j hj n hn hlt
    rw [hy, Option.mem_some_iff] at hy'
    subst hy'
    unfold sentAt
    unfold RoundLog.sentOf at hs
    rw [hs]
    exact he.symm
  refine ⟨⟨?_, fun j hj => ?_⟩, fun e => ?_⟩
  · rw [hr']
    show ∑ j ∈ (if t.slots = 0 then t.dealers.toFinset else t.parties), (y.1 j).sum = _
    rw [if_pos hk]
    exact Finset.sum_congr rfl fun j hj => by rw [hb j (dealers_old t j (List.mem_toFinset.1 hj))]
  · rw [hr']
    show (if j ∈ t.parties ∧ ¬ false = true then (y.1 j).entry j else 0) = _
    rw [if_pos ⟨hj, by simp⟩, hb j hj]
  · subst e
    exact haud y hy

theorem clean_bad (planned : Planned) (hG : G.Ok) (ht : t.Ok) (hK : 0 < t.attempts) (hk : t.slots = 0) (hc : h.Clean t w)
    (hf : Made t h)
    (haud : ∀ y ∈ h.rounds[2]?, #y.2.broadcast.audited = t.attempts ∧ y.2.broadcast.audited ⊆ range (2 * t.attempts))
    (hl : 2 ≤ h.rounds.length) {i : Party G} (hi : i ∈ t.parties)
    (hfail : (t.plan.party t i).after (h.rounds.map fun y => (y.2.broadcast, y.2.broadcast.list)) = .fail) :
    Bad t (totals t (h.shownOwn t w)) := by
  refine trueRun_of planned G t _ _ hG ht hK hk (clean_agree hk hc hf hl) (clean_replies hk hc hf haud) i hi ?_
  rw [List.map_map]
  exact hfail

theorem sentOf_two (h : RoundLog G) (S : Finset (Party G)) (key : KeyInfo) (K v : ℕ) {T : Finset ℕ} (i : Party G) (hl : 3 ≤ h.rounds.length) :
    ∃ s, h.sentOf (.batch S key ⟨K, 0, v, T⟩) i 2 = some s ∧ ∀ o, (s.body o).toCoordinator = (Task.batch S key ⟨K, 0, v, T⟩).plan.roundingMessage (.batch S key ⟨K, 0, v, T⟩) i o := by
  unfold RoundLog.sentOf
  rcases hf : h.rounds with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, l⟩⟩⟩
  · simp [hf] at hl
  · simp [hf] at hl
  · simp [hf] at hl
  · exact ⟨_, rfl, fun o => rfl⟩

theorem replayed_shows_head {β γ : Type} (P : Plan) (t : Task G) (i : Party G) {p : Program Affine β} {c k} (hp : p = .step c k)
    (at' : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ) (x : PartyState G → Message G) (g : β × List OpenedRelation × ℕ → PreCommit G γ) (r : Broadcast G)
    (L : List (Broadcast G)) {s : Outgoing G (PartyState G)} (hs : (replayed (P.openings t i p at' seen n x >>= g) (r :: L))[0]? = some s)
    (o : PartyState G) : (s.body o).toCoordinator = (x o).toCoordinator ∧ (s.body o).seeds = (x o).seeds := by
  subst hp
  simp only [Plan.openings] at hs
  cases hs
  exact ⟨rfl, rfl⟩

theorem sentOf_three (h : RoundLog G) (S : Finset (Party G)) (key : KeyInfo) (K v : ℕ) {T : Finset ℕ} (hK : 4 ≤ K) (i : Party G) {s : Outgoing G (PartyState G)}
    (hl : 4 ≤ h.rounds.length) (hs : h.sentOf (.batch S key ⟨K, 0, v, T⟩) i 3 = some s) (o : PartyState G) :
    (s.body o).toCoordinator = ((Task.batch S key ⟨K, 0, v, T⟩).plan.audit (.batch S key ⟨K, 0, v, T⟩) i o (h.rounds[2]?.elim {} (·.2.broadcast))).toCoordinator ∧
    (s.body o).seeds = ((Task.batch S key ⟨K, 0, v, T⟩).plan.audit (.batch S key ⟨K, 0, v, T⟩) i o (h.rounds[2]?.elim {} (·.2.broadcast))).seeds := by
  unfold RoundLog.sentOf at hs
  rcases hf : h.rounds with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, l⟩⟩⟩⟩
  · simp [hf] at hl
  · simp [hf] at hl
  · simp [hf] at hl
  · simp [hf] at hl
  rw [hf] at hs
  change (replayed (require _ >>= _) _)[0]? = some s at hs
  unfold require at hs
  split at hs
  · have hrun : (Task.batch S key ⟨K, 0, v, T⟩).plan.program (fun n => (sqrtLow (y2.2.broadcast.sum n).1)⁻¹ • cell false n)
        (candidateOf (.batch S key ⟨K, 0, v, T⟩) y2.2.broadcast) = batchProgram (Task.batch S key ⟨K, 0, v, T⟩).row (cell true)
        (fun n => (sqrtLow (y2.2.broadcast.sum n).1)⁻¹ • cell false n) K (candidateOf (.batch S key ⟨K, 0, v, T⟩) y2.2.broadcast) := by
      simp only [Task.plan]
    have hst : Starts ((Task.batch S key ⟨K, 0, v, T⟩).plan.program (fun n => (sqrtLow (y2.2.broadcast.sum n).1)⁻¹ • cell false n)
        (candidateOf (.batch S key ⟨K, 0, v, T⟩) y2.2.broadcast)) := by
      rw [hrun]; exact starts_batching (S := Affine) _ _ _ K hK _
    obtain ⟨c, k, hck⟩ : ∃ c k, (Task.batch S key ⟨K, 0, v, T⟩).plan.program (fun n => (sqrtLow (y2.2.broadcast.sum n).1)⁻¹ • cell false n)
        (candidateOf (.batch S key ⟨K, 0, v, T⟩) y2.2.broadcast) = .step c k := by
      revert hst
      cases (Task.batch S key ⟨K, 0, v, T⟩).plan.program (fun n => (sqrtLow (y2.2.broadcast.sum n).1)⁻¹ • cell false n)
        (candidateOf (.batch S key ⟨K, 0, v, T⟩) y2.2.broadcast) with
      | step c k => exact fun _ => ⟨c, k, rfl⟩
      | _ => exact fun h => h.elim
    change (replayed (Plan.openings _ _ _ _ _ _ _ _ >>= _) _)[0]? = some s at hs
    have := replayed_shows_head _ _ _ hck _ _ _ _ _ _ _ hs o
    simpa [Task.attempts, show ¬ K = 0 by omega] using this
  · cases hs

theorem clean_audit_plain (hG : G.Ok) (S : Finset (Party G)) (key : KeyInfo) (K v : ℕ) {T : Finset ℕ} (ht : (Task.batch S key ⟨K, 0, v, T⟩).Ok) (h : RoundLog G)
    (b : Party G → Message G) (v' : View G) {w : Party G → Response G}
    (hc : RoundLog.Clean (.batch S key ⟨K, 0, v, T⟩) { h with rounds := h.rounds ++ [(b, v')] } w)
    (hf : Made (.batch S key ⟨K, 0, v, T⟩) { h with rounds := h.rounds ++ [(b, v')] })
    (haud : ∀ y ∈ h.rounds[2]?, #y.2.broadcast.audited = K ∧ y.2.broadcast.audited ⊆ range (2 * K)) (hlen : h.rounds.length = 3)
    (hfail : ¬ (h.audit (.batch S key ⟨K, 0, v, T⟩) (h.rounds[2]?.elim {} (·.2.broadcast)) b).2) :
    ∃ g < 40, ¬ RowOk (.batch S key ⟨K, 0, v, T⟩) (rowSum (.batch S key ⟨K, 0, v, T⟩) (h.rounds[2]?.elim {} (·.2.broadcast))
      (residues (.batch S key ⟨K, 0, v, T⟩) (RoundLog.shownOwn (.batch S key ⟨K, 0, v, T⟩) { h with rounds := h.rounds ++ [(b, v')] } w)) g) := by
  set h' : RoundLog G := { h with rounds := h.rounds ++ [(b, v')] } with hh'
  have hl' : h'.rounds.length = 4 := by simp [hh', hlen]
  have hf2 : h'.rounds[2]? = h.rounds[2]? := by
    simp only [hh']; exact List.getElem?_append_left (by omega)
  have hf3 : h'.rounds[3]? = some (b, v') := by
    simp only [hh']; rw [List.getElem?_append_right (by omega), hlen]; rfl
  have hK4 : 4 ≤ K := ht.2.2.2.1
  obtain ⟨y2, hy2⟩ : ∃ y2, h.rounds[2]? = some y2 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [hy2] at hfail ⊢
  refine auditTrue G (.batch S key ⟨K, 0, v, T⟩) (h'.shownOwn (.batch S key ⟨K, 0, v, T⟩) w) h y2.2.broadcast b hG ht (by show 0 < K; omega) rfl
    (clean_agree rfl hc hf (by omega))
    (haud y2 hy2).1 (haud y2 hy2).2 ⟨y2, hy2, fun i hi => ?_⟩ (fun i hi => ?_) hfail
  · obtain ⟨s, hs, y, hy, he⟩ := hc.replay i (mem_old_of_rounder hi) 2 (by omega) (by omega)
    obtain ⟨s', hs', hts⟩ := sentOf_two h' S key K v i (by omega)
    rw [hs'] at hs
    cases hs
    rw [hf2, hy2, Option.mem_some_iff] at hy
    subst hy
    rw [← he, hts]
  · obtain ⟨s, hs, y, hy, he⟩ := hc.replay i hi 3 (by omega) (by omega)
    rw [hf3, Option.mem_some_iff] at hy
    subst hy
    have := sentOf_three h' S key K v hK4 i (by omega) hs (h'.shownOwn (.batch S key ⟨K, 0, v, T⟩) w i)
    rw [hf2, hy2] at this
    have he' : s.body (h'.shownOwn (.batch S key ⟨K, 0, v, T⟩) w i) = b i := he
    rw [← he']
    exact this

end MoulinHelped.Find
