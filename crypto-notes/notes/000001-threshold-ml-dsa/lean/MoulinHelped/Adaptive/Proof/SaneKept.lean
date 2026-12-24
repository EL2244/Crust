import MoulinHelped.Adaptive.Proof.SaneStep
import MoulinHelped.Adaptive.Proof.SaneSound
/-! # A passed session stays as it is, and stays sound -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {z z' : Stand G} {a : PrepRun G} {κ : PrepResult G} {j : Party G}

namespace Fallen
variable [Bad] {ρ : Task G → Plan} {w w' : World G} {d : Transcript G}
theorem tables_step (hw : w.TidyF ρ) (s : w.StepF ρ w') : TablesGrow w w' := by
  cases s with
  | @reply μ c r p pl =>
    rcases reply_cases hw μ c r p with e | ⟨a, ha, e⟩ | ⟨a, q, W1, v, I, T, d1, d2, d3, hI, d4, hv, e⟩ <;> rw [e]
    exacts [.refl w, .inl rfl, by unfold TablesGrow; rw [(settle_form μ q).2.1]; exact tablesGrow_of d4]
  | _ => exact .inl rfl
theorem new_step (hw : w.TidyF ρ) (s : w.StepF ρ w') {c : ℕ} {b : PrepRun G} (hb : w'.runs[c]? = some b) :
    c < w.runs.length ∨ b.transcript.past = [] := by
  have lt := (List.getElem?_eq_some_iff.1 hb).1
  cases s with
  | same => exact .inl lt
  | quiet => exact .inl (by simpa using lt)
  | begun =>
    refine (Nat.lt_or_ge c w.runs.length).imp_right fun h => ?_
    have := List.mem_of_getElem? ((List.getElem?_append_right h).symm.trans hb)
    rw [List.mem_singleton.1 this]
  | @reply μ c' r p pl =>
    rcases reply_cases hw μ c' r p with e | ⟨a, ha, e⟩ | ⟨a, q, W1, v, I, T, d1, d2, d3, hI, d4, hv, e⟩ <;> rw [e] at lt
    exacts [.inl lt, .inl (by simpa using lt), .inl (by rwa [(settle_form μ q).1, List.length_set, d1] at lt)]
omit [Bad] in
theorem sid_of_suffix {d d' : Transcript G} (t : d'.task = d.task) (s : d.past <:+ d'.past) (h : d.past ≠ []) : d'.sid = d.sid := by
  obtain ⟨l, e⟩ := s
  simp only [Transcript.sid, ← e, t, List.getLast?_append_of_ne_nil _ h]
theorem holds_step (hG : G.Ok) (hw : w.TidyF ρ) (hi : w.Idle) (s : w.StepF ρ w') (ha : a ∈ w.runs) (kept : a.result = some κ) :
    w'.holds a.transcript = w.holds a.transcript := by
  have hw' := (tidy_step hw hi s).1
  have gr := grows_step hw s
  funext j
  unfold World.holds
  rcases e : w.peerRun a.transcript j with _ | b
  · rcases e' : w'.peerRun a.transcript j with _ | b'
    · rfl
    exfalso
    obtain ⟨hb', seat, hs, rid⟩ := mate_spec e'
    obtain ⟨c, hc, f⟩ := fine_of_mem hw' hb'
    have bad : j ∈ G.corrupt := by
      by_contra up
      obtain ⟨m, M⟩ := hw.locked hG ha kept (j := j) (mem_sdiff.2 ⟨mate_task e' ▸ seat ▸ f.task.2, up⟩)
      cases e.symm.trans M.mate
    rcases new_step hw s hc with lt | nil
    · obtain ⟨y, hy, y1, -, -, -, -, -, -, y8⟩ := gr.runs c _ (List.getElem?_eq_getElem lt)
      cases hy.symm.trans hc
      have := y8 (hi _ (List.getElem_mem lt) (y1 ▸ seat ▸ bad))
      exact (mate_none hw.named).1 e b' (this ▸ List.getElem_mem lt) seat hs rid
    · exact Transcript.rid_isSome.1 hs nil
  · obtain ⟨hb, seat, hs, rid⟩ := mate_spec e
    obtain ⟨c, hc, f⟩ := fine_of_mem hw hb
    obtain ⟨y, hy, y1, y2, y3, -, y5, y6, -, y8⟩ := gr.runs c b hc
    have np := Transcript.rid_isSome.1 hs
    have ys := sid_of_suffix y2 y3 np
    rw [(mate_iff hw'.named).2 ⟨List.mem_of_getElem? hy, y1.trans seat, ys ▸ hs, ys.trans rid⟩]
    obtain ⟨I, hI, hl⟩ := World.index_isSome_iff.1 (f.mate np).2
    have rest : y.own.1.received = b.own.1.received ∧ y.own.2 = b.own.2 := by
      by_cases bad : j ∈ G.corrupt
      · rw [y8 (hi b hb (seat ▸ bad))]; exact ⟨rfl, rfl⟩
      obtain ⟨m, M⟩ := hw.locked hG ha kept (j := j) (mem_sdiff.2 ⟨mate_task e ▸ seat ▸ f.task.2, bad⟩)
      cases e.symm.trans M.mate
      have l1 := M.long; have l2 := M.past
      refine ⟨gr.handed hc hy ?_, (y6 (by omega)).2⟩
      split_ifs with h0
      · omega
      · have := l1.2.2 (mate_task e ▸ h0); omega
    simp only [Option.elim, World.own, ys, hI, Option.bind_some, (tables_step hw s).lookup hl, y5 np, y1, rest.1, rest.2]
theorem sound_congr (e : w'.holds d = w.holds d) : w'.Sound ρ d ↔ w.Sound ρ d := by
  have p : w'.points ρ d = w.points ρ d := by funext b j; simp only [World.points, e]
  have k : w'.pointsK d = w.pointsK d := by funext b j; simp only [World.pointsK, e]
  simp only [World.Sound, World.dealt, p, k]
omit [Bad] in
theorem walk_more {β : Type} {p : Program Affine β} {n : Bool → ℕ} {seen s : List OpenedRelation} {γ γ' : List (Got G)} {b : β}
    (h : reach p n seen γ = some (.inl (b, s, γ'))) (more : List (Broadcast G)) :
    walk p n seen (γ.map (·.1) ++ more) = some (b, s, γ'.map (·.1) ++ more) := by
  induction γ generalizing p n seen with
  | nil => cases p <;> simp_all [reach, walk]
  | cons g γ ih =>
    cases p with
    | done b' => simp only [reach, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    | fail => simp [reach] at h
    | step c k => exact ih h
theorem trace_lock {P : Plan} {t : Task G} {l : List (Broadcast G)} {e : Finset (Party G)} (hn : t.receivers = ∅) (long : 3 ≤ l.length)
    (h : P.stage t (⟨t, l⟩ : Transcript G).gots = some (.inl (.lock e κ))) :
    ∃ out seen γ, ∀ r, P.trace ⟨t, r :: l⟩ = some (out, seen, γ ++ [r]) := by
  obtain ⟨l, rfl⟩ : ∃ l', l = List.reverse l' := ⟨l.reverse, by simp⟩
  match l, long with
  | r₁ :: r₂ :: r₃ :: l, _ =>
    simp only [Transcript.gots, List.reverse_reverse, List.map_cons, Plan.stage, if_pos hn, Plan.engineStage] at h
    split_ifs at h
    split at h
    · cases h
    · cases h
    rename_i out seen γ hr
    refine ⟨out, seen, γ.map (·.1), fun r => ?_⟩
    have := walk_more hr [r]
    simp only [List.map_map, Function.comp_def, List.map_id'] at this
    simpa [Plan.trace, Transcript.reply, squares] using this
end Fallen

/-- Each passed session is sound for the parties that have not fallen. -/
def Stand.Sounds (z : Stand G) : Prop := letI := Bad.of z.fallen
  ∀ a ∈ z.w.runs, a.result.isSome → z.w.Sound Task.plan a.transcript
/-- A move adds no commit, or it is the first pass of a session, by a party that has not fallen. -/
theorem Stand.Tidy.first (h : z.Tidy) (s : z.Steps z') : z'.w.committed = z.w.committed ∨
    ∃ (c : ℕ) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (v : Party G → OutputShares), z'.w.runs[c]? = some a ∧ a.party ∉ z.fallen ∧ a.result = some κ ∧ a.transcript.sid = some I ∧ z.w.committed.lookup I = none ∧
      z'.w.committed = z.w.committed ++ [(I, v)] ∧ ∀ b ∈ z'.w.runs, b.transcript.sid = some I → b.result.isSome → b = a := by
  let _ := Bad.of z.fallen
  obtain ⟨-, s⟩ := s
  generalize z'.w = w' at s
  cases s with
  | @reply μ c r p pl =>
    rcases Fallen.reply_cases h.tidy μ c r p with e | ⟨a, ha, e⟩ | ⟨a, q, W1, v, I, T, d1, d2, d3, hI, d4, hv, e⟩ <;> rw [e]
    · exact .inl rfl
    · exact .inl rfl
    obtain ⟨sf1, -, -, sf4⟩ := settle_form μ (W := W1) (c := c) (b := heard a r p v) q
    rcases sf4 with ⟨hp, -⟩ | ⟨κ, J, u, rfl, hJ, hn, hp⟩
    · exact .inl (hp.trans d3)
    have lt := (List.getElem?_eq_some_iff.1 T.get).1
    refine .inr ⟨c, finish W1 (heard a r p v) (.done κ), κ, J, u, by rw [sf1, d1]; exact List.getElem?_set_self lt,
      fun hh => (Fallen.idle_next h.idle T d1 (v := v) μ).1 (by rwa [corrupt_of]), rfl, hJ, d3 ▸ hn, d3 ▸ hp, fun b hb hs hr => ?_⟩
    rw [sf1, d1] at hb
    refine (List.mem_or_eq_of_mem_set hb).resolve_left fun hb => ?_
    have := lookup_isSome_iff.2 ((h.tidy.passed.2 J).2 ⟨b, hb, hs, hr⟩)
    rw [← d3, hn] at this; cases this
  | _ => exact .inl rfl
/-- A move does not change what a party that has not fallen holds in a passed session. -/
theorem Stand.Tidy.holds_step (fit : G.Fit) (h : z.Tidy) (s : z.Steps z') (ha : a ∈ z.w.runs) (kept : a.result = some κ) :
    @World.holds (Bad.of z.fallen) G z'.w a.transcript = @World.holds (Bad.of z.fallen) G z.w a.transcript :=
  let _ := Bad.of z.fallen; Fallen.holds_step (h.ok fit) h.tidy h.idle s.2 ha kept
/-- Soundness does not read the last reply. -/
theorem World.TidyF.sound_pass [Bad] {w : World G} {b : PrepRun G} (hG : G.Ok) (hw : w.TidyF Task.plan) (ha : a ∈ w.runs) (hb : b ∈ w.runs)
    (kept : a.result.isSome) (kept' : b.result.isSome) (e : b.transcript.sid = a.transcript.sid) :
    w.Sound Task.plan b.transcript ↔ w.Sound Task.plan a.transcript := by
  obtain ⟨κ, kept⟩ := Option.isSome_iff_exists.1 kept
  obtain ⟨κ', kept'⟩ := Option.isSome_iff_exists.1 kept'
  obtain ⟨-, task, tail⟩ := hw.same_pass hG ha kept hb kept' e
  obtain ⟨c, hc, f⟩ := Fallen.fine_of_mem hw ha
  obtain ⟨c', hc', f'⟩ := Fallen.fine_of_mem hw hb
  have long := Fallen.kept_long hG f kept
  have long' := (Fallen.kept_long hG f' kept').1
  have lock := fun h0 => Fallen.lock_at hw hc h0 kept
  have holds : w.holds b.transcript = w.holds a.transcript := by funext j; simp only [World.holds, World.peerRun, e]
  generalize a.transcript = d at *
  generalize b.transcript = d' at *
  obtain ⟨t, _ | ⟨r, l⟩⟩ := d
  · simp at long
  obtain ⟨t', _ | ⟨r', l'⟩⟩ := d'
  · simp at long'
  cases task; cases tail
  have p : w.points Task.plan ⟨t, r' :: l⟩ = w.points Task.plan ⟨t, r :: l⟩ := by funext b j; simp only [World.points, holds]
  have k : w.pointsK ⟨t, r' :: l⟩ = w.pointsK ⟨t, r :: l⟩ := by funext b j; simp only [World.pointsK, holds]
  simp only [World.Sound, World.dealt, p, k]
  simp only [List.length_cons] at long
  refine and_congr (forall₂_congr fun h0 hn => and_congr_right' ?_) (forall_congr' fun hk => ?_)
  · obtain ⟨x, -, -, st⟩ := lock h0
    have up : (⟨t, r :: l⟩ : Transcript G).upto ((r :: l).length - 1) = ⟨t, l⟩ := by simp [Transcript.upto]
    rw [up] at st
    obtain ⟨out, seen, γ, tr⟩ := Fallen.trace_lock hn (by have := long.2.1 hn; omega) st
    simp only [tr, Option.mem_def, Option.some.injEq, forall_eq']
  · have same (n : ℕ) (hn : n ≤ 17) : (⟨t, r' :: l⟩ : Transcript G).reply n = (⟨t, r :: l⟩ : Transcript G).reply n := by
      have := long.2.2 hk
      simp only [Transcript.reply, List.reverse_cons, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    have ch : Packed.checked t (⟨t, r' :: l⟩ : Transcript G).reply = Packed.checked t (⟨t, r :: l⟩ : Transcript G).reply := by
      unfold Packed.checked Packed.checkedAt Packed.got; rw [same 3 (by omega), same 11 (by omega)]
    have sp : Packed.spent t (⟨t, r' :: l⟩ : Transcript G).reply = Packed.spent t (⟨t, r :: l⟩ : Transcript G).reply := by
      unfold Packed.spent; rw [same 3 (by omega), same 7 (by omega)]
    simp only [Packed.Sound, ch, sp]
theorem Stand.sounds_init : (Stand.init : Stand G).Sounds := fun _ h => nomatch h
theorem Stand.Sounds.step (fit : G.Fit) (h : z.Tidy) (s : z.Steps z') (hs : z.Sounds) (clean : ¬ z.Spoils z') : z'.Sounds := by
  have h' := h.step s
  have e : z'.fallen = z.fallen := congrArg List.toFinset s.1
  have tidy' := h'.tidy
  unfold Stand.Sounds Stand.Spoils at *
  rw [e] at tidy' clean ⊢
  let _ := Bad.of z.fallen
  intro b hb kept
  obtain ⟨c, hc, f⟩ := Fallen.fine_of_mem tidy' hb
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 kept
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2
    (List.ne_nil_of_length_pos (by have := (Fallen.kept_long (h.ok fit) f hκ).1; omega) : b.transcript.past ≠ []))
  have old (m : I ∈ z.w.committed.map (·.1)) : z'.w.Sound Task.plan b.transcript := by
    obtain ⟨a, ha, hs', ka⟩ := (h.tidy.passed.2 I).1 m
    obtain ⟨ca, hca, fa⟩ := Fallen.fine_of_mem h.tidy ha
    obtain ⟨y, hy, -, -, -, -, -, -, -, y8⟩ := (h.grows s).runs ca a hca
    rw [y8 (Fallen.idle_of_kept fa ka)] at hy
    obtain ⟨κa, hκa⟩ := Option.isSome_iff_exists.1 ka
    exact (tidy'.sound_pass (h.ok fit) (List.mem_of_getElem? hy) hb ka kept (hI.trans hs'.symm)).2
      ((Fallen.sound_congr (h.holds_step fit s ha hκa)).2 (hs a ha ka))
  have mem := (tidy'.passed.2 I).2 ⟨b, hb, hI, kept⟩
  rcases h.first s with same | ⟨c, a, κ, J, v, -, -, -, -, -, more, -⟩
  · exact old (same ▸ mem)
  rw [more, List.map_append, List.mem_append] at mem
  refine mem.elim old fun m => ?_
  obtain rfl : I = J := List.mem_singleton.1 m
  by_contra bad
  exact clean ⟨by simp [more], (I, v), by simp [more], b, hb, hI, kept, bad⟩
theorem Stand.Sounds.without (fit : G.Fit) (h : z.Tidy) (may : z.May j) (hs : z.Sounds) : (z.without j).Sounds := by
  intro b hb kept
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (without_runs ▸ hb)
  have sub : z.fallen ⊆ (z.without j).fallen := by rw [Stand.fallen_without]; exact subset_insert _ _
  exact (@Fallen.sound_congr G (Bad.of (z.without j).fallen) _ _ _ a.transcript (without_holds.trans (frozen_holds sub).symm)).2
    (h.sound fit sub ha (h.without may).bears (hs a ha kept))
end MoulinHelped.Adaptive
