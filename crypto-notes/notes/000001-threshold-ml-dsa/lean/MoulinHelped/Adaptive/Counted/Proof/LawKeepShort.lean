import MoulinHelped.Adaptive.Counted.Proof.LawKeepLate
/-! # The rounds of four keep the families of runs -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored.Lines
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {F : Finset (Party G)} {w : World G} {e : ℕ → List (Broadcast G)} {s : State G} {a : OnlineRun G} {c : ℕ} {l : Links G × Side G}
variable [Bad]

theorem sure_close (a : OnlineRun G) (f) (s : State G) (n : Side G) : Sure (fun r => r.2.spoke = n.spoke) (close a f s n) := by
  unfold close
  dsimp only
  split
  swap; · exact .pure rfl
  refine (Sure.any _).bind ?_
  rintro (_ | y) -; · exact .pure rfl
  dsimp only
  split_ifs <;> exact (Sure.any _).bind fun _ _ => (Sure.any _).bind fun _ _ => .pure rfl
theorem sure_say (u : Vals) (a : OnlineRun G) (f x) (s : State G) (n : Side G) : Sure (fun r => (∃ y, r.1.2 = (s.formed a f y).2) ∧
    r.2.spoke = update n.spoke a.transcript (update (n.spoke a.transcript) a.party (some (c, f)))) (say c u a f x s n) := by
  unfold say
  dsimp only
  split_ifs
  · rw [bind_map_left]; exact (sure_close a f s n).bind fun r q => .pure ⟨⟨_, rfl⟩, q ▸ rfl⟩
  · rw [pure_bind]; exact .pure ⟨⟨_, rfl⟩, rfl⟩
theorem sure_round (nd : (l.1.map (·.1)).Nodup) (f x) : Sure (fun r => (r.2.1.map (·.1)).Nodup ∧
    ((∃ v, ¬ f.holds v) ∧ r.1.2 = s ∧ r.2.2.spoke = l.2.spoke ∨ (∃ y, r.1.2 = (s.formed a f y).2) ∧
      r.2.2.spoke = update l.2.spoke a.transcript (update (l.2.spoke a.transcript) a.party (some (c, f))))) (round w c a f x s l) := by
  unfold round
  refine (Sure.any _).bind fun v _ => ?_
  dsimp only
  generalize hl : (if (l.1.lookup a.transcript).isSome then l else _) = l'
  have : (l'.1.map (·.1)).Nodup ∧ l'.2.spoke = l.2.spoke := by
    rw [← hl]
    by_cases q : (l.1.lookup a.transcript).isSome
    · rw [if_pos q]; exact ⟨nd, rfl⟩
    rw [if_neg q]
    refine ⟨?_, rfl⟩
    rw [List.map_append]
    refine List.nodup_append_comm.1 (List.nodup_cons.2 ⟨fun m => q ?_, nd⟩)
    obtain ⟨y, m, o⟩ := List.mem_map.1 m
    exact List.lookup_isSome_iff.2 ⟨y, m, beq_iff_eq.2 o.symm⟩
  by_cases q : f.holds (s.last a)
  · rw [if_pos q]; exact (sure_say ..).map fun r o => ⟨this.1, .inr (this.2 ▸ o)⟩
  · rw [if_neg q]; exact .pure ⟨this.1, .inl ⟨⟨_, q⟩, rfl, this.2⟩⟩
/-- The families of runs, beside streams for pads with one table for each transcript. -/
def After (F : Finset (Party G)) (w : World G) (s : State G) (l : Links G × Side G) : Prop := (∃ e, At F w s l.2.spoke e) ∧ (l.1.map (·.1)).Nodup
theorem line_short (x : Vals) (p : PostCommit G Unit) (s : State G) (h : At F w s l.2.spoke e) (nd : (l.1.map (·.1)).Nodup)
    (po : Poised F (skel s.runs) s.fast.waits (marked s) e c a p) : Sure (fun r => After F w r.1.2 r.2) (State.fastSettle (shortHooks w c) c x p s l) := by
  obtain ⟨b, hb, rfl⟩ := skel_some po.1.1
  induction p generalizing s with
  | done _ => exact .pure ⟨⟨e, h⟩, nd⟩
  | fail => exact .pure ⟨⟨e, h⟩, nd⟩
  | send f k ih =>
    simp only [State.fastSettle, hb, Option.elim]
    refine (sure_round nd f x).bind fun r o => .pure ⟨⟨e, ?_⟩, o.1⟩
    obtain ⟨⟨v, s'⟩, l'⟩ := r
    rcases o.2 with ⟨q, rfl, u⟩ | ⟨⟨y, rfl⟩, u⟩
    · simp only [At, skel_set hb]; exact h.spoken po _ (.inl ⟨q, rfl, u⟩)
    · simp only [At, State.formed, skel_set hb]; exact h.spoken po _ (.inr ⟨rfl, u⟩)
  | ask z k ih =>
    simp only [State.fastSettle, hb, Option.elim]
    refine Sure.bind (p := fun r => (r.1.2.runs = s.runs ∧ r.1.2.fast = s.fast) ∧ r.2 = l) ((sure_serve b z).map fun _ q => ⟨q, rfl⟩) ?_
    rintro ⟨r, _⟩ ⟨⟨q, q'⟩, rfl⟩
    dsimp only at q q'
    refine ih _ _ (by simpa only [At, marked, q, q'] using h) (q ▸ hb) ?_
    simp only [marked, q, q']
    exact ⟨po.1, po.2.1, po.2.2.1, po.2.2.2.1, po.2.2.2.2 _⟩
theorem line_four (h : After F w s l) (c ts msg x) : Sure (fun r => After F w r.1.2 r.2) (State.openFour (shortHooks w s.runs.length) c ts msg x s l) := by
  unfold State.openFour
  rcases ha : s.runs[c]? with _ | a
  · exact .pure h
  dsimp only
  rcases hp : a.result with _ | _ | pool
  · exact .pure h
  · exact .pure h
  dsimp only
  split_ifs with q
  swap; · exact .pure h
  obtain ⟨⟨e, h⟩, nd⟩ := h
  have := h.open (r := { request := (ts, msg), fast := true }) (skel_get ha) hp skel_free q.1 q.2.2.1
  exact (line_short x _ _ (by simp only [At, skel_push, skel_set ha, List.length_set]; exact this.1) nd (by
    simp only [skel_push, skel_set ha, List.length_set]
    exact ⟨this.2, ⟨this.2.2.2.1, q.2.2.2, rfl, by rw [update_self]; nofun⟩, by rw [update_self]; rfl, nofun, left_four _ _ _ _ _⟩)).bind fun _ o => .pure o
theorem line_reply (h : After F w s l) (c r x) : Sure (fun r => After F w r.1.2 r.2) (State.answer (shortHooks w c) (.fastNext c r x) s l) := by
  simp only [State.answer]
  rcases ha : s.runs[c]? with _ | a
  · exact .pure h
  rcases hk : s.fast.waits.lookup c with _ | k
  · exact .pure h
  obtain ⟨⟨e, h⟩, nd⟩ := h
  obtain ⟨_, _, q, -⟩ := List.lookup_eq_some_iff.1 hk
  have := h.replied (k := k) (by simp [q]) (skel_get ha) r
  exact line_short x _ _ (by simp only [At, skel_set ha]; exact this.1) nd (by simp only [skel_set ha]; exact this.2)
end MoulinHelped.Adaptive.Stored.Lines
