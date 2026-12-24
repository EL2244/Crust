import ExactSeeds.Robust.Proof.StepReplyFoldOne
/-! Moves of a run, and one reply in both games. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}
variable {st₂ : X.St} {w w₁ w₂ : List Reply} {z : Reply} {live : Bool}

theorem keeps_refl (st : X.St) : Keeps st st :=
  ⟨fun h => ⟨_, h, rfl, id, id, id⟩, id, fun h => ⟨_, h, .refl _⟩, id, id, id, id, id, id, id⟩
theorem keeps_trans (h : Keeps st st₁) (h' : Keeps st₁ st₂) : Keeps st st₂ where
  batch k := let ⟨_, k₁, a⟩ := h.batch k; let ⟨B, k₂, b⟩ := h'.batch k₁
    ⟨B, k₂, b.1.trans a.1, b.2.1 ∘ a.2.1, b.2.2.1 ∘ a.2.2.1, b.2.2.2 ∘ a.2.2.2⟩
  approves := h'.approves ∘ h.approves
  runs k := let ⟨_, k₁, a⟩ := h.runs k; let ⟨z, k₂, b⟩ := h'.runs k₁; ⟨z, k₂, b.1.trans a.1, a.2.1.trans b.2.1, a.2.2 ∘ b.2.2⟩
  joined := h'.joined ∘ h.joined
  done := h'.done ∘ h.done
  audits := h'.audits ∘ h.audits
  settled := h'.settled ∘ h.settled
  errors := h'.errors ∘ h.errors
  seen := h'.seen ∘ h.seen
  signed := h'.signed ∘ h.signed
theorem act_live (q : Local X.Γ) (s : Step) :
    ∃ b : Bool, (b ↔ OnAfter s) ∧ (q.act n ⟨r, w, true⟩ s).runs = q.runs.set n ⟨r, w, b⟩ := by
  cases s
  case release a => exact ⟨false, by simp [OnAfter], List.set_set ..⟩
  case stop => exact ⟨false, by simp [OnAfter], List.set_set ..⟩
  all_goals
    refine ⟨true, by simp [OnAfter], ?_⟩
    unfold Local.act
    split <;> first | rfl | contradiction
theorem Moved.refl (run : (st.party i).runs[n]? = some ⟨r, w, true⟩) : Moved st st i n r w w true where
  reach := id
  keeps := keeps_refl st
  batches := rfl
  values := rfl
  errors := rfl
  old := run
  pre := List.prefix_rfl
  runs j := by
    split_ifs with h
    · obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 run
      rw [h, ← e, List.set_getElem_self]
    · rfl
  low _ _ _ a b := (b a).elim
  band _ _ _ _ a b := (b a).elim
theorem Moved.trans (h : Moved st st₁ i n r w w₁ true) (h' : Moved st₁ st₂ i n r w₁ w₂ live) : Moved st st₂ i n r w w₂ live where
  reach := h'.reach ∘ h.reach
  keeps := keeps_trans h.keeps h'.keeps
  batches := h'.batches.trans h.batches
  values := h'.values.trans h.values
  errors := h'.errors.trans h.errors
  old := h.old
  pre := h.pre.trans h'.pre
  runs j := by
    rw [h'.runs]
    split_ifs with e
    · rw [h.runs, if_pos rfl, List.set_set]
    · rw [h.runs, if_neg e]
  low w' a g p q s := by
    by_cases e : w' <+: w₁
    · exact h'.keeps.seen (h.low w' a g e q s)
    · exact h.values ▸ h'.low w' a g p e s
  band w' a g D p q s := by
    by_cases e : w' <+: w₁
    · exact h'.keeps.seen (h.band w' a g D e q s)
    · exact h.values ▸ h'.band w' a g D p e s
/-- A step of party `i` that keeps batches, values and errors. -/
theorem Moved.of_next {q : Local X.Γ} (nx : Next X.C X.cap (hintOf X.H X.pk) X.topOf st st₁)
    (b : st₁.batches = st.batches) (vs : st₁.values = st.values) (er : st₁.errors = st.errors) (pa : st₁.party = update st.party i q)
    (old : (st.party i).runs[n]? = some ⟨r, w, true⟩) (pre : w <+: w₁) (ru : q.runs = (st.party i).runs.set n ⟨r, w₁, live⟩)
    (one : ∀ w', w' <+: w₁ → ¬ w' <+: w → w' = w₁ ∧ ∀ y ∈ seenAt st.values r w₁, y ∈ st₁.seen) :
    Moved st st₁ i n r w w₁ live where
  reach h := h.step nx fun _ _ => by rw [vs]
  keeps := nx.keeps
  batches := b
  values := vs
  errors := er
  old := old
  pre := pre
  runs j := by
    rw [pa]
    split_ifs with e
    · rw [e, update_self, ru]
    · rw [update_of_ne e]
  low w' a g p q s := by
    obtain ⟨rfl, k⟩ := one w' p q
    have s : stepOf r w' = .low a g := s
    refine k _ ?_
    simp only [seenAt, s, List.mem_singleton]
  band w' a g D p q s := by
    obtain ⟨rfl, k⟩ := one w' p q
    have s : stepOf r w' = .band a g D := s
    refine k _ ?_
    simp only [seenAt, s, List.mem_singleton]; rfl
/-- Both games take one reply. -/
theorem both_reply (same : Same st st') (run : (st'.party i).runs[n]? = some ⟨r, w, true⟩) (hi : i ∉ X.C)
    (ok : Allowed X.C (hintOf X.H X.pk) X.topOf st' r w z) : ∃ st₁ st₁', ∃ live : Bool,
    memo (.reply i n z) st = pure (.done, st₁) ∧ X.engine (.reply i n z) st' = .pure (answerAt st'.values r (w ++ [z]), st₁') ∧
      Same st₁ st₁' ∧ Moved st' st₁' i n r w (w ++ [z]) live ∧ (live ↔ OnAfter (stepOf r (w ++ [z]))) ∧
      (st₁'.party i).runs[n]? = some ⟨r, w ++ [z], live⟩ := by
  obtain ⟨b, hb, ru⟩ := act_live (n := n) (r := r) (w := w ++ [z]) (st'.party i) (stepOf r (w ++ [z]))
  have run' : (st.party i).runs[n]? = some ⟨r, w, true⟩ := by rw [same]; exact run
  have mv : Moved st' { moveTo st' i n r w z with seen := seenAt st'.values r (w ++ [z]) ++ st'.seen, given := givenAt st' r w z }
      i n r w (w ++ [z]) b := by
    refine .of_next (.reply i n r w z _ _ st'.values run hi ok ?_) rfl rfl rfl rfl run (List.prefix_append _ _) ru
      fun w' p q => ⟨(List.prefix_concat_iff.1 p).resolve_right q, fun y hy => List.mem_append_left _ hy⟩
    unfold seenAt
    split
    · rename_i a g h
      exact .inr ⟨a, _, rfl, .inl ⟨g, h⟩⟩
    · rename_i a g D h
      exact .inr ⟨a, _, rfl, .inr ⟨g, D, h⟩⟩
    · exact .inl rfl
  refine ⟨_, _, b, memo_reply run' fun a q => by rw [same]; exact started_release (st := st') run ok q, engine_reply run hi ok, ?_, mv, hb, ?_⟩
  · unfold Same; rw [same]; rfl
  · rw [mv.runs, if_pos rfl, List.getElem?_set_self (List.getElem?_eq_some_iff.1 run).1]
end ExactSeeds.Robust.Proof.Setup.Taking
