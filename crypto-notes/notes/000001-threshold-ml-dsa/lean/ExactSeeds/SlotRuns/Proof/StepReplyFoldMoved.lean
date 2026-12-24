import ExactSeeds.SlotRuns.Proof.FactsOrder
import ExactSeeds.SlotRuns.Proof.StepReplyOrder
import ExactSeeds.SlotRuns.Proof.StepReplyFoldOne
/-! Moves of a run, and one reply in both games. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}
open ExactSeeds.Proof (put Allowed Next Extends act_tokens)
variable {st₂ : X.St} {r : RunReq X.Γ.N} {w w₁ w₂ : List Reply} {z : Reply} {live : Bool}

theorem act_live (q : Protocol.Local X.Γ.N) (s : ExactSeeds.Step) :
    ∃ b : Bool, (b ↔ OnAfter s) ∧ (q.act X.Γ n ⟨r, true, w, true⟩ s).runs = q.runs.set n ⟨r, true, w, b⟩ := by
  cases s
  case release a => exact ⟨false, by simp [OnAfter], List.set_set ..⟩
  case stop => exact ⟨false, by simp [OnAfter], List.set_set ..⟩
  all_goals
    refine ⟨true, by simp [OnAfter], ?_⟩
    unfold Protocol.Local.act
    split <;> first | rfl | (split_ifs <;> rfl) | contradiction
theorem Moved.refl (run : (st.party i).runs[n]? = some ⟨r, true, w, true⟩) : Moved st st i n r w w true where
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
  tokens _ _ := id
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
  tokens j y e := h.tokens j y (h'.tokens j y e)
  low w' a g p q s t := by
    by_cases e : w' <+: w₁
    · refine h'.keeps.seen (h.low w' a g e q s fun j hj hc => ?_)
      by_cases e' : j = i
      · exact ⟨_, e' ▸ List.mem_of_getElem? h'.old, rfl, rfl, e⟩
      · have := t j hj hc
        rwa [h'.runs, if_neg e'] at this
    · exact h.values ▸ h'.low w' a g p e s t
  band w' a g D p q s := by
    by_cases e : w' <+: w₁
    · exact h'.keeps.seen (h.band w' a g D e q s)
    · exact h.values ▸ h'.band w' a g D p e s
/-- A step of party `i` that keeps batches, values and errors. -/
theorem Moved.of_next {q : Protocol.Local X.Γ.N} (nx : Next X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st st₁)
    (b : st₁.batches = st.batches) (vs : st₁.values = st.values) (er : st₁.errors = st.errors) (pa : st₁.party = update st.party i q)
    (old : (st.party i).runs[n]? = some ⟨r, true, w, true⟩) (pre : w <+: w₁) (ru : q.runs = (st.party i).runs.set n ⟨r, true, w₁, live⟩)
    (tk : ∀ y ∈ q.tokens, y ∈ (st.party i).tokens) (one : ∀ w', w' <+: w₁ → ¬ w' <+: w → w' = w₁ ∧ ∀ y ∈ seenAt st₁ r w₁, y ∈ st₁.seen) :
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
  tokens j y h := by
    rw [pa] at h
    by_cases e : j = i
    · rw [e, update_self] at h; exact e ▸ tk y h
    · rwa [update_of_ne e] at h
  low w' a g p q s t := by
    obtain ⟨rfl, k⟩ := one w' p q
    have s : X.stepOf r w' = .low a g := s
    have all (k) : Shows X.Γ X.C st₁ r w' k := fun _ => by
      rw [filter_true_of_mem fun j hj => (Classical.em (j ∈ X.C)).imp id (t j hj)]
      exact (X.fits.profile.opens _ k).1
    refine k _ ?_
    simp only [seenAt, s, if_pos all, vs, List.mem_singleton]
  band w' a g D p q s := by
    obtain ⟨rfl, k⟩ := one w' p q
    have s : X.stepOf r w' = .band a g D := s
    refine k _ ?_
    simp only [seenAt, s, vs, List.mem_singleton]; rfl
/-- Both games take one reply. -/
theorem both_reply (s : Same st st') (run : (st'.party i).runs[n]? = some ⟨r, true, w, true⟩) (hi : i ∉ X.C)
    (ok : Allowed X.Γ X.C (hintOf X.Γ X.H X.pk) X.topOf st' r w z) : ∃ st₁ st₁', ∃ live : Bool,
    (X.boxed μ).rules (.reply i n z) st = pure (.done, st₁) ∧ X.engine (.reply i n z) st' = .pure (answerAt st₁' r (w ++ [z]), st₁') ∧
      Same st₁ st₁' ∧ Moved st' st₁' i n r w (w ++ [z]) live ∧ (live ↔ OnAfter (X.stepOf r (w ++ [z]))) := by
  obtain ⟨b, hb, ru⟩ := act_live (n := n) (r := r) (w := w ++ [z]) (st'.party i) (X.stepOf r (w ++ [z]))
  have run' : (st.party i).runs[n]? = some ⟨r, true, w, true⟩ := by rw [s]; exact run
  refine ⟨_, { moveTo st' i n r (w ++ [z]) with
    seen := seenAt (moveTo st' i n r (w ++ [z])) r (w ++ [z]) ++ st'.seen, given := givenAt st' r w z }, b,
    left_reply run' fun a q => by rw [s]; exact started_release (st := st') run ok q, engine_reply run hi ok, ?_, ?_, hb⟩
  · unfold Same; rw [s]; rfl
  · refine .of_next (.reply i n r w z _ _ st'.values run hi ok ?_) rfl rfl rfl rfl run (List.prefix_append _ _) ru
      (act_tokens _ _ _ _ _) fun w' p q => ⟨(List.prefix_concat_iff.1 p).resolve_right q, fun y hy => List.mem_append_left _ hy⟩
    unfold seenAt
    split
    · rename_i a g h
      split_ifs with k
      · exact .inr ⟨a, _, rfl, .inl ⟨g, h, k⟩⟩
      · exact .inl rfl
    · rename_i a g D h
      exact .inr ⟨a, _, rfl, .inr ⟨g, D, h⟩⟩
    · exact .inl rfl
end ExactSeeds.SlotRuns.Proof.Setup
