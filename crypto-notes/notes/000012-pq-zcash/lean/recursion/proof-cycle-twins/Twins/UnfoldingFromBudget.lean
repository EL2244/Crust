import Twins.VerifierVariants
import Twins.LazyProbability
/-! The unfolding theorem from a budget. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D0 E : L T}

/-- TV accepts u on logged calls -/
def AccTV (S : Sys T) (D : L T) (u : Node T) : Prop := ∃ Rs, run (get D) (S.TV u Rs) = some ()
/-- TVm accepts u on logged calls, with a memo made by accepting runs on logged calls -/
def AccM (S : Sys T) (D : L T) (u : Node T) : Prop :=
  ∃ M Rs M', S.Memo (get D) M ∧ run (get D) (S.TVm M u Rs) = some M'
/-- the nested verifier accepts u on logged calls -/
def AccN (S : Sys T) (D : L T) (u : Node T) : Prop := ∃ R, run (get D) (S.TVn u R) = some ()
/-- At every moment D from set-up D0 to the final log E, each accepted object unfolds, and all
unfoldings together have at most size D / s nodes. -/
def Always (S : Sys T) (acc : L T → Node T → Prop) (s : ℕ) (D0 E : L T) : Prop := ∀ D, D0 <:+ D → D <:+ E →
  (∀ u, acc D u → S.Unfolds s E D u) ∧
  ∀ Z : Finset T.C, (∀ z ∈ Z, ∃ u a, acc D u ∧ Relation.ReflTransGen (S.Child D) u a ∧ S.one a = some z) →
    Z.card * s ≤ S.size D
/-- an event shows among the first Q entries in classes -/
def Shows (S : Sys T) (Q : ℕ) (E : L T) : Prop := ∃ D, D <:+ E ∧ S.size D ≤ Q ∧ ¬ Free S.Ev D

theorem AccTV.accM {D u} (a : S.AccTV D u) : S.AccM D u :=
  let ⟨Rs, r⟩ := a; let ⟨M', e⟩ := Option.isSome_iff_exists.1 (TVm_empty.2 r); ⟨∅, Rs, M', .nil, e⟩
theorem Always.mono {acc acc' : L T → Node T → Prop} {s} (i : ∀ D u, acc' D u → acc D u) (h : S.Always acc s D0 E) :
    S.Always acc' s D0 E := fun D a b => ⟨fun u x => (h D a b).1 u (i D u x), fun Z z => (h D a b).2 Z fun y m =>
      let ⟨u, c, x, w⟩ := z y m; ⟨u, c, i D u x, w⟩⟩

theorem always_of {acc : L T → Node T → Prop} (i : ∀ D u, S.Keys D → Free S.Ev D → acc D u → S.Settled D u)
    (H : S.Sound) (k : S.Keys D0) (h : Free S.Ev E) {s} (hs : ∀ i, s ≤ S.len i + 1) : S.Always acc s D0 E := by
  intro D a b
  have f := h.suffix b
  have K := k.mono f a
  refine ⟨fun u x => (i D u K f x).unfolds H K h b hs, fun Z hZ => count K (Ev.noClash f) hs Z fun z m => ?_⟩
  obtain ⟨u, c, x, r, w⟩ := hZ z m
  obtain ⟨o, y, -⟩ := (i D u K f x).reach H K f r
  exact ⟨c, o, y.1, w⟩
/-- **The unfolding theorem off the events**, with memos. -/
theorem always (H : S.Sound) (k : S.Keys D0) (h : Free S.Ev E) {s} (hs : ∀ i, s ≤ S.len i + 1) :
    S.Always S.AccM s D0 E :=
  always_of (fun _ _ K f ⟨_, _, _, m, r⟩ => .of_TVm K (Ev.noClash f) m r) H k h hs
theorem alwaysN (H : S.Sound) (N : S.Nested) (k : S.Keys D0) (h : Free S.Ev E) {s} (hs : ∀ i, s ≤ S.len i + 1) :
    S.Always S.AccN s D0 E := always_of (fun _ _ K f ⟨_, r⟩ => .of_TVn H N K f r) H k h hs

/-- the cell count gives Q -/
theorem spent (H : S.Sound) (K : S.Keys D0) {k} (a : S.Adds k) {W : World T} {q n Q} (b : W.Bound q n)
    (hQ : S.size D0 + q + n * (k + 1) ≤ Q) : S.Spent (W.prog S) D0 Q :=
  fun _ _ x _ s f => (world_pays H a W b K x s f).trans hQ
theorem spentM (H : S.Sound) (K : S.Keys D0) {k} (a : S.Adds k) {W : World T} {M q n Q} (b : W.Bound q n)
    (hQ : S.size D0 + q + n * (k + 2) ≤ Q) : S.Spent (W.progM S M) D0 Q :=
  fun _ _ x _ s f => (world_paysM H a W b K x s f).trans hQ

variable [Fintype T.V] [Nonempty T.V]
theorem pr_event {α} {P : P T α} {Q} (b : S.Spent P D0 Q) : pr P D0 (fun E => ¬ Free S.Ev E) ≤ pr P D0 (S.Shows Q) :=
  pr_mono fun r E x n => by_contra fun m => n (free_of_bound (b r E x) m)

/-- Two phases: set-up calls su, then a game whose loss is at most κ after a good set-up. -/
theorem two_phase {α} (su : P T α) (K : L T → Prop) (g : L T → ℝ) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : ∀ D, g D ≤ 1)
    (h : ∀ r D, Ends su [] r D → K D → g D ≤ κ) : ex (fun _ D => g D) su [] ≤ κ + pr su [] fun D => ¬ K D := by
  rw [← ex_const (P := su) (D := []) κ, pr, ← ex_add]
  refine ex_mono fun r D x => ?_
  by_cases c : K D
  · simpa [c] using h r D x c
  · simp only [c, not_false_eq_true, ite_true]; linarith [h1 D]
end LazyTwins.Sys
