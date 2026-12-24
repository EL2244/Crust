import LowerBounds.Signer.Statement.Deadline
/-! # Proof that heights are deadlines

Finitely many parties are named at any tick, and each leaves, so the network holds an item for a finite time or drops one
whose author stops. When an item arrives, each named party that could need it has stopped. -/
noncomputable section
namespace LowerBounds.Signer.Deadline.Proof
open Classical Function

variable {P : Type} {T : Terms P} {D : Design P} {S : Schedule P} {init : P → D.State}

theorem sent_later {s t : ℕ} (h : s < t) : (run D S init t).sent s = fun p => (act D S (run D S init s) s p).2 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · simp only [run, update_of_ne h.ne, ih h]
    · simp only [run, update_self]

theorem arrived_iff {d : Option P} {t s : ℕ} {p : P} {m : D.Item} :
    Arrived D S init t s p d m ↔ Sends D S init s p d m ∧ s < t ∧ (D.prompt m ∨ S s p d ≤ t) := by
  simp only [Arrived, Sends, arrived, List.mem_filter, decide_eq_true_eq]
  exact and_congr_left fun h => by rw [sent_later h.1]

theorem arrives {d : Option P} {s u : ℕ} {p : P} {m : D.Item} (hm : Sends D S init s p d m) (hu : S s p d = u) :
    Arrived D S init (max (s + 1) u) s p d m :=
  arrived_iff.2 ⟨hm, by omega, .inr (by rw [hu]; exact_mod_cast le_max_right _ _)⟩

theorem runs_of_sends {d : Option P} {s : ℕ} {p : P} {m : D.Item} (hm : Sends D S init s p d m) :
    Runs D S init p s := by
  by_contra h
  simp only [Runs, heightAt] at h
  simp [Sends, act, h] at hm

theorem left_mono {p : P} {h h' : ℕ} (hp : T.Left p h) (ht : h ≤ h') : T.Left p h' :=
  ⟨hp.1, fun e he => (hp.2 e he).trans ht⟩

theorem allLeave (h : Pairwise (Disjoint on T.committee)) : T.AllLeave := fun e p hp => by
  refine ⟨T.stop e, ⟨e, hp⟩, fun e' hp' => ?_⟩
  obtain rfl : e = e' := by_contra fun hne => Finset.disjoint_left.1 (h hne) hp hp'
  exact le_rfl

/-- There is a tick at which all parties that were named at tick `s` have left. -/
theorem all_left (h : T.AllLeave) (s : ℕ) : ∃ t, ∀ q, T.Named q s → T.Left q (T.height t) := by
  choose g hg using h
  obtain ⟨t, ht⟩ := T.passes ((Finset.range (T.height s + 1)).sup fun e =>
    (T.committee e).attach.sup fun x => g e x.1 x.2)
  refine ⟨t, ?_⟩
  rintro q ⟨e, he, hn⟩
  refine left_mono (hg e q he) (le_trans (le_trans ?_ (Finset.le_sup (f := fun e =>
    (T.committee e).attach.sup fun x => g e x.1 x.2) (b := e) (Finset.mem_range.2 ?_))) ht)
  · exact Finset.le_sup (f := fun x : {x // x ∈ T.committee e} => g e x.1 x.2) (Finset.mem_attach _ ⟨q, he⟩)
  · exact Nat.lt_succ_of_le (T.inTurn.le_apply.trans hn)

theorem deadline : Claim := by
  refine fun P T => ⟨allLeave, fun D init f wide hL hS hU => ?_⟩
  intro S
  have stop : ∀ {q t u}, T.Left q (T.height t) → t ≤ u → ¬ Runs D S init q u := fun h hu hr =>
    hS _ _ _ (left_mono h ((T.rises hu).trans (hU S _).ge)) hr
  have lasting : ∀ p s, (∀ t, ∃ u ≥ t, Runs D S init p u) → ¬ T.Named p s := fun p s h hn => by
    obtain ⟨t, ht⟩ := all_left hL s
    obtain ⟨u, hu, hr⟩ := h t
    exact stop (ht p hn) hu hr
  have fair : Fair D S init f := by
    refine ⟨fun s p q m hm h => ⟨_, arrives hm (if_neg fun h' => lasting p s
      (fun t => ⟨max t s, le_max_left _ _, (h _ (le_max_right _ _)).1⟩) h'.2)⟩, fun m G hG h => ?_⟩
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < G.card)
    obtain ⟨s, -, hs⟩ := h p hp 0
    exact ⟨_, s, p, arrives hs (if_neg fun h' => lasting p s
      (fun t => let ⟨u, hu, hm⟩ := h p hp t; ⟨u, hu, runs_of_sends hm⟩) h'.2)⟩
  have none : ∀ q t, ¬ Reads T D S init wide q t := by
    rintro q t ⟨hr, s, p, d, m, hm, -, -, hp, hq⟩
    rcases (arrived_iff.1 hm).2.2 with h | h
    · simp [hp] at h
    · simp only [S, hold] at h
      split_ifs at h with hd
      · simp at h
      · exact stop (Nat.sInf_mem (all_left hL s) q (hq.resolve_right hd)) (by exact_mod_cast h) hr
  exact ⟨fair, fun s p d m hm hp => arrived_iff.2 ⟨hm, by omega, .inl hp⟩, none, fun hN t ht => by
    obtain ⟨q, u, -, h⟩ := hN _ fair t ht
    exact none q u h, fun hw s p q m hm => ⟨_, arrives hm (if_neg (by simp [hw]))⟩⟩

end LowerBounds.Signer.Deadline.Proof
