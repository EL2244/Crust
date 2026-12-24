import RobustTables.Proof.Sound.BooksList

/-! # Progress: a run that meets no luck ends with sound books -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
namespace Session
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {key : Key} {g : X.Fixed} {Z : X.Cheats} {next : Books p → Turn p}
  {B : Books p} {u u' : Both' Z} {ε : ℝ} {Q : ℕ}

theorem Inv.session (k : Keeps) (k' : KeepsNet) (pr : Prepares) (sv : Serves) (fine : X.Fine C C' ε) {n B'} (i : Inv C C' key g Z next B u)
    (h : Runs' C C' Q key g Z (session' key.pub Q next n B) u B' u') : Inv C C' key g Z next B' u' := by
  induction n generalizing B u with
  | zero => obtain ⟨rfl, rfl⟩ := h; exact i
  | succ n ih =>
    rw [session'] at h
    by_cases ad : B.Admits X Q (next B)
    · rw [if_pos ad] at h
      cases nx : next B with
      | batch b size =>
        simp only [nx, path_bind, path_map] at h ad
        obtain ⟨_, w, ⟨r, h1, rfl⟩, h2⟩ := h
        exact ih (i.batch k k' pr fine nx ad (runs_plain.1 h1)) h2
      | list l plan =>
        simp only [nx, path_bind, path_map] at h ad
        obtain ⟨_, w, ⟨r, h1, rfl⟩, h2⟩ := h
        exact ih (i.list k k' sv fine ad h1) h2
      | rest => rw [nx] at ad; exact ad.elim
    · rw [if_neg ad] at h
      exact ih i h

/-- The order for the key. -/
theorem start (k : Keeps) (fine : X.Fine C C' ε) {r} (h : Runs C C' Q key g Z (order .key) ({ own := Z.start }, {}, {}, {}) r u') :
    r = none ∨ r = some key.pub ∧ Inv C C' key g Z next {} u' := by
  have h := (runs_order.1 h).1
  have sane := (Sane.plays k fine h (k p X C C' Q ε key g fine).1).1
  simp only [Carries, network, aloud, naming, signers, path_bind, path_pure] at h
  obtain ⟨_, _, ⟨a, s₁, h1, x, s₂, h2, rfl, rfl⟩, y, _, ⟨m, s₃, h3, _, s₄, h4, rfl, rfl⟩, e, e'⟩ := h
  obtain ⟨e1, h1⟩ := (plays_late (by simp) (by simp)).1 h1
  obtain ⟨a', Bk, V', h5, h6⟩ := (mem_step_call (by exact ⟨trivial, trivial⟩)).1 h1
  simp only [Book.step, if_false, path_map, vault, path_call, Vaults, Stays, if_true, Vault.answer, PMF.mem_support_pure_iff, Prod.mk.injEq, pure] at h5
  obtain ⟨_, ⟨rfl, rfl⟩, rfl, rfl⟩ := h5
  have q2 := tell_quiet h2
  have q3 := tell_quiet h3
  have h4 := (Prod.mk.inj (mem_fixed_pure.1 (plays_play.1 h4))).2
  have h6 : (a, s₁.2) = _ := h6
  obtain ⟨ea, es⟩ := Prod.mk.inj h6
  obtain ⟨er, eN⟩ := Prod.mk.inj e
  by_cases t : KeyTest key.2
  · refine .inr ⟨by rw [er, ea]; exact if_pos t, ?_⟩
    have f : s₃.1 = {} := (q3.front.trans q2.front).trans e1
    have w : s₃.2.1 = _ := (q3.held.trans q2.held).trans (congrArg Prod.fst es)
    have fx : m.2.fixed = ∅ := q3.fixed.trans q2.fixed
    have f' : u'.2.1 = { names := update (fun _ => none) none (some m.1.1) } := by rw [e', h4, f]; simp [Front.note]; rfl
    have w' : u'.2.2.1 = s₃.2.1 := by rw [e', h4]
    refine ⟨⟨sane, ⟨fun y hy => ?_, eN ▸ q3.holds (q2.holds fun _ _ h => by cases h)⟩, ?_, by simp [f']⟩, by simp, Nat.zero_le _, by simp,
      fun b _ => ?_, ?_, by simp [Begun], by simp, by simp, ?_, by simp [Books.given], by simp [Books.given], by simp, by simp, by simp, by simp [Books.given]⟩
    · simp [eN, fx] at hy
    · simp [w', w, Core.note, Desk.note, t]
    · constructor <;> simp [f', w', w, Core.note, Desk.note]
    · simp [w', w, Core.note, Desk.note]
    · simp [w', w]
  · exact .inl (by rw [er, ea]; exact if_neg t)

theorem mem_honestly {F : X.Front} {V : Vault p} {l : List Name} {m} (h : m ∈ (fixed g (honestly C' key F V l)).support) :
    ∀ a ∈ l, m a = g.honest C' key F V a := by
  suffices ∀ (l : List Name) (z : Name → p.Party → Sent), m ∈ (fixed g (l.foldlM (fun z a => update z a <$> each p.N fun j => do
      remake early key.1.2 a j (← truth C' F V a j)) z)).support → ∀ a, a ∈ l ∨ z a = g.honest C' key F V a → m a = g.honest C' key F V a from
    fun a ha => this l 0 h a (.inl ha)
  intro l
  induction l with
  | nil => intro z h a ha; rw [mem_fixed_pure.1 h]; simpa using ha
  | cons b l ih =>
    intro z h a ha
    simp only [List.foldlM_cons, mem_fixed_bind, mem_fixed_map, mem_fixed_each, mem_truth, mem_remake, exists_eq_left, ← funext_iff] at h
    refine ih _ h a ?_
    by_cases e : a = b
    · exact .inr (by rw [e, update_self]; rfl)
    · rw [update_of_ne e]; simpa [e] using ha
end Session
open Session

theorem steady_of (k : Keeps) (k' : KeepsNet) (un : Unlucky) (pr : Prepares) (sv : Serves) : Steady := by
  intro p X C C' Z Q ε g key next n fine r hr no m hm
  obtain ⟨a, u, h1, h2⟩ := path_bind.1 (un p X C C' Z Q ε g key next n fine r hr no)
  rcases start (next := next) k fine (runs_plain.1 h1) with rfl | ⟨rfl, i⟩
  · rw [h2.1]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp [Books.given], Nat.zero_le _⟩
  · have i := i.session k k' pr sv fine h2
    refine ⟨i.blame, ⟨i.failed, fun y hy => (i.attempts y hy).2, fun y hy => (i.others y hy).2⟩, i.joined, fun y hy => (i.lists y hy).2, i.listed,
      fun y hy => ?_, i.events.trans ((card_le_card (i.blame.trans fine.sub)).trans fine.card.le)⟩
    rw [mem_honestly hm _ (List.mem_map_of_mem hy)]
    exact i.clean y hy

end RobustTables.Sound
