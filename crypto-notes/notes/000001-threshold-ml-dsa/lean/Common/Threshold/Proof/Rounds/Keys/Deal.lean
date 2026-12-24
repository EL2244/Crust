import Common.Threshold.Proof.Rounds.Keys.Close
/-! # The toy of keys: the sessions that make, move and adopt a key, and that sign -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash G → F}
variable {s : ℕ} {l : List (Rec Φ)} {k : Book F G N} {u : Post Φ} {c : State Φ} {mobile : Prop}
  {rule : Log (scheme Φ .none) → Fin N → ℕ → Command (types F G N) ⊕ In G N → Prop}

theorem update_listed {e : Entries F G N} {L : Holding (types F G N) → Option (ℕ × Finset (Fin N))}
    (h : ∀ a, (e a).map (fun e => (e.1, e.2.2)) = L a) (a x) (b) :
    (update e a x b).map (fun e => (e.1, e.2.2)) = if b = a then x.map (fun e => (e.1, e.2.2)) else L b := by
  by_cases q : b = a <;> simp [q, h]
theorem entry_update {e : Entries F G N} (h : ∀ a x C D, e a = some (x, C, D) → C 0 = a.key ∧ D ⊆ a.com.parties) {a y}
    (n : ∀ x C D, y = some (x, C, D) → C 0 = a.key ∧ D ⊆ a.com.parties) :
    ∀ b x C D, update e a y b = some (x, C, D) → C 0 = b.key ∧ D ⊆ b.com.parties := fun b x C D q => by
  by_cases p : b = a
  · subst p; exact n _ _ _ (by rwa [update_self] at q)
  · exact h _ _ _ _ (by rwa [update_of_ne p] at q)
/-- A task that asks for a part of the new committee, or for one that cannot reach its threshold, is not due. -/
theorem whole {a : Committee (types F G N)} {Q : Finset (Fin N)} (sub : Q ⊆ a.parties) (big : a.T ≤ #a.parties) (all : #a.parties ≤ #Q) :
    ¬ (Q ≠ a.parties ∨ #Q < a.T) := fun h => h.elim (fun h => h (eq_of_subset_of_card_le sub all)) (by omega)
theorem took_new {t : Task (types F G N)} {z : Spot Φ} {v j y D} {h : Holding (types F G N)} {X} (na : ∀ h P x, t ≠ .adopt h P x)
    (n : Net z.2.2) (cj : ¬ z.2.2.log.Corrupt j) (cov : t.Covers y) (job : (z.2.2.state j).job (here s l) = some y)
    (p : plan y = some (D, h.com, X)) (q : ∀ Y ∈ X, h.key = Y) (nt : z.2.2.log.Noted j (here s l) (.key h.key))
    (fr : ∃ f ∈ z.2.1.flatten, f.card = j ∧ f.input.1 = here s l ∧ ∃ x ∈ f.step.join, .key h.key ∈ x.2) :
    Record.Took z.2.2.log ⟨t, z.2.1, v⟩ h j := by
  unfold Record.Took
  split
  · exact absurd ‹_› (na _ _ _)
  · exact ⟨j, rfl, _, y, plan_shape p q, (n.sound j cj).job _ _ job, nt, cov, fr.imp fun _ a => ⟨a.1, a.2.1, a.2.2.1⟩⟩

variable (free : ∀ w i run x, run.unpair.1 = s → rule w i run x) (i : Inv s k u l c)
include free i
theorem ends_keygen (a Q) : Leads g (Lead Φ) s (model Φ .none mobile rule) (.keygen a Q) l
    (session true (here s l) { k with count := k.count + 1 } (.keygen a Q)) (u, [], c) (Ends g s l (.keygen a Q) mobile rule) := by
  unfold session
  dsimp only
  split_ifs with q
  · exact ⟨i.same i.within .refl rfl, fun _ _ => ⟨nofun, fun d h _ =>
      absurd q (whole (d.2.1 _ rfl) d.2.2.2 (by simpa using h.2 _ rfl))⟩⟩
  obtain ⟨rfl, big⟩ : Q = a.parties ∧ a.T ≤ #Q := by simpa using q
  have sub : a.parties ∪ a.parties ⊆ (Task.keygen a a.parties).parties := by intro x; simp [Task.parties, Task.old, Task.new]
  rw [leads_bind]
  refine (leads_move (t := .keygen a a.parties) (y := .keygen a (0, ∅)) (k := none) (safe := True) (Ex := fun _ _ => False) free i.within rfl i.runs rfl rfl sub (fun _ _ _ _ => id)
    (fun _ _ _ _ x _ _ _ _ _ => .inl ⟨x, rfl, trivial, rfl⟩) (fun _ a b => absurd a b) nofun).mono fun ⟨f, C⟩ z ⟨w, lt, bl, dl⟩ => ?_
  dsimp only
  split_ifs with hf
  · exact ⟨i.same w lt.grow rfl, fun _ af => ⟨fun x hx => ⟨(bl trivial af x hx).stands sub nofun, nofun⟩, fun _ _ e => absurd e hf⟩⟩
  have dl := dl (not_not.1 hf)
  have fine : Fine ⟨.keygen a a.parties, z.2.1, { key := some (C 0, a.parties) }⟩ z.2.2.log (Auth (seen l z)) := fun X D e => by
    cases e
    exact ⟨⟨C 0, a⟩, rfl, .inl rfl, nofun, big, Subset.rfl, fun j hj au cj => took_new (y := .keygen a (0, ∅)) (h := ⟨C 0, a⟩) (X := none) nofun w.net cj rfl
      (dl.job j (mem_union_left _ hj) ⟨cj, au⟩) rfl nofun (dl.took j hj ⟨cj, au⟩).2.1 (dl.took j hj ⟨cj, au⟩).2.2.1⟩
  refine ⟨i.close (w.put fun j hj fa => ⟨(dl.took j hj fa).1, dl.closed j (mem_union_left _ hj) fa.1⟩) lt.grow rfl
    (fun _ => moved_cons _) (entry_update i.entry fun _ _ _ e => by cases e; exact ⟨rfl, Subset.rfl⟩) (fun h => ?_) fine,
    fun _ af => ⟨nofun, fun _ _ _ => ?_⟩⟩
  · rw [update_listed i.listed]; simp [listed, Task.new, Task.old]
  · obtain ⟨h, -, m, kind, -, -, all⟩ := fine.made (fun j n => (af j n).2) rfl
    exact sure_pure ⟨h, _, whole_of m kind all, nofun⟩

theorem ends_reshare (h P a Q) : Leads g (Lead Φ) s (model Φ .none mobile rule) (.reshare h P a Q) l
    (session true (here s l) { k with count := k.count + 1 } (.reshare h P a Q)) (u, [], c)
    (Ends g s l (.reshare h P a Q) mobile rule) := by
  unfold session
  dsimp only
  refine leads_using (t := .reshare h P a Q) i rfl nofun fun old C₀ many ent => ?_
  split_ifs with q
  · exact ⟨i.same i.within .refl rfl, fun _ _ => ⟨nofun, fun d h _ =>
      absurd q (whole (d.2.1 _ rfl) d.2.2.2 (by simpa using h.2 _ rfl))⟩⟩
  obtain ⟨rfl, big⟩ : Q = a.parties ∧ a.T ≤ #Q := by simpa using q
  have sub : P ∪ a.parties ⊆ (Task.reshare h P a a.parties).parties := by intro x; simp [Task.parties, Task.old, Task.new]
  have hold : ∀ z, Within s l k.entry (Moved l) z → ∀ j ∈ P, Fair l z j → Holder s z.2.2 j h old C₀ := fun z w j hj fa =>
    let ⟨D, e, m⟩ := ent j hj; w.core.holder _ _ _ D j e m fa.2 fa.1
  have key : 0 < h.com.T → ∀ C : Fin N → ℕ → G, (∀ d ∈ P, C d 0 = Φ.weight P d • valueAt h.com.T C₀ (Φ.point d)) →
      (∑ d ∈ P, C d) 0 = h.key := fun pos C e => by
    obtain ⟨j, hj⟩ := card_pos.1 (pos.trans_le many)
    obtain ⟨D, q, -⟩ := ent j hj
    rw [Finset.sum_apply, sum_congr rfl e, interpolates pos many, (i.entry _ _ _ _ q).1]
  rw [leads_bind]
  refine (leads_move (t := .reshare h P a a.parties) (y := .reshare h a (old, P)) (safe := 0 < h.com.T) (Ex := fun c j => j ∈ P ∧ Gone s c j h) free i.within rfl i.runs rfl
    ⟨rfl, rfl⟩ sub (fun _ _ _ e q => ⟨q.1, q.2.suffix e fun _ => id⟩) (fun d hd fa b x e n gr dr cd => ?_) (fun _ _ m _ _ _ => react_taker m)
    (fun p C e X hX => by cases hX; exact key p C e)).mono fun ⟨f, C⟩ z ⟨w, lt, bl, dl⟩ => ?_
  · obtain ⟨p₁, p₂⟩ := hold _ i.within d hd fa
    refine (react_dealer (v := (old, P)) hd).imp (fun ⟨v, q₁, q₂, q₃, q₄⟩ => ⟨_, q₃, ?_, q₄⟩) fun ⟨q₁, q₂⟩ =>
      ⟨q₁, hd, (dr.holds p₂).resolve_left fun p => ?_⟩
    · obtain ⟨_, _, _, _, _, r₁, r₂, -⟩ := (n.sound d cd).held _ _ q₂
      obtain ⟨_, _, _, _, t₁, t₂, -, -, t₅⟩ := (n.sound d cd).view _ _ (gr.view _ _ _ p₁)
      obtain rfl := Option.some.inj (r₁.symm.trans t₁)
      obtain ⟨-, rfl, -⟩ : _ ∧ _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using r₂.symm.trans t₂
      rw [update_self, mul_smul, t₅ v q₁]
    · obtain ⟨_, _, _, _, _, -, -, -, -, r, -⟩ := (n.sound d cd).held _ _ p
      exact absurd (r.symm.trans (q₂ p)) nofun
  dsimp only
  split_ifs with hf
  · refine ⟨i.same w lt.grow rfl, fun sf af => ⟨fun x hx => ⟨(bl (safe_pos sf rfl) af x hx).stands sub fun j _ q =>
      gone_unable (x := (h, P)) rfl q.1 q.2, nofun⟩, fun _ _ e => ?_⟩⟩
    obtain ⟨Cs, rfl, chk⟩ := (dl e).sum
    exact (hf.elim (· e) (· (key (safe_pos sf rfl) Cs chk))).elim
  push Not at hf
  have dl := dl hf.1
  have same : (⟨C 0, a⟩ : Holding (types F G N)) = ⟨h.key, a⟩ := by rw [hf.2]
  rw [leads_bind]
  refine leads_flush ((w.drop h).put (h := ⟨h.key, a⟩) (x := here s l) (C := C) (D := a.parties) fun j hj fa =>
    ⟨same ▸ (dl.took j hj fa).1, dl.closed j (mem_union_right _ hj) fa.1⟩) fun z₁ w₁ l₁ m₁ _ s₁ g₁ fl₁ => ?_
  rw [leads_bind]
  have job : ∀ j ∈ P, Fair l z₁ j → (z₁.2.2.state j).job (here s l) = some (.reshare h a (old, P)) := fun j hj fa =>
    l₁.grow.job _ _ _ (dl.job j (mem_union_left _ hj) (l₁.fair fa))
  refine leads_ask (x := .inr .erase) free w₁ (subset_union_left.trans sub) nofun (fun _ j hj h' a' v fa o => ?_) fun o z₂ w₂ a₂ => ?_
  · cases (job j hj fa).symm.trans o
    refine ⟨.inr rfl, fun C' D' e _ => ?_⟩
    by_cases hh : h = ⟨h.key, a⟩
    · rw [← hh, update_self] at e
      obtain rfl : here s l = old := congrArg (·.1) (Option.some.inj e)
      have fa := (lt.trans l₁).fair fa
      exact absurd ((i.blank fa.1).symm.trans (hold _ i.within j hj fa).1) nofun
    · rw [update_of_ne hh, update_self] at e; cases e
  have l₂ := l₁.trans a₂.later
  have er : 0 < a.T → ∀ j ∈ P, Fair l z₂ j → ∀ r, Did g s j (here s l, .inr .erase) z₁.2.2 z₂.2.2 r →
      r.1.1 = .ok ∧ (∃ run, z₂.2.2.log.Noted j run (.erased h)) ∨ ∃ d ∈ a.parties, r.1.1 = .complain d ∧ ¬ Fair l z₂ d := by
    rintro pos j hj fa r ⟨b, x, n, g₂, d₂, cj, -, rfl, g₃, -⟩
    refine (react_erase (s := reading b j) (g₂.job _ _ _ (job j hj (a₂.later.fair fa))) pos big).imp (fun ⟨q₁, q₂⟩ => ⟨q₁, ?_⟩) fun ⟨d, hd, q₁, q₂⟩ =>
      ⟨d, hd, q₁, fun fd => q₂ (mem_reading.2 (g₂.arrived _ _ _ cj (fl₁ _ _ _
        ((dl.took d hd (l₂.fair fd)).2.2.2 j hj (l₂.fair fa).1))))⟩
    obtain ⟨-, p⟩ := hold z w j hj (l₂.fair fa)
    rcases d₂.holds (r := old) (h := h) (p.imp (fun p => by rwa [s₁]) fun p => p.suffix l₁.grow.log fun _ => id) with
      p | ⟨run, _, _, -, -, p, -⟩
    · exact ⟨_, noted_suffix g₃.log (stepped_noted.2 (.inl ⟨rfl, rfl, q₂ p⟩))⟩
    · exact ⟨run, noted_suffix (stepped_suffix.trans g₃.log) p⟩
  have fine : Fine ⟨.reshare h P a a.parties, z₂.2.1, { key := some (h.key, a.parties), found := faults P a.parties o }⟩ z₂.2.2.log
      (Auth (seen l z₂)) := fun X D e => by
    cases e
    refine ⟨⟨h.key, a⟩, rfl, .inl rfl, by rintro _ ⟨⟩; rfl, big, Subset.rfl, fun j hj au cj => ?_⟩
    have fa := l₂.fair (⟨cj, au⟩ : Fair l z₂ j)
    obtain ⟨-, p₁, ⟨f, p₂, p₃⟩, -⟩ := dl.took j hj fa
    exact took_new (y := .reshare h a (old, P)) (h := ⟨h.key, a⟩) nofun w₂.net cj ⟨rfl, rfl⟩ (l₂.grow.job _ _ _ (dl.job j (mem_union_right _ hj) fa)) rfl (by rintro _ ⟨⟩; rfl)
      (noted_suffix l₂.grow.log (hf.2 ▸ p₁)) ⟨f, l₂.frames f p₂, hf.2 ▸ p₃⟩
  refine ⟨i.close w₂ (lt.trans l₂).grow rfl (fun x => Or.rec (moved_cons _) fun e => ⟨_, List.mem_cons_self, ⟨P, a, _, by rw [e]⟩, rfl⟩)
    (entry_update (entry_update (y := none) i.entry nofun) fun _ _ _ e => by cases e; exact ⟨hf.2, Subset.rfl⟩) (fun x => ?_) fine,
    fun sf af => have er := er ((Nat.zero_le _).trans_lt (sf.2.1 _ rfl).1)
      ⟨fun x hx => ⟨(blamed_faults (Ex := fun _ => False) subset_union_left subset_union_right (fun j hj cj mj => ?_)
      (fun j hj d hd cj cd q => ?_) x hx).stands sub nofun, nofun⟩, fun _ _ nil => ?_⟩⟩
  · rw [update_listed (update_listed i.listed h none)]; simp [listed, Task.new, Task.old, eq_comm]
  · obtain ⟨r, o₁, di⟩ := a₂.timely hj cj mj
    rcases er j hj (af j cj) r di with ⟨q, -⟩ | ⟨d, hd, q, -⟩
    exacts [.inl (q ▸ o₁), .inr ⟨d, hd, q ▸ o₁⟩]
  · obtain ⟨r, o₁, di, -⟩ := a₂.heard hj (af j cj) (by rw [q]; nofun)
    have := Option.some.inj (q.symm.trans o₁)
    rcases er j hj (af j cj) r di with ⟨p, -⟩ | ⟨d', -, p, p'⟩ <;> rw [p] at this <;> cases this
    exact p' (af _ cd)
  · obtain ⟨h', -, m, kind, -, -, all⟩ := fine.made (fun j n => (af j n).2) rfl
    refine sure_pure ⟨h', _, whole_of m kind all, ?_⟩
    rintro - _ ⟨⟩ - j hj rd
    have cj := (clean_iff _ _).1 rd.1.1
    obtain ⟨r, o₁, di⟩ := a₂.timely hj cj fun q => rd.2 (.inl q)
    rcases er j hj (af j cj) r di with ⟨-, q⟩ | ⟨d, -, q, -⟩
    · exact ⟨j, rfl, q⟩
    · have := (faults_nil nil j hj).symm.trans o₁
      rw [q] at this; cases this
end Common.Threshold.Rounds.Keys
