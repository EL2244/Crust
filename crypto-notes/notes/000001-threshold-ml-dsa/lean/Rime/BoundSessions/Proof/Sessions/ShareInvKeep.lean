import Rime.BoundSessions.Proof.Sessions.ShareMove
open Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {G : Group (Gs ρ W)} {s s' : State ρ W}
theorem Source.mono {K K' : Kept ρ W} {j d p} (h : Source g G K j d p) (o : ∀ e ∈ K.opened, e ∈ K'.opened)
    (l : ∀ e ∈ K.log, e ∈ K'.log) : Source g G K' j d p :=
  h.imp (fun ⟨a, c, m, r⟩ => ⟨a, c, o _ m, r⟩) fun ⟨sd, m, r⟩ => ⟨sd, l _ m, r⟩
theorem commits_append (e l : List (Fin ρ.n × Note (Gs ρ W))) : commits (e ++ l) = commits e + commits l := List.countP_append ..
theorem Under.weaken (h : Under g G s) (hl : ∀ x y, (s'.links x).other = some y → (s.links x).other = some y)
    (hk : Later g s.kept s'.kept) {e} (hn : s'.base.log = e ++ s.base.log) (he : ∀ x ∈ e, x.2 = .offer ∨ x.2 = .commit) :
    Under g G s' := by
  obtain ⟨kc, ko, ks, kl, -⟩ := hk.fields
  have le : commits s.base.log ≤ commits s'.base.log := by rw [hn, commits_append]; omega
  have up : ∀ x ∈ s.base.log, x ∈ s'.base.log := fun x hx => hn ▸ List.mem_append_right _ hx
  have down : ∀ i y, (i, y) ∈ s'.base.log → y ≠ .offer → y ≠ .commit → (i, y) ∈ s.base.log := fun i y hx a b =>
    (List.mem_append.1 (hn ▸ hx)).elim (fun m => ((he _ m).elim a b).elim) id
  refine ⟨fun i l u a c x => ?_, ko ▸ h.openedOnce, fun i a c x => ?_, fun i S ct msg x => ?_, fun p v x => ?_, ks ▸ h.signedOnce,
    fun i a c o x => ?_, fun i ct pts x => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.link i l u a c (hl _ _ x)
    exact ⟨kl _ a1, a2.trans_le le, fun i' l' u' a' c' y => a3 i' l' u' a' c' (hl _ _ y), by rw [ks, ko]; exact a4⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, msg, a7, a8, a9⟩ := h.opened i a c (ko ▸ x)
    exact ⟨kl _ a1, a2.trans_le le, a3, a4, a5, kl _ a6, msg, up _ a7, a8, kl _ a9⟩
  · rw [ko]; exact h.bind i S ct msg (down _ _ x nofun nofun)
  · rw [ko]; exact h.cells p v (kc ▸ x)
  · obtain ⟨a1, a2, a3⟩ := h.signed i a c o (ks ▸ x)
    exact ⟨ko ▸ a1, a2, fun j hj => (a3 j hj).mono (fun _ m => ko ▸ m) kl⟩
  · rw [ks]; exact h.give i ct pts (down _ _ x nofun nofun)
theorem other_update {x₀ : Fin ρ.n × ℕ × ℕ} {l' : Link ρ W} {x y} (h : (update s.links x₀ l' x).other = some y) :
    (x = x₀ ∧ l'.other = some y) ∨ (x ≠ x₀ ∧ (s.links x).other = some y) := by
  by_cases e : x = x₀
  · subst e; rw [update_self] at h; exact .inl ⟨rfl, h⟩
  · rw [update_of_ne e] at h; exact .inr ⟨e, h⟩
theorem Under.fresh (h : Under g G s) {i l u u' a} (hn : a.n + 1 = commits s.base.log) (hl : (Low.tok a.n, a.cm) ∈ s.kept.log)
    (old : ∀ x v b c, (s.links x).other = some ((v, b), c) → b.n < a.n) (old' : ∀ e ∈ s.kept.opened, e.2.1.n < a.n) :
    Under g G { s with links := update s.links (i, l) ⟨u', some ((u, a), none)⟩ } := by
  refine ⟨fun i₁ l₁ u₁ a₁ c₁ x => ?_, h.openedOnce, h.opened, h.bind, h.cells, h.signedOnce, h.signed, h.give⟩
  have no : a.n ∉ s.kept.opened.map (·.2.1.n) := fun m => by
    obtain ⟨e, m, q⟩ := List.mem_map.1 m; exact (old' e m).ne q
  rcases other_update x with ⟨e, y⟩ | ⟨e, y⟩
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (u = u₁ ∧ a = a₁) ∧ none = c₁ := by simpa using y
    refine ⟨hl, by simp only; omega, fun i' l' u'' a' c' z q => ?_, fun m => ?_, fun _ => no, nofun⟩
    · rcases other_update z with ⟨e', -⟩ | ⟨-, z⟩
      · rw [e', e]
      · exact ((old _ _ _ _ z).ne q).elim
    · obtain ⟨⟨j, b, c, o⟩, m, q⟩ := List.mem_map.1 m
      exact (old' _ (h.signed j b c o m).1).ne q
  · obtain ⟨a1, a2, a3, a4⟩ := h.link i₁ l₁ u₁ a₁ c₁ y
    refine ⟨a1, a2, fun i' l' u'' a' c' z q => ?_, a4⟩
    rcases other_update z with ⟨-, z⟩ | ⟨-, z⟩
    · obtain ⟨⟨-, rfl⟩, -⟩ : (u = u'' ∧ a = a') ∧ none = c' := by simpa using z
      exact ((old _ _ _ _ y).ne q.symm).elim
    · exact a3 _ _ _ _ _ z q
theorem Under.reveal (h : Under g G s) {i l u a b msg} {c : Session ρ W} (e : (s.links (i, l)).other = some ((u, a), none))
    (hi : i ∉ W.C) (hS : i ∈ c.S.1) (hc : c.commits i = a.cm) (bn : b.n = a.n) (bc : b.cm = a.cm)
    (lc : (Low.s (.session G.gid c.mu c.S (c.commits ·) c.sum (c.hds ·)), c.ssid) ∈ s.kept.log) (mu : c.mu = take 64 (g.f (muIn g.f G.pk msg)))
    (lm : (Low.f (muIn g.f G.pk msg), head (g.f (muIn g.f G.pk msg))) ∈ s.kept.log) :
    Under g G ⟨{ s.base with log := (i, .bind c.S c.ssid msg) :: s.base.log },
      update s.links (i, l) { s.links (i, l) with other := some ((u, b), some c) }, { s.kept with
        cells := update s.kept.cells ((G.gid, i), b.sd) (some (b.cm, b.sw - highs G.A b.x)), opened := (i, b, c) :: s.kept.opened }⟩ := by
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := h.link i l u a none e
  have cm : commits ((i, Note.bind c.S c.ssid msg) :: s.base.log) = commits s.base.log := by simp [commits]
  refine ⟨fun i₁ l₁ u₁ a₁ c₁ x => ?_, List.nodup_cons.2 ⟨(show b.n ∉ _ from bn ▸ t5 rfl), h.openedOnce⟩, fun i₁ a₁ c₁ x => ?_, fun i₁ S ct m x => ?_,
    fun p v x => ?_, h.signedOnce, fun i₁ a₁ c₁ o x => ?_, fun i₁ ct pts x => h.give i₁ ct pts (by simpa using x)⟩
  · simp only [cm]
    rcases other_update x with ⟨e', y⟩ | ⟨e', y⟩
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (u = u₁ ∧ b = a₁) ∧ some c = c₁ := by simpa using y
      obtain ⟨rfl, rfl⟩ : i₁ = i ∧ l₁ = l := by simpa using e'
      refine ⟨bn ▸ bc ▸ t1, bn ▸ t2, fun i' l' u'' a' c' z q => ?_, bn ▸ t4, nofun, fun c' q => ?_⟩
      · rcases other_update z with ⟨e', -⟩ | ⟨-, z⟩
        exacts [e', t3 _ _ _ _ _ z (q.trans bn)]
      · obtain rfl : c = c' := by simpa using q
        exact List.mem_cons_self ..
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.link i₁ l₁ u₁ a₁ c₁ y
      have ne : a₁.n ≠ b.n := fun q => e' (t3 _ _ _ _ _ y (q.trans bn))
      refine ⟨a1, a2, fun i' l' u'' a' c' z q => ?_, a4, fun q m => ?_, fun c' q => List.mem_cons_of_mem _ (a6 c' q)⟩
      · rcases other_update z with ⟨-, z⟩ | ⟨-, z⟩
        · obtain ⟨⟨-, rfl⟩, -⟩ : (u = u'' ∧ b = a') ∧ some c = c' := by simpa using z
          exact (ne q.symm).elim
        · exact a3 _ _ _ _ _ z q
      · exact (List.mem_cons.1 m).elim ne (a5 q)
  · simp only [cm]
    rcases List.mem_cons.1 x with q | x
    · obtain ⟨rfl, rfl, rfl⟩ : i₁ = i ∧ a₁ = b ∧ c₁ = c := by simpa using q
      exact ⟨bn ▸ bc ▸ t1, bn ▸ t2, hS, hi, hc.trans bc.symm, lc, msg, List.mem_cons_self .., mu, lm⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, m, a7, a8⟩ := h.opened i₁ a₁ c₁ x
      exact ⟨a1, a2, a3, a4, a5, a6, m, List.mem_cons_of_mem _ a7, a8⟩
  · rcases List.mem_cons.1 x with q | x
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : i₁ = i ∧ S = c.S ∧ ct = c.ssid ∧ m = msg := by simpa using q
      exact ⟨b, c, List.mem_cons_self .., rfl, rfl, mu⟩
    · obtain ⟨a₁, c₁, a1, a2⟩ := h.bind i₁ S ct m x
      exact ⟨a₁, c₁, List.mem_cons_of_mem _ a1, a2⟩
  · by_cases q : p = ((G.gid, i), b.sd)
    · subst q; simp only [update_self, Option.some.injEq] at x
      exact ⟨i, b, c, List.mem_cons_self .., rfl, x.symm⟩
    · simp only [update_of_ne q] at x
      obtain ⟨i₁, a₁, c₁, a1, a2⟩ := h.cells p v x
      exact ⟨i₁, a₁, c₁, List.mem_cons_of_mem _ a1, a2⟩
  · obtain ⟨a1, a2, a3⟩ := h.signed i₁ a₁ c₁ o x
    exact ⟨List.mem_cons_of_mem _ a1, a2, fun j hj => (a3 j hj).mono (fun _ => List.mem_cons_of_mem _) fun _ => id⟩
theorem Under.sign (h : Under g G s) {i l u a o notes} {c : Session ρ W} (e : (s.links (i, l)).other = some ((u, a), some c))
    (out : ∀ j ∉ c.S.1, o j = 0) (src : ∀ j ∈ c.S.1, Source g G s.kept j (c.commits j) (o j))
    (hn : notes = [] ∨ ∃ z, notes = [Note.answer c.ssid (given (picksAt g.f G c (∑ j, o j)) z)]) :
    Under g G ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) { s.links (i, l) with other := none },
      { s.kept with signed := (i, a, c, o) :: s.kept.signed }⟩ := by
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := h.link i l u a _ e
  have cm : commits (notes.map (i, ·) ++ s.base.log) = commits s.base.log := by
    rcases hn with rfl | ⟨z, rfl⟩ <;> simp [commits]
  have up : ∀ x ∈ s.base.log, x ∈ notes.map (i, ·) ++ s.base.log := fun x => List.mem_append_right _
  refine ⟨fun i₁ l₁ u₁ a₁ c₁ x => ?_, h.openedOnce, fun i₁ a₁ c₁ x => ?_, fun i₁ S ct m x => h.bind i₁ S ct m ?_, h.cells,
    List.nodup_cons.2 ⟨t4, h.signedOnce⟩, fun i₁ a₁ c₁ o₁ x => ?_, fun i₁ ct pts x => ?_⟩
  · simp only [cm]
    rcases other_update x with ⟨-, y⟩ | ⟨e', y⟩
    · cases y
    · obtain ⟨a1, a2, a3, a4, a5⟩ := h.link i₁ l₁ u₁ a₁ c₁ y
      refine ⟨a1, a2, fun i' l' u'' a' c' z q => ?_, fun m => (List.mem_cons.1 m).elim (fun q => e' (t3 _ _ _ _ _ y q)) a4, a5⟩
      rcases other_update z with ⟨-, z⟩ | ⟨-, z⟩
      exacts [(nomatch z), a3 _ _ _ _ _ z q]
  · simp only [cm]
    obtain ⟨a1, a2, a3, a4, a5, a6, m, a7, a8⟩ := h.opened i₁ a₁ c₁ x
    exact ⟨a1, a2, a3, a4, a5, a6, m, up _ a7, a8⟩
  · rcases hn with rfl | ⟨z, rfl⟩ <;> simpa using x
  · rcases List.mem_cons.1 x with q | x
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : i₁ = i ∧ a₁ = a ∧ c₁ = c ∧ o₁ = o := by simpa using q
      exact ⟨t6 _ rfl, out, src⟩
    · exact h.signed i₁ a₁ c₁ o₁ x
  · rcases List.mem_append.1 x with q | x
    · rcases hn with rfl | ⟨z, rfl⟩
      · cases q
      · obtain ⟨rfl, rfl, rfl⟩ : i₁ = i ∧ ct = c.ssid ∧ pts = given (picksAt g.f G c (∑ j, o j)) z := by simpa using q
        refine ⟨a, c, o, List.mem_cons_self .., rfl, fun y hy => ?_⟩
        obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hy
        obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.1 hk
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hk
        exact ⟨k, p, hp, rfl⟩
    · obtain ⟨a₁, c₁, o₁, a1, a2⟩ := h.give i₁ ct pts x
      exact ⟨a₁, c₁, o₁, List.mem_cons_of_mem _ a1, a2⟩
theorem Under.move (h : Under g G s) {i l room l' notes K'} (hi : i ∉ W.C)
    (m : Move g G i room (commits s.base.log) (s.links (i, l)) s.kept l' notes K') :
    Under g G ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) l', K'⟩ := by
  have same {l' : Link ρ W} (q : ∀ y, l'.other = some y → (s.links (i, l)).other = some y) :
      ∀ x y, (update s.links (i, l) l' x).other = some y → (s.links x).other = some y := fun x y z => by
    rcases other_update z with ⟨e, w⟩ | ⟨-, w⟩
    exacts [e ▸ q y w, w]
  cases m with
  | idle => exact h.weaken (same fun _ => id) (Grown.refl g _).later rfl (by simp)
  | offer u K' gr => exact h.weaken (same fun _ => id) gr.later rfl (by simp)
  | void => exact h.weaken (same fun _ => id) (Grown.refl g _).later rfl (by simp)
  | drop K' gr => exact h.weaken (same nofun) gr.later rfl (by simp)
  | commit u u' a K' _ an ac gr =>
    have gr' : Grown g s.kept K' := (Grown.note s.kept (.tok (commits s.base.log))).trans (by rw [ac] at gr; exact gr)
    have h₁ := h.weaken (s' := ⟨{ s.base with log := [Note.offer, .commit].map (i, ·) ++ s.base.log }, s.links, K'⟩)
      (fun _ _ => id) gr'.later rfl (by simp)
    refine h₁.fresh (by simp [commits, an]) (gr.mem (an ▸ List.mem_cons_self ..)) (fun x v b c y => ?_) fun e he => ?_
    · exact an ▸ (h.link x.1 x.2 v b c y).2.1
    · exact an ▸ (h.opened e.1 e.2.1 e.2.2 (gr'.fields.2.2.1 ▸ he)).2.1
  | reveal u a b c msg K₁ e hS hc bn bc gr lc mu lm =>
    exact (h.weaken (s' := { s with kept := K₁ }) (fun _ _ => id) gr.later (e := []) rfl (by simp)).reveal e hi hS hc bn bc lc mu lm
  | sign u a c sd K₁ K' notes e gr pass lg la hn =>
    have h₁ := h.weaken (s' := { s with kept := K₁ }) (fun _ _ => id) gr.later (e := []) rfl (by simp)
    refine (h₁.sign e (fun j hj => by simp [padsAt, hj]) (fun j hj => ?_) hn).weaken (fun _ _ => id) la (e := []) rfl (by simp)
    have p := pass j
    simp only [padsAt, hj, if_true, readAt] at p ⊢
    cases q : s.kept.cells ((G.gid, j), sd j) with
    | some v =>
      obtain ⟨i₁, a₁, c₁, a1, a2, rfl⟩ := h.cells _ v q
      obtain rfl : j = i₁ := by simpa using congrArg (·.1.2) a2
      rw [q] at p
      exact .inl ⟨a₁, c₁, gr.fields.2.2.1 ▸ a1, p, rfl⟩
    | none =>
      rw [q] at p
      exact .inr ⟨sd j, p ▸ lg j hj q, p ▸ rfl⟩
end Rime.BoundSessions.Share
