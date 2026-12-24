import Rime.Mldsa87.Proof.Stamped.InvMove
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {G : Group (Gs ρ W)} {s s' : State ρ W}

theorem fold_some {X Y : Type} {l : List (X × Y)} {T : X → Option Y} {x : X} {y : Y}
    (h : l.foldl (fun (t : X → Option Y) p => update t p.1 (some p.2)) T x = some y) : (x, y) ∈ l ∨ T x = some y := by
  induction l generalizing T with
  | nil => exact .inr h
  | cons p l ih =>
    rcases ih h with m | e
    · exact .inl (List.mem_cons_of_mem _ m)
    · by_cases c : x = p.1
      · subst c; simp only [update_self] at e; exact .inl (Option.some.inj e ▸ List.mem_cons_self ..)
      · exact .inr (by simpa only [update_of_ne c] using e)
theorem fold_isSome {X Y : Type} {l : List (X × Y)} {T : X → Option Y} {x : X} (h : (∃ y, (x, y) ∈ l) ∨ (T x).isSome) :
    (l.foldl (fun (t : X → Option Y) p => update t p.1 (some p.2)) T x).isSome := by
  induction l generalizing T with
  | nil => simpa using h
  | cons p l ih =>
    refine ih ?_
    by_cases c : x = p.1
    · exact .inr (by simp [c])
    · exact h.imp (fun ⟨y, m⟩ => ⟨y, (List.mem_cons.1 m).resolve_left fun e => c (congrArg Prod.fst e)⟩) fun e => by
        simpa only [update_of_ne c] using e
theorem point_congr {P : Plan ρ W} {gid} {p p' : Fin W.qC → Option Dig} (h : ∀ j ∈ P.S.1, ∀ n, P.slot j = .inl n → p n = p' n) :
    P.point gid p = P.point gid p' := by
  have e : ∀ j ∈ P.S.1, (P.slot j).elim p some = (P.slot j).elim p' some := fun j hj => by
    cases q : P.slot j with
    | inl n => exact h j hj n q
    | inr d => rfl
  simp only [Plan.point]
  refine if_congr (forall₂_congr fun j hj => by rw [e j hj]) ?_ rfl
  congr 2; funext j; rw [e j j.2]
theorem point_known {P : Plan ρ W} {gid} {p : Fin W.qC → Option Dig} {x} (h : P.point gid p = some x) :
    (∀ j ∈ P.S.1, ((P.slot j).elim p some).isSome) ∧
    x = .stamp gid P.S (P.batch.cms ·) P.batch.total fun j => ((P.slot j).elim p some).getD 0 := by
  simp only [Plan.point, Option.ite_none_right_eq_some, Option.some.injEq] at h
  exact ⟨h.1, h.2.symm⟩
theorem point_update {P : Plan ρ W} {gid} {p : Fin W.qC → Option Dig} {x n d} (h : P.point gid p = some x) (hn : p n = none) :
    P.point gid (update p n d) = some x := by
  refine (point_congr fun j hj n' q => ?_).trans h
  have := (point_known h).1 j hj
  exact update_of_ne (fun e : n' = n => by simp [q, e, hn] at this) ..
theorem mem_due {b : Book ρ W} {gid i n x D} : (x, D) ∈ b.due gid i n ↔
    ∃ P ∈ b.plans, i ∈ P.S.1 ∧ P.slot i = .inl n ∧ P.point gid b.pads = some x ∧ P.D = D := by
  simp [Book.due, and_assoc]
theorem find_some {b : Book ρ W} {j d n} (h : b.find j d = some n) : (n, j, d) ∈ b.made := by
  obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some e
  exact (of_decide_eq_true this) ▸ List.mem_of_find?_eq_some e
theorem find_none {b : Book ρ W} {j d} (h : b.find j d = none) (n) : (n, j, d) ∉ b.made := fun m => by
  simpa using List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) _ m
theorem Under.seat (h : Under G s) {n i d i' d'} (m : (n, i, d) ∈ s.kept.book.made) (m' : (n, i', d') ∈ s.kept.book.made) :
    i = i' ∧ d = d' := by simpa using List.inj_on_of_nodup_map h.madeOnce m m' rfl

theorem commits_append (e l : List (Fin ρ.n × Note (Gs ρ W))) : commits (e ++ l) = commits e + commits l := List.countP_append ..
theorem Under.weaken (h : Under G s) (hl : ∀ x y, (s'.links x).other = some y → (s.links x).other = some y)
    (hk : Lasts s.kept s'.kept) {e} (hn : s'.base.log = e ++ s.base.log) (he : ∀ x ∈ e, ∀ S ct msg, x.2 ≠ .bind S ct msg) :
    Under G s' := by
  obtain ⟨kb, kn, km, ko, ks⟩ := hk.fields
  have le : commits s.base.log ≤ commits s'.base.log := by rw [hn, commits_append]; omega
  refine ⟨fun i l a c x => ?_, kb ▸ h.madeOnce, fun n i d x => ?_, ko ▸ h.openedOnce, kb ▸ ko ▸ h.opened, kb ▸ ko ▸ h.pads,
    kb ▸ ko ▸ h.cells, kb ▸ h.plansOnce, fun P x => ?_, kb ▸ h.stamps, kb ▸ h.due, ks ▸ h.signedOnce, fun i a c o x => ?_,
    fun i S ct msg x => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.link i l a c (hl _ _ x)
    exact ⟨kb ▸ a1, a2, fun i' l' a' c' y => a3 i' l' a' c' (hl _ _ y), by rw [ks, ko]; exact a4⟩
  · obtain ⟨a1, a2, a3⟩ := h.made n i d (kb ▸ x)
    exact ⟨a1.trans_le le, a2, hk.mem a3⟩
  · obtain ⟨a1, a2, a3⟩ := h.plans P (kb ▸ x)
    exact ⟨hk.mem a1, hk.mem a2, by rw [kb, kn, km, ko]; exact a3⟩
  · obtain ⟨a1, a2, a3⟩ := h.signed i a c o (ks ▸ x)
    exact ⟨ko ▸ a1, hk.mem a2, a3⟩
  · rw [ks]; exact h.bind i S ct msg ((List.mem_append.1 (hn ▸ x)).resolve_left fun m => he _ m S ct msg rfl)
theorem other_update {L : Fin ρ.n × ℕ × ℕ → Link ρ W} {x₀ l' x y} (h : (update L x₀ l' x).other = some y) :
    (x = x₀ ∧ l'.other = some y) ∨ (x ≠ x₀ ∧ (L x).other = some y) := by
  by_cases e : x = x₀
  · subst e; rw [update_self] at h; exact .inl ⟨rfl, h⟩
  · rw [update_of_ne e] at h; exact .inr ⟨e, h⟩
theorem Under.commit (h : Under G s) {i l u'} {a : Tok ρ W} (hi : i ∉ W.C) (hn : a.n.val = commits s.base.log) (hS : i ∈ a.S.1) :
    Under G ⟨{ s.base with log := [Note.offer, .commit].map (i, ·) ++ s.base.log }, update s.links (i, l) ⟨u', some (a, none)⟩,
      s.kept.made i a.n a.cm⟩ := by
  have old : ∀ n j d, (n, j, d) ∈ s.kept.book.made → n ≠ a.n := fun n j d m e => by have := (h.made n j d m).1; rw [e] at this; omega
  have no : a.n ∉ s.kept.opened.map (·.2.1.n) := fun m => by
    obtain ⟨⟨j, b, c⟩, m, q⟩ := List.mem_map.1 m; exact old _ _ _ (h.opened j b c m).1 q
  have cm : commits ([Note.offer, .commit].map (i, ·) ++ s.base.log) = commits s.base.log + 1 := by simp [commits]
  refine ⟨fun i₁ l₁ a₁ c₁ x => ?_, List.nodup_cons.2 ⟨fun m => ?_, h.madeOnce⟩, fun n j d x => ?_, h.openedOnce,
    fun j b c x => ?_, h.pads, h.cells, h.plansOnce, fun P x => ?_, h.stamps, h.due, h.signedOnce, fun j b c e x => ?_,
    fun j S ct msg x => h.bind j S ct msg (by simpa using x)⟩
  · rcases other_update x with ⟨e, y⟩ | ⟨e, y⟩
    · obtain ⟨rfl, rfl⟩ : a = a₁ ∧ none = c₁ := by simpa using y
      obtain ⟨rfl, rfl⟩ : i₁ = i ∧ l₁ = l := by simpa using e
      refine ⟨List.mem_cons_self .., hS, fun i' l' a' c' z q => ?_, fun m => ?_, fun _ => no, nofun⟩
      · rcases other_update z with ⟨e', -⟩ | ⟨-, z⟩
        exacts [e', (old _ _ _ (h.link _ _ _ _ z).1 q).elim]
      · obtain ⟨⟨j, b, c, o⟩, m, q⟩ := List.mem_map.1 m
        exact old _ _ _ (h.opened _ _ _ (h.signed j b c o m).1).1 q
    · obtain ⟨a1, a2, a3, a4⟩ := h.link i₁ l₁ a₁ c₁ y
      refine ⟨List.mem_cons_of_mem _ a1, a2, fun i' l' a' c' z q => ?_, a4⟩
      rcases other_update z with ⟨-, z⟩ | ⟨-, z⟩
      · obtain ⟨rfl, -⟩ : a = a' ∧ none = c' := by simpa using z
        exact (old _ _ _ a1 q.symm).elim
      · exact a3 _ _ _ _ z q
  · obtain ⟨⟨n, j, d⟩, m, q⟩ := List.mem_map.1 m; exact old n j d m q
  · rw [cm]
    rcases List.mem_cons.1 x with q | x
    · obtain ⟨rfl, rfl, rfl⟩ : n = a.n ∧ j = i ∧ d = a.cm := by simpa using q
      exact ⟨by omega, hi, List.mem_cons_self ..⟩
    · obtain ⟨a1, a2, a3⟩ := h.made n j d x
      exact ⟨by omega, a2, List.mem_cons_of_mem _ a3⟩
  · obtain ⟨a1, a2⟩ := h.opened j b c x
    exact ⟨List.mem_cons_of_mem _ a1, a2⟩
  · obtain ⟨a1, a2, j, b, a3, a4, a5, a6, a7, a8⟩ := h.plans P x
    refine ⟨List.mem_cons_of_mem _ a1, List.mem_cons_of_mem _ a2, j, b, a3, a4, a5, a6, a7, fun j' hj => ?_⟩
    obtain ⟨b1, b2⟩ := a8 j' hj
    refine ⟨fun n q => List.mem_cons_of_mem _ (b1 n q), fun r => ⟨(b2 r).1, fun mt n m => ?_⟩⟩
    obtain ⟨m1, m2⟩ : s.kept.met = false ∧ a.cm ∉ s.kept.seen := by simpa [Kept.made] using mt
    rcases List.mem_cons.1 m with q | m
    · exact m2 ((show P.batch.cms j' = a.cm from congrArg (·.2.2) q) ▸ (b2 r).1)
    · exact (b2 r).2 m1 n m
  · obtain ⟨a1, a2, a3⟩ := h.signed j b c e x
    exact ⟨a1, List.mem_cons_of_mem _ a2, a3⟩
theorem Under.sign (h : Under G s) {i l a c notes} {e : Content ρ} (x : (s.links (i, l)).other = some (a, some c))
    (lc : (Low.s (.session e.D e.mu), e.ct) ∈ s.kept.log) (st : Stamped e)
    (hn : notes = [] ∨ ∃ pts, notes = [Note.bind a.S e.ct e.msg, .answer e.ct pts]) :
    Under G ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) { s.links (i, l) with other := none },
      { s.kept with signed := (i, a, c, e) :: s.kept.signed }⟩ := by
  obtain ⟨-, -, t3, t4, -, t6⟩ := h.link i l a _ x
  have cm : commits (notes.map (i, ·) ++ s.base.log) = commits s.base.log := by
    rcases hn with rfl | ⟨z, rfl⟩ <;> simp [commits]
  refine ⟨fun i₁ l₁ a₁ c₁ y => ?_, h.madeOnce, fun n j d y => cm ▸ h.made n j d y, h.openedOnce, h.opened, h.pads, h.cells,
    h.plansOnce, h.plans, h.stamps, h.due, List.nodup_cons.2 ⟨t4, h.signedOnce⟩, fun i₁ a₁ c₁ e₁ y => ?_, fun i₁ S ct m y => ?_⟩
  · rcases other_update y with ⟨-, y⟩ | ⟨e', y⟩
    · cases y
    · obtain ⟨a1, a2, a3, a4, a5⟩ := h.link i₁ l₁ a₁ c₁ y
      refine ⟨a1, a2, fun i' l' a' c' z q => ?_, fun m => (List.mem_cons.1 m).elim (fun q => e' (t3 _ _ _ _ y q)) a4, a5⟩
      rcases other_update z with ⟨-, z⟩ | ⟨-, z⟩
      exacts [(nomatch z), a3 _ _ _ _ z q]
  · rcases List.mem_cons.1 y with q | y
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : i₁ = i ∧ a₁ = a ∧ c₁ = c ∧ e₁ = e := by simpa using q
      exact ⟨t6 _ rfl, lc, st⟩
    · exact h.signed i₁ a₁ c₁ e₁ y
  · rcases List.mem_append.1 y with q | y
    · rcases hn with rfl | ⟨z, rfl⟩
      · cases q
      · obtain ⟨rfl, rfl, rfl, rfl⟩ : i₁ = i ∧ S = a.S ∧ ct = e.ct ∧ m = e.msg := by simpa using q
        exact ⟨a, c, e, List.mem_cons_self .., rfl, rfl, rfl⟩
    · obtain ⟨a₁, c₁, e₁, a1, a2⟩ := h.bind i₁ S ct m y
      exact ⟨a₁, c₁, e₁, List.mem_cons_of_mem _ a1, a2⟩
end Rime.Mldsa87.Share
