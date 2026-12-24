import RobustTables.Proof.Sound.PrepareOpenMoves

/-! # Progress: the pass of the run, with Commit and (A1) -/
noncomputable section
namespace RobustTables.Sound.Batch
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
namespace Open
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {ε : ℝ} {b : Name} {K : Finset Name} {s₀ s t r : X.State}
  {D : Finset p.Party} {P P' : Set (p.Party × Name)} {j : p.Party} {a : Name}

variable (C b K s₀) in
/-- The state in the round: the parties of `D` have passed, and the pairs of `P` have sent Commit. -/
structure Mid (D : Finset p.Party) (P : Set (p.Party × Name)) (s : X.State) : Prop where
  near : Near b s₀ s
  key : s.2.1.desk.book.key ≠ none
  made : ∀ a ∈ X.attempts b, .attempt a ∈ s.2.1.desk.book.made
  vault : s.2.2 = s₀.2.2
  formed : s.1.formed = s₀.1.formed
  names : s.1.names = s₀.1.names
  summed : s.1.summed = s₀.1.summed
  stage : ∀ j ∈ X.crew b \ C, s.1.stage j b = if j ∈ D then .passed else .ready
  chosen : s.1.chosen b = some K ∨ (D = ∅ ∧ s.1.chosen b = none)
  others : Others C b s.2.1
  done : ∀ j a, (j, a) ∈ P → s.2.1.desk.book.mark j (.attempt a) = some .waits ∧ (j, a) ∈ s.2.1.desk.committed ∧ a ∈ s.2.1.desk.book.committed
  todo : ∀ j, ∀ a ∈ X.attempts b, (j, a) ∉ P → s.2.1.desk.book.mark j (.attempt a) = none ∧ (j, a) ∉ s.2.1.desk.committed

theorem Mid.pass (m : Mid C b K s₀ D P s) (hK : K ⊆ (X.attempts b).toFinset) (hj : j ∈ X.crew b \ C) (hD : j ∉ D) :
    Mid C b K s₀ (insert j D) P (s.1.note ∅ (.pass j b K), s.2) := by
  have c : s.1.stage j b = .ready ∧ K ⊆ (X.attempts b).toFinset ∧ ∀ K' ∈ s.1.chosen b, K' = K :=
    ⟨(m.stage j hj).trans (if_neg hD), hK, fun K' h => by rcases m.chosen with e | ⟨-, e⟩ <;> simp_all⟩
  rw [Front.note, if_pos c]
  refine ⟨m.near.trans (.of_eq rfl (fun i b' n => ?_) (fun _ _ => id) (fun b' n => update_of_ne n _ _) fun _ _ _ _ _ => id), m.key, m.made, m.vault,
    m.formed, m.names, m.summed, fun i hi => ?_, .inl (update_self ..), m.others, m.done, m.todo⟩
  · by_cases e : i = j
    · subst e; simp only [Front.move, update_self, update_of_ne n]
    · simp only [Front.move, update_of_ne e]
  · by_cases e : i = j
    · subst e; simp only [Front.move, update_self, mem_insert_self, if_true]
    · simp only [Front.move, update_of_ne e, mem_insert, e, false_or]; exact m.stage i hi

theorem marks (h : Took j a s t) (h' : Commits j a t r) (i y) :
    r.2.1.desk.book.mark i y = if i = j ∧ y = .attempt a then some .waits else s.2.1.desk.book.mark i y := by
  have e : r.2.1.desk.book.mark = t.2.1.desk.book.mark := by rcases h'.book with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  rw [e, h.book, Book.setMarks]
  by_cases c : i = j
  · subst c
    by_cases c' : y = .attempt a
    · subst c'; simp
    · simp [c']
  · simp [c]
theorem near_one (ok : X.Ok ε) (ha : a ∈ X.attempts b) (h : Took j a s t) (h' : Commits j a t r) : Near b s r := by
  have f : r.1 = s.1 := h'.front.trans h.front
  have made : r.2.1.desk.book.made = s.2.1.desk.book.made := by rcases h'.book with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e, h.book] <;> rfl
  have took : r.2.1.desk.book.took = s.2.1.desk.book.took := by rcases h'.book with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e, h.book] <;> rfl
  have hb := (batch_attempt ok).1 ha
  refine ⟨fun b' n u => ⟨f ▸ u.stage, f ▸ u.spoiled, f ▸ u.chosen, made ▸ u.made, f ▸ u.summed, fun x hx i hi => ?_⟩, fun i y n => ?_, fun _ _ _ => by rw [took],
    h'.answered.trans h.answered, fun n i => ?_⟩
  · rw [h'.sent, h.sent] at hi
    rcases hi with e | hi
    · cases e; exact n (((batch_attempt ok).1 hx).symm.trans hb)
    · exact u.committed x hx i hi
  · rw [marks h h', if_neg fun c : i = j ∧ y = .attempt a => n (c.2 ▸ hb)]
  · unfold Budget at *
    rcases h'.book with ⟨-, e⟩ | ⟨m, e⟩
    · rw [e, h.book]; exact i
    · rw [h.book] at m
      have e₁ : r.2.1.desk.book.committed = insert a s.2.1.desk.book.committed := by rw [e, h.book]; rfl
      have e₂ : r.2.1.desk.book.tries = s.2.1.desk.book.tries + 1 := by rw [e, h.book]; rfl
      have c : {x ∈ (X.attempts b).toFinset | x ∉ r.2.1.desk.book.committed} =
          ({x ∈ (X.attempts b).toFinset | x ∉ s.2.1.desk.book.committed} : Finset Name).erase a := by
        ext x; simp only [mem_filter, e₁, Set.mem_insert_iff, mem_erase]; tauto
      have m' : a ∈ ({x ∈ (X.attempts b).toFinset | x ∉ s.2.1.desk.book.committed} : Finset Name) := mem_filter.2 ⟨List.mem_toFinset.2 ha, m⟩
      have := card_erase_add_one m'
      rw [c, e₂]; omega
theorem Mid.one (ok : X.Ok ε) (m : Mid C b K s₀ D P s) (ha : a ∈ X.attempts b) (h : Took j a s t) (h' : Commits j a t r) :
    Mid C b K s₀ D (insert (j, a) P) r := by
  have f : r.1 = s.1 := h'.front.trans h.front
  have made : r.2.1.desk.book.made = s.2.1.desk.book.made := by rcases h'.book with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e, h.book] <;> rfl
  have k : r.2.1.desk.book.key = s.2.1.desk.book.key := by rcases h'.book with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e, h.book] <;> rfl
  have c : insert a s.2.1.desk.book.committed ⊆ r.2.1.desk.book.committed := by
    rcases h'.book with ⟨c, e⟩ | ⟨-, e⟩ <;> rw [e, h.book]
    · rw [h.book] at c; exact Set.insert_subset c subset_rfl
    · exact subset_rfl
  have sent : r.2.1.desk.committed = insert (j, a) s.2.1.desk.committed := by rw [h'.sent, h.sent]
  refine ⟨m.near.trans (near_one ok ha h h'), k ▸ m.key, made ▸ m.made, (h'.vault.trans h.vault).trans m.vault, f ▸ m.formed, f ▸ m.names, f ▸ m.summed,
    f ▸ m.stage, f ▸ m.chosen, fun y hy n i hi => ?_, fun i x hx => ?_, fun i x hx n => ?_⟩
  · rw [marks h h', if_neg fun c => n a c.2]; exact m.others y hy n i hi
  · rw [marks h h', sent]
    rcases hx with e | hx
    · cases e; exact ⟨if_pos ⟨rfl, rfl⟩, Set.mem_insert _ _, c (Set.mem_insert _ _)⟩
    · have := m.done i x hx
      exact ⟨by split; exacts [rfl, this.1], Set.mem_insert_of_mem _ this.2.1, c (Set.mem_insert_of_mem _ this.2.2)⟩
  · rw [Set.mem_insert_iff, not_or] at n
    have := m.todo i x hx n.2
    rw [marks h h', sent, if_neg fun c => n.1 (by rw [c.1, Item.attempt.inj c.2])]
    exact ⟨this.1, fun c => c.elim n.1 this.2⟩
theorem Mid.chosen' (m : Mid C b K s₀ (insert j D) P s) : s.1.chosen b = some K := m.chosen.resolve_right fun c => insert_ne_empty _ _ c.1
theorem Mid.audits (ok : X.Ok ε) (m : Mid C b K s₀ (insert j D) P s) (hj : j ∈ X.crew b \ C) (ha : a ∈ X.attempts b) : s.1.Audits j a ↔ a ∈ K := by
  simp only [Front.Audits, (batch_attempt ok).1 ha, m.stage j hj, mem_insert_self, if_true, true_and, m.chosen', Option.mem_def, Option.some.injEq,
    exists_eq_left']

variable (X b K) in
/-- The pairs that have sent Commit once the parties of `D` have answered. -/
def Pairs (D : Finset p.Party) : Set (p.Party × Name) := {x | x.1 ∈ D ∧ x.2 ∈ X.attempts b ∧ x.2 ∉ K}
/-- The answer of one honest preparer. -/
theorem party (fine : X.Fine C C' ε) (hK : K ⊆ (X.attempts b).toFinset) (cap : Budget b Q s₀) (hj : j ∈ X.crew b \ C) (hD : j ∉ D)
    (m : Mid C b K s₀ D (Pairs X b K D) s) {o} (h : Plays C C' Q key g ((Round.opens b K).honest j) s o t) :
    Mid C b K s₀ (insert j D) (Pairs X b K (insert j D)) t ∧ ∃ y, o = some y ∧ ∀ x ∈ X.leaves b j,
      if x ∈ K then y.2 x = ((s₀.1.formed j x).1, g.truth C' s₀.1 s₀.2.2 x j) else y.1 x = s₀.1.formed j x := by
  have ok := fine.ok
  simp only [Round.honest, path_bind, path_pure] at h
  obtain ⟨_, s₁, h1, c, s₂, h2, w, s₃, h3, rfl, rfl⟩ := h
  obtain rfl := plays_pass h1
  have m₁ := m.pass hK hj hD
  obtain ⟨⟨-, -, m₂⟩, hc⟩ := path_mapM (I := fun l s => l.Nodup ∧ (∀ a ∈ l, a ∈ X.attempts b ∧ a ∉ K) ∧
      Mid C b K s₀ (insert j D) {x | x ∈ Pairs X b K (insert j D) ∧ (x.1 = j → x.2 ∉ l)} s)
    (P := fun a y => y = (a, some (if j ∈ members a then s₀.1.formed j a else 0))) (fun a l s y t ⟨nd, hl, m⟩ h => by
      obtain ⟨_, s', g1, g2⟩ := path_bind.1 h
      obtain ⟨z, g3, rfl⟩ := path_map.1 g2
      obtain ⟨ha, hk⟩ := hl a List.mem_cons_self
      have todo := m.todo j a ha fun c => c.2 rfl List.mem_cons_self
      have may : s.1.MayHold j (.attempt a) := ⟨by rw [(batch_attempt ok).1 ha, m.stage j hj, if_pos (mem_insert_self _ _)], fun c => hk ((m.audits ok hj ha).1 c)⟩
      have k1 := plays_hold may m.key ⟨by rw [ok.holders.2.2]; exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hj).2⟩, m.made a ha, todo.1⟩ g1
      obtain ⟨k2, rfl⟩ := plays_commit fine ⟨k1.front ▸ may, by rw [k1.book]; simp [Book.setMarks], k1.sent ▸ todo.2⟩ (by rw [k1.book]; exact m.key)
        (by rw [k1.book]; exact m.made a ha) (fun n => by
          have := m.near.budget Q cap
          rw [k1.book] at n ⊢
          have pos : 0 < #{x ∈ (X.attempts b).toFinset | x ∉ s.2.1.desk.book.committed} := card_pos.2 ⟨a, mem_filter.2 ⟨List.mem_toFinset.2 ha, n⟩⟩
          unfold Budget at this
          show s.2.1.desk.book.tries < Q
          omega) g3
      refine ⟨⟨(List.nodup_cons.1 nd).2, fun x hx => hl x (List.mem_cons_of_mem _ hx), ?_⟩, ?_⟩
      · convert m.one ok ha k1 k2 using 1
        ext ⟨i, x⟩
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Prod.mk.injEq, List.mem_cons, not_or]
        constructor
        · rintro ⟨q1, q2⟩
          by_cases e : i = j ∧ x = a
          · exact .inl e
          · exact .inr ⟨q1, fun c => ⟨fun d => e ⟨c, d⟩, q2 c⟩⟩
        · rintro (⟨rfl, rfl⟩ | ⟨q1, q2⟩)
          · exact ⟨⟨mem_insert_self _ _, ha, hk⟩, fun _ => (List.nodup_cons.1 nd).1⟩
          · exact ⟨q1, fun c => (q2 c).2⟩
      · rw [k1.front, m.formed]; split <;> rfl) h2
    ⟨(nodup_attempts ok b).filter _, fun a ha => by simpa using ha, by
      convert m₁ using 1
      ext ⟨i, x⟩
      simp only [Pairs, Set.mem_setOf_eq, mem_insert, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨q1 | q1, q2, q3⟩, q4⟩
        exacts [(q4 q1 ⟨q2, q3⟩).elim, ⟨q1, q2, q3⟩]
      · rintro ⟨q1, q2, q3⟩
        exact ⟨⟨.inr q1, q2, q3⟩, fun c => (hD (c ▸ q1)).elim⟩⟩
  have m₃ : Mid C b K s₀ (insert j D) (Pairs X b K (insert j D)) s₂ := by
    convert m₂ using 1; ext x; simp
  obtain ⟨⟨rfl, -⟩, hw⟩ := path_mapM (I := fun l s => s = s₂ ∧ ∀ a ∈ l, a ∈ X.leaves b j ∧ a ∈ K)
    (P := fun a y => y = (a, some ((s₀.1.formed j a).1, g.truth C' s₀.1 s₀.2.2 a j))) (fun a l s y t ⟨e, hl⟩ h => by
      subst e
      obtain ⟨z, h', rfl⟩ := path_map.1 h
      obtain ⟨ha, hk⟩ := hl a List.mem_cons_self
      have ha := List.mem_filter.1 ha
      obtain ⟨rfl, rfl⟩ := plays_audit ⟨(m₃.audits ok hj ha.1).2 hk, by simpa using ha.2⟩ h'
      refine ⟨⟨rfl, fun x hx => hl x (List.mem_cons_of_mem _ hx)⟩, ?_⟩
      simp only [Fixed.truth, Front.at', m₃.formed, m₃.names, m₃.vault]) h3 ⟨rfl, fun a ha => by simpa using ha⟩
  rw [forall₂_eq_map] at hc hw
  subst hc hw
  obtain ⟨G, e, hG⟩ := joined_map (0 : Salt × Sent) (fun a => if j ∈ members a then s₀.1.formed j a else 0) ((X.attempts b).filter (· ∉ K))
  obtain ⟨G', e', hG'⟩ := joined_map ((0, default) : Salt × X.Claimed) (fun a => ((s₀.1.formed j a).1, g.truth C' s₀.1 s₀.2.2 a j)) ((X.leaves b j).filter (· ∈ K))
  refine ⟨m₃, (G, G'), by rw [e, e']; rfl, fun x hx => ?_⟩
  split
  · exact hG' x (by simpa using ⟨hx, ‹_›⟩)
  · have hx := List.mem_filter.1 hx
    exact (hG x (by simpa using ⟨hx.1, ‹_›⟩)).trans (if_pos (by simpa using hx.2))
end Open
open Open

theorem opens : Opens := by
  intro p X C C' Q ε key g Z fine b K u a u' set ready hK cap h
  obtain ⟨c, s, h1, ha, q⟩ := runs_round (fun _ e => by cases e) h
  have start : Mid C b K u.2 ∅ (Pairs X b K ∅) u.2 :=
    ⟨.refl _ _, by rw [set.key]; simp, fun x hx => set.sane.named _ (ready.named _ (mem_attempts.1 hx)), rfl, rfl, rfl, rfl,
      fun j hj => (ready.stage j hj).trans (if_neg (notMem_empty _)).symm, .inr ⟨rfl, ready.chosen⟩, ready.others,
      fun j x hx => (notMem_empty _ hx.1).elim, fun j x hx _ => ⟨ready.marks j x hx, ready.committed x hx j⟩⟩
  obtain ⟨m, hc⟩ := plays_round (I := fun D s => Mid C b K u.2 D (Pairs X b K D) s)
    (fun D j s o t _ hj hD m h => party fine hK cap hj hD m h) h1 start
  have F : u'.2.1 = s.1 := q.front
  have W : u'.2.2.1 = s.2.1 := q.held
  obtain ⟨T, V, -⟩ := q.vault
  have ne : (X.crew b \ C).Nonempty := card_pos.1 (Nat.zero_lt_of_lt (fine.outside (fine.ok.crews b)).2)
  refine ⟨Inside.trans (u' := (u.1, s)) ⟨m.near, fun _ _ => rfl⟩ (quiet_inside q b), ⟨F ▸ m.formed, q.roots⟩,
    ⟨F ▸ m.chosen.resolve_right fun e => ne.ne_empty e.1, fun j hj => F ▸ (m.stage j hj).trans (if_pos hj)⟩, W ▸ m.others,
    fun x hx hk j hj => W ▸ m.done j x ⟨hj, hx, hk⟩, fun x hx j => by rw [F, m.summed]; exact ready.summed x hx j, fun j hj => ?_⟩
  obtain ⟨y, e, hy⟩ := hc j hj
  refine ⟨y, (ha j (mem_sdiff.1 hj).2).trans e, fun x hx => ?_⟩
  have e₁ : g.truth C' u'.2.1 u'.2.2.2 x j = g.truth C' u.2.1 u.2.2.2 x j := by
    simp only [Fixed.truth, Front.at', F, V, m.names, m.vault]
  rw [e₁, F, m.formed]
  exact hy x hx
theorem opens_of (_ : Keeps) (_ : KeepsNet) : Opens := opens

end RobustTables.Sound.Batch
