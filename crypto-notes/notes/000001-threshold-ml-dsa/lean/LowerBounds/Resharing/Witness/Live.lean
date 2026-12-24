import LowerBounds.Resharing.Witness.Toy
import LowerBounds.Resharing.Proof.Bound
/-! # The small resharing signs on every schedule

One invariant holds along any schedule that delivers no approval: every share in a state, on a link or on the board
is true. A party *has* its share if the share is in its state, waits on its link or stands on the board, and it never
loses it. Two parties that have their shares then put out the key. -/
noncomputable section
namespace LowerBounds.Resharing.Toy
open Classical
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Fintype K]

/-- An entry that the run can hold before any approval: a hello, or a true share from the old party. -/
def Good (x : K × K) (e : (T K).P × (T K).Data) : Prop :=
  (∃ j, e = (.new j, none)) ∨ ∃ j, e = (.old (), some (j, share x j))

structure Inv (x : K × K) (c : Cfg (T K)) : Prop where
  poly : (c.host (.old ())).poly = x
  mine : ∀ i v, (c.host (.new i)).mine = some v → v = share x i
  queue : ∀ i, ∀ m ∈ c.queue (.new i), m.src = .old () ∧ m.data = some (i, share x i)
  board : ∀ e ∈ c.board, Good x e

/-- Party `i` has its share, or will read it at its next step. -/
def Has (x : K × K) (c : Cfg (T K)) (i : Fin 3) : Prop :=
  (c.host (.new i)).mine = some (share x i) ∨ c.queue (.new i) ≠ [] ∨ (Party.old (), some (i, share x i)) ∈ c.board

theorem fromOld_true {x : K × K} {i : Fin 3} {l : List ((T K).P × (T K).Data)}
    (h : ∀ e ∈ l, (∃ j d, e = (.new j, d)) ∨ ∃ j, e = (.old (), some (j, share x j))) :
    (∀ v, fromOld i l = some v → v = share x i) ∧
    ((Party.old (), some (i, share x i)) ∈ l → fromOld i l = some (share x i)) := by
  induction l with
  | nil => simp [fromOld]
  | cons e l ih =>
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    unfold fromOld at ih ⊢
    rcases h e List.mem_cons_self with ⟨j, d, rfl⟩ | ⟨j, rfl⟩
    · simpa [List.findSome?_cons] using ih
    · by_cases hj : j = i
      · subst hj; simp
      · have : ¬ i = j := fun h => hj h.symm
        simpa [List.findSome?_cons, hj, this] using ih

theorem oks_nil {oks : List Unit} (h : () ∉ oks) : oks = [] := by
  cases oks with
  | nil => rfl
  | cons a l => simp at h

/-- What a new party reads for its share, from true entries. -/
theorem read_true {x : K × K} {c : Cfg (T K)} (h : Inv x c) (i : Fin 3) (l : List (Msg (T K)))
    (hl : ∀ m ∈ l, (∃ j, m.src = .new j) ∨ m ∈ c.queue (.new i)) :
    ∀ e ∈ l.map (fun m => (m.src, m.data)) ++ c.board,
      (∃ j d, e = (.new j, d)) ∨ ∃ j, e = (.old (), some (j, share x j)) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
    rcases hl m hm with ⟨j, hj⟩ | hq
    · exact .inl ⟨j, m.data, by rw [hj]⟩
    · exact .inr ⟨i, by rw [(h.queue i m hq).1, (h.queue i m hq).2]⟩
  · rcases h.board e he with ⟨j, rfl⟩ | h'
    · exact .inl ⟨j, none, rfl⟩
    · exact .inr h'

variable (md : Mode) (x : K × K) (c : Cfg (T K)) (ce : Unit × (ℕ → Unit))

/-- An event with no approval keeps the invariant. -/
theorem inv_apply (h : Inv x c) (e : Ev (T K)) (he : ∀ p pick oks, e = .act p pick oks → () ∉ oks) :
    Inv x (c.apply (rule md) () sign ce e) := by
  cases e with
  | tick => exact ⟨h.poly, h.mine, h.queue, h.board⟩
  | act p pick oks =>
    obtain rfl := oks_nil (he p pick oks rfl)
    cases p with
    | new i =>
      have hr := fromOld_true (i := i) (read_true h i ((c.queue (.new i)).filter fun m => pick m.src m.sent)
        fun m hm => .inr (List.mem_of_mem_filter hm))
      refine ⟨by simpa [Cfg.apply] using h.poly, fun j v => ?_, fun j m hm => ?_, fun e he => ?_⟩
      · by_cases hj : j = i
        · subst hj
          simp only [Cfg.apply, rule, stepNew, Function.update_self, Option.or_eq_some_iff]
          rintro (hv | ⟨-, hv⟩)
          exacts [h.mine j v hv, hr.1 v hv]
        · simpa [Cfg.apply, hj] using h.mine j v
      · simp only [Cfg.apply, rule, stepNew, List.not_mem_nil, if_false, List.filter_nil, List.map_nil,
          List.append_nil] at hm
        split_ifs at hm with hj
        · cases hj; exact h.queue _ m (List.mem_of_mem_filter hm)
        · exact h.queue j m hm
      · simp only [Cfg.apply, rule, stepNew, List.mem_append] at he
        rcases he with he | he
        · exact h.board e he
        · split_ifs at he <;> simp at he
          exact .inl ⟨i, he⟩
    | old o =>
      by_cases hg : (c.host (.old ())).done = false ∧ need md ≤ (Finset.univ.filter (Said c.board)).card
      · refine ⟨by simpa [Cfg.apply, rule, stepOld, hg] using h.poly, fun j v => ?_, fun j m hm => ?_, fun e he => ?_⟩
        · simpa [Cfg.apply] using h.mine j v
        · simp [Cfg.apply, rule, stepOld, hg, h.poly] at hm
          rcases hm with hm | ⟨-, rfl⟩
          · exact h.queue j m hm
          · exact ⟨rfl, rfl⟩
        · simp [Cfg.apply, rule, stepOld, hg, h.poly] at he
          rcases he with he | ⟨j, -, rfl⟩
          · exact h.board e he
          · exact .inr ⟨j, rfl⟩
      · refine ⟨by simpa [Cfg.apply, rule, stepOld, hg] using h.poly, fun j v => ?_, fun j m hm => ?_, fun e he => ?_⟩
        · simpa [Cfg.apply] using h.mine j v
        · simp [Cfg.apply, rule, stepOld, hg] at hm; exact h.queue j m hm
        · simp [Cfg.apply, rule, stepOld, hg] at he; exact h.board e he

/-- A party that has its share keeps it. -/
theorem has_apply (h : Inv x c) (e : Ev (T K)) (i : Fin 3) (hi : Has x c i) :
    Has x (c.apply (rule md) () sign ce e) i := by
  cases e with
  | tick => exact hi
  | act p pick oks =>
    have hb : ∀ y ∈ c.board, y ∈ (c.apply (rule md) () sign ce (.act p pick oks)).board :=
      fun y hy => List.mem_append_left _ hy
    by_cases hp : p = .new i
    · subst hp
      have hr := fromOld_true (i := i) (read_true h i ((c.queue (.new i)).filter fun m => pick m.src m.sent)
        fun m hm => .inr (List.mem_of_mem_filter hm))
      have hm : ∀ v, (c.host (.new i)).mine.or (some (share x i)) = some v → v = share x i := by
        intro v hv
        rcases Option.or_eq_some_iff.1 hv with hv | ⟨-, hv⟩
        exacts [h.mine i v hv, (Option.some.inj hv).symm]
      rcases hi with hi | hi | hi
      · exact .inl (by simp [Cfg.apply, rule, stepNew, hi])
      · obtain ⟨m, hm'⟩ := List.exists_mem_of_ne_nil _ hi
        by_cases hk : pick m.src m.sent = true
        · left
          have := hr.2 (List.mem_append_left _ (List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm', hk⟩, by
            rw [(h.queue i m hm').1, (h.queue i m hm').2]⟩))
          simp only [Cfg.apply, rule, stepNew, Function.update_self, this]
          cases hmi : (c.host (.new i)).mine with
          | none => rfl
          | some v => rw [h.mine i v hmi]; rfl
        · right; left
          refine List.ne_nil_of_mem (a := m) ?_
          simp only [Cfg.apply, if_true]
          exact List.mem_append_left _ (List.mem_filter.2 ⟨hm', by simpa using hk⟩)
      · exact .inr (.inr (hb _ hi))
    · have hp' : Party.new i ≠ p := fun h => hp h.symm
      rcases hi with hi | hi | hi
      · exact .inl (by simpa [Cfg.apply, Function.update_of_ne hp'] using hi)
      · exact .inr (.inl (by simp [Cfg.apply, hp', hi]))
      · exact .inr (.inr (hb _ hi))

/-- When the old party has stopped, the parties of `G` have their shares. The step at which it deals must give
them: `hdeal` says that each has its share already, has said hello, or is served by the mode. -/
theorem done_apply (h : Inv x c) (e : Ev (T K)) (G : Fin 3 → Prop)
    (hd : (c.host (.old ())).done = true → ∀ i, G i → Has x c i)
    (hdeal : ∀ o pick oks, e = .act (.old o) pick oks → ∀ i, G i →
      Has x c i ∨ Said c.board i ∨ md = .reveal ∨ md = .links ∨ md = .wait) :
    ((c.apply (rule md) () sign ce e).host (.old ())).done = true →
      ∀ i, G i → Has x (c.apply (rule md) () sign ce e) i := by
  intro hdone i hi
  by_cases h0 : (c.host (.old ())).done = true
  · exact has_apply md x c ce h e i (hd h0 i hi)
  cases e with
  | tick => exact absurd hdone h0
  | act p pick oks =>
    cases p with
    | new j => exact absurd (by simpa [Cfg.apply] using hdone) h0
    | old o =>
      by_cases hg : (c.host (.old ())).done = false ∧ need md ≤ (Finset.univ.filter (Said c.board)).card
      · have sent : md = .links ∨ Said c.board i → Has x (c.apply (rule md) () sign ce (.act (.old o) pick oks)) i := by
          intro hs
          right; left
          simp [Cfg.apply, rule, stepOld, hg, hs]
        by_cases hs : Said c.board i
        · exact sent (.inr hs)
        rcases hdeal o pick oks rfl i hi with h1 | h1 | rfl | rfl | rfl
        · exact has_apply md x c ce h _ i h1
        · exact absurd h1 hs
        · right; right
          simp [Cfg.apply, rule, stepOld, hg, h.poly, hs]
        · exact sent (.inl rfl)
        · have hall : Finset.univ.filter (Said c.board) = Finset.univ :=
            Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa [need] using hg.2))
          exact absurd (Finset.mem_filter.1 (hall.symm ▸ Finset.mem_univ i)).2 hs
      · exact absurd (by simpa [Cfg.apply, rule, stepOld, hg] using hdone) h0

/-- An invariant of single events along an unapproved schedule holds at the end. -/
theorem runFor_ind (sch : Schedule (T K)) (I : Cfg (T K) → Prop)
    (hI : ∀ c ce, I c → I (c.apply (rule md) () sign ce (sch.at c))) :
    ∀ (d : ℕ) (ω : (T K).Coins) (c : Cfg (T K)), I c → I (runFor (rule md) () sign sch d ω c)
  | 0, _, _, h => h
  | d + 1, _, c, h => runFor_ind sch I hI d _ _ (hI c _ h)

theorem inv_start : Inv x (world md x).start :=
  ⟨rfl, fun i v => by simp only [world]; split_ifs <;> simp [eq_comm], by simp [world], by simp [world]⟩

theorem pt_ne (h2 : (2 : K) ≠ 0) {a b : Fin 3} (h : a ≠ b) : (pt b : K) - pt a ≠ 0 := by
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  fin_cases a <;> fin_cases b <;> simp at h <;> norm_num [pt] <;> exact h2

theorem recon_share (h2 : (2 : K) ≠ 0) {a b : Fin 3} (h : a ≠ b) : recon (a, share x a) (b, share x b) = x.1 := by
  have := pt_ne h2 h
  simp only [recon, share]
  field_simp
  ring

/-- Two parties that have their shares put out the key. -/
theorem two_sign (h2 : (2 : K) ≠ 0) (h : Inv x c) {a b : Fin 3} (hab : a ≠ b) (ha : Has x c a) (hb : Has x c b)
    (ω : (T K).Coins) : (run (rule md) () sign ω
      [.act (.new a) (fun _ _ => true) [()], .act (.new b) (fun _ _ => true) [()]] c).out = some x.1 := by
  have read : ∀ i (l l' : List (Msg (T K))) (b' : (T K).Board), Has x c i → (∀ m ∈ l', ∃ j, m.src = .new j) →
      (∀ e ∈ b', ∃ j, e = (.new j, none)) → l = c.queue (.new i) ++ l' →
      (c.host (.new i)).mine.or (fromOld i (l.map (fun m => (m.src, m.data)) ++ (c.board ++ b'))) = some (share x i) := by
    intro i l l' b' hi hl' hb' hl
    have hr := fromOld_true (x := x) (i := i) (l := l.map (fun m => (m.src, m.data)) ++ (c.board ++ b')) (by
      intro e he
      rw [← List.append_assoc] at he
      rcases List.mem_append.1 he with he | he
      · exact read_true h i l (fun m hm => by
          rw [hl] at hm; exact (List.mem_append.1 hm).symm.imp (hl' m) id) e he
      · obtain ⟨j, rfl⟩ := hb' e he; exact .inl ⟨j, none, rfl⟩)
    cases hm : (c.host (.new i)).mine with
    | some v => rw [h.mine i v hm]; rfl
    | none =>
      rcases hi with hi | hi | hi
      · rw [hm] at hi; cases hi
      · obtain ⟨m, hm'⟩ := List.exists_mem_of_ne_nil _ hi
        exact hr.2 (List.mem_append_left _ (List.mem_map.2 ⟨m, by rw [hl]; exact List.mem_append_left _ hm', by
          rw [(h.queue i m hm').1, (h.queue i m hm').2]⟩))
      · exact hr.2 (List.mem_append_right _ (List.mem_append_left _ hi))
  have ra := read a (c.queue (.new a)) [] [] ha (by simp) (by simp) (by simp)
  rw [List.append_nil] at ra
  have hba : (Party.new b : (T K).P) ≠ .new a := fun h' => hab (Party.new.inj h').symm
  have hsend : (((List.finRange 3).map fun j => ((Party.new j, some (a, share x a)) : (T K).P × (T K).Data)).filter
      fun y => y.1 = .new b) = [(.new b, some (a, share x a))] := by
    fin_cases b <;> simp [List.finRange]
  have rb := read b (c.queue (.new b) ++ [⟨.new a, c.clock, some (a, share x a)⟩]) _
    ((if (c.host (.new a)).done then [] else [none]).map fun y => (.new a, y)) hb (by simp)
    (by split_ifs <;> simp) rfl
  have hnew : fromNew b (c.queue (.new b) ++ [⟨.new a, c.clock, some (a, share x a)⟩]) = some (a, share x a) := by
    rw [fromNew, List.findSome?_append, List.findSome?_eq_none_iff.2]
    · simp [hab]
    · intro m hm; rw [(h.queue b m hm).1]
  simp only [run, Cfg.apply, rule, stepNew, List.filter_true, List.mem_singleton, if_true, ra, Option.toList_some,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, hsend, if_neg hba, Function.update_of_ne hba, List.map_cons,
    List.map_nil, rb, hnew, Option.bind_some, Option.map_some, Option.some_or, recon_share x h2 hab.symm]

end LowerBounds.Resharing.Toy
