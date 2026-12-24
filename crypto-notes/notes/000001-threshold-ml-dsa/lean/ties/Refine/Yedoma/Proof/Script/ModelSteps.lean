import Refine.Yedoma.Proof.Script.ModelKeeps
/-! What each step does to the part of the state that the schedule reads. -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Classical Script
open Common (q)
variable [X : Engine] {α β : Type}
instance : Inhabited Mind := ⟨(default : Try).mind⟩
/-- The living attempts. -/
def Core.alive (k : Core) : List ℕ := (List.range k.minds.length).filter (k.minds[·]!.alive)
namespace Model

theorem mind_get (s : Script) (a : ℕ) : s.core.minds[a]! = s.tries[a]!.mind := by
  simp only [Script.core, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases s.tries[a]? <;> rfl
theorem living_eq (s : Script) (side : ℕ) :
    s.living side = s.core.alive.flatMap fun a => if side = 1 then [(a, 1), (a, 2)] else [(a, side)] := by
  simp only [living, Core.alive, mind_get]; simp [Script.core, Try.mind]
theorem living_zero (s : Script) : s.living 0 = s.core.alive.map (·, 0) := by
  rw [living_eq]; simp [List.map_eq_flatMap]

theorem begin_core {s b s'} (h : begin s = some (b, s')) :
    (b = false ∧ s' = s ∧ (s.core.alive = [] ∨ s.begun = s.gates)) ∨ (b = true ∧ ∃ a more c, s.core.alive = a :: more ∧ s.begun ≠ s.gates ∧
      s'.core = { s.core with current := a, begun := s.begun + 1, check := some c }) := by
  simp only [begin, run_bind, run_get] at h
  obtain ⟨_, _, e, h⟩ := h
  cases e
  rw [living_zero] at h
  cases ha : s.core.alive with
  | nil => rw [ha] at h; simp at h; exact .inl ⟨h.1, h.2.symm, .inl rfl⟩
  | cons a more =>
    rw [ha] at h
    simp only [List.map_cons] at h
    split at h
    · next e => simp at h; exact .inl ⟨h.1, h.2.symm, .inr e⟩
    · next e =>
      simp only [run_bind, run_need, run_set, run_pure] at h
      obtain ⟨_, _, ⟨_, e1⟩, _, _, e2, _, s1, h1, e3⟩ := h
      cases e1; cases e2; cases e3
      obtain ⟨c, hc⟩ := checks_core h1
      exact .inr ⟨rfl, a, more, c, rfl, e, hc⟩

theorem verdict_same {c p k} (h : Build.verdict c p = some k) : k.2 = p := by
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; cases e; rfl
theorem run_due {s v s'} (h : due s = some (v, s')) : s' = s ∧ (s.check = none ∧ v = none ∨
    ∃ c k, s.check = some c ∧ Build.verdict c s.program = some k ∧ v = some k.1) := by
  simp only [due, run_bind, run_get] at h
  obtain ⟨_, _, e, h⟩ := h
  cases e
  cases hc : s.check with
  | none => rw [hc] at h; cases h; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | some c =>
    rw [hc] at h
    obtain ⟨_, _, h1, e⟩ := run_bind.1 (show (on (Build.verdict c) >>= fun x => pure (some x)) s = _ from h)
    obtain ⟨k, hk, e'⟩ := Option.map_eq_some_iff.1 h1
    cases e'; cases e
    exact ⟨by rw [verdict_same hk], .inr ⟨c, k, rfl, hk, rfl⟩⟩

/-- The stage after a check that is answered. -/
def past (n : ℕ) (c : Tally) : Stage := if n = 1 then .low else match c, n with | .band _ _, 2 => .band | _, _ => .release
theorem after_core {n s r s'} (h : after n s = some (r, s')) :
    ((∃ c ∈ s.check, ∃ k ∈ Build.verdict c s.program, s.done < k.1) ∧ s'.core = { s.core with stage := .check n }) ∨
    ((∀ c ∈ s.check, ∃ k ∈ Build.verdict c s.program, k.1 ≤ s.done) ∧ s'.core = { s.core with stage := past n s.count }) := by
  simp only [after, run_bind, run_get, run_modify] at h
  obtain ⟨_, _, e, _, _, e', v, s1, h1, h⟩ := h
  cases e; cases e'
  obtain ⟨rfl, hv⟩ := run_due h1
  split at h
  · next w =>
    cases h
    refine .inl ⟨?_, rfl⟩
    obtain ⟨x, hx, lt⟩ := w
    rcases hv with ⟨_, rfl⟩ | ⟨c, k, hc, hk, rfl⟩
    · cases hx
    · cases hx; exact ⟨c, hc, k, hk, lt⟩
  · next w =>
    refine .inr ⟨fun c hc => ?_, ?_⟩
    · rcases hv with ⟨e, _⟩ | ⟨c', k, hc', hk, rfl⟩
      · simp_all
      · cases hc'.symm.trans hc; exact ⟨k, hk, by simpa using w⟩
    · unfold past
      split at h
      · next e =>
        simp only [run_bind, run_modify] at h
        obtain ⟨_, _, e1, _, s1, h1, _, s2, h2, _, s3, h3, h4⟩ := h
        cases e1
        have low (b) : Keeps (sealLow b) := Keeps.get.bind fun _ => .ite (.on _) (.pure _)
        have k3 : s'.core = s3.core := (Keeps.ite (keeps_afterwards 1) (Keeps.pure _)) _ _ _ h4
        rw [k3, low _ _ _ _ h3, opens_core h2, low _ _ _ _ h1, if_pos e]; rfl
      · next e =>
        rw [if_neg e]
        rcases n with _ | _ | _ | n <;> cases hc : s.count <;> first
          | exact (e rfl).elim
          | (simp only [hc] at h; exact (opens_core h).trans (by simp only [Script.core, hc]; try rfl))

theorem enter_core {side s a s'} (h : enter side s = some (a, s')) : s'.core = { s.core with
    stage := if s.p.flat then .shift side else .fetch side, spend := s.spend ++ if side = 1 then s.core.alive else [] } := by
  simp only [enter, run_bind, run_get] at h
  obtain ⟨_, _, e, _, s1, h1, h⟩ := h
  cases e
  have key : ∀ (l : List (ℕ × ℕ)) t t', (l.forM fun (x : ℕ × ℕ) => match x with
      | (a, part) => (do
        if part = 1 then do
          need ((← get).spend.length < lanes)
          modify fun s : Script => { s with spend := s.spend ++ [a] }
        if s.p.flat then shift a part else fetch a part true : Grows PUnit)) t = some (⟨⟩, t') →
      t'.core = { t.core with spend := t.spend ++ (l.filter fun x : ℕ × ℕ => x.2 = 1).map Prod.fst } := by
    intro l
    induction l with
    | nil => intro t t' e; cases e; simp [Script.core]
    | cons x l ih =>
      intro t t' e
      obtain ⟨_, t1, e1, e2⟩ := run_bind.1 e
      have k := Keeps.ite (p := s.p.flat = true) (keeps_shift x.1 x.2) (keeps_fetch x.1 x.2 true)
      rw [ih _ _ e2]
      by_cases hp : x.2 = 1
      · simp only [hp, if_true, run_bind, run_get, run_need, run_modify] at e1
        obtain ⟨_, _, e3, _, _, ⟨_, e4⟩, _, _, e5, e6⟩ := e1
        cases e3; cases e4; cases e5
        have := k _ _ _ (by rw [hp]; exact e6)
        simp only [Script.core, Core.mk.injEq] at this ⊢
        simp [this, hp]
      · simp only [hp, if_false] at e1
        have := k _ _ _ e1
        simp only [Script.core, Core.mk.injEq] at this ⊢
        simp [this, hp]
  have k1 := key _ _ _ h1
  have k2 : ∃ s2 : Script, s2.core = s1.core ∧ s' = { s2 with stage := if s.p.flat then .shift side else .fetch side } := by
    split at h
    · obtain ⟨_, s2, h2, e⟩ := run_bind.1 h
      cases e; exact ⟨s2, keeps_afterwards _ _ _ _ h2, rfl⟩
    · cases h; exact ⟨s1, rfl, rfl⟩
  obtain ⟨s2, k2, rfl⟩ := k2
  have : ((s.living side).filter fun x : ℕ × ℕ => x.2 = 1).map Prod.fst = if side = 1 then s.core.alive else [] := by
    rw [living_eq]
    induction s.core.alive with
    | nil => simp
    | cons a l ih => by_cases e : side = 1 <;> simp_all [List.filter_append]
  rw [this] at k1
  simp only [Script.core, Core.mk.injEq] at k1 k2 ⊢
  simp [k1, k2]

/-- No mark on the parts of attempt a that a list names. -/
def Unmarked (y : Replies) (s : Script) (l : List (ℕ × ℕ)) (a : ℕ) : Prop :=
  ∀ part, (a, part) ∈ l → marksOf y s.tries[a]!.parts[part]! = some 0#u64
theorem filter_core {y side s b s'} (h : filter y side s = some (b, s')) : s'.program = s.program ∧
    (∀ x ∈ s.living side, marksOf y s.tries[x.1]!.parts[x.2]! ≠ none) ∧ (b = true ↔ s'.core.alive ≠ []) ∧
    ∃ m, s'.core = { s.core with minds := m } ∧ m.length = s.tries.length ∧ ∀ a < s.tries.length,
      m[a]! = { s.core.minds[a]! with alive := s.core.minds[a]!.alive && decide (Unmarked y s (s.living side) a) } := by
  simp only [filter, run_bind, run_get, run_pure] at h
  obtain ⟨_, _, e, _, s1, h1, _, _, e1, e2⟩ := h
  cases e; cases e1; cases e2
  have key : ∀ (l : List (ℕ × ℕ)) t t', (l.forM fun (x : ℕ × ℕ) => match x with
      | (a, part) => (do
        let w ← reply (marksOf y (← places a part))
        let t ← attempt a
        setTry a { t with alive := t.alive && w = 0#u64 } : Grows PUnit)) t = some (⟨⟩, t') →
      (∀ x ∈ l, marksOf y t.tries[x.1]!.parts[x.2]! ≠ none) ∧ ∃ m, t' = { t with tries := m } ∧ m.length = t.tries.length ∧
        ∀ a < t.tries.length, m[a]! = { t.tries[a]! with alive := t.tries[a]!.alive && decide (Unmarked y t l a) } := by
    intro l
    induction l with
    | nil => intro t t' e; cases e; exact ⟨by simp, _, rfl, rfl, by simp [Unmarked]⟩
    | cons x l ih =>
      intro t t' e
      obtain ⟨_, t1, e1, e2⟩ := run_bind.1 e
      simp only [run_bind, run_places, run_attempt, reply, Option.map_eq_some_iff, setTry, run_modify] at e1
      obtain ⟨_, _, ⟨ha, hp, e3⟩, _, _, ⟨w, hw, e4⟩, _, _, ⟨_, e5⟩, e6⟩ := e1
      cases e3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4; cases e5; cases e6
      obtain ⟨i1, m, rfl, hm, i2⟩ := ih _ _ e2
      have same : ∀ a : ℕ, (t.tries.set x.1 { t.tries[x.1] with alive := t.tries[x.1].alive && w = 0#u64 })[a]! =
          { t.tries[a]! with alive := t.tries[a]!.alive && (a = x.1 → w = 0#u64) } := fun a => by
        by_cases e : a = x.1
        · subst e; simp [ha]
        · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), e]
      have hw' : marksOf y t.tries[x.1]!.parts[x.2]! = some w := by simpa [ha, hp] using hw
      simp only [same, List.length_set] at i1 i2 hm
      refine ⟨?_, m, rfl, hm, fun a h => ?_⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [hw']; simp
        · exact i1 z hz
      · rw [i2 a h]
        simp only [Unmarked, same, Bool.and_assoc, List.mem_cons]
        congr 2
        rw [← Bool.decide_and, decide_eq_decide]
        constructor
        · rintro ⟨h1, h2⟩ part (e | e)
          · cases e; rw [hw', h1 rfl]
          · exact h2 part e
        · exact fun h1 => ⟨fun e => by subst e; exact Option.some.inj (hw'.symm.trans (h1 x.2 (.inl rfl))), fun part e => h1 part (.inr e)⟩
  obtain ⟨k1, m, rfl, hm, k2⟩ := key _ _ _ h1
  refine ⟨rfl, k1, by simp [living_zero], m.map Try.mind, rfl, by simp [hm], fun a ha => ?_⟩
  rw [mind_get, show (m.map Try.mind)[a]! = m[a]!.mind from mind_get { s with tries := m } a, k2 a ha]; rfl

omit X in
theorem readPiece_length {y p top w i w'} (h : readPiece y p top w i = some w') : w'.length = w.length := by
  simp only [readPiece, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, l, _, h⟩ := h
  split at h
  · cases h
    generalize List.range _ = r
    induction r generalizing w with
    | nil => rfl
    | cons a r ih => rw [List.foldl_cons, ih]; simp
  · cases h
theorem hash_core {y s b s'} (h : hash y s = some (b, s')) (hl : ∀ x ∈ s.core.minds, x.w1.length = 1536) :
    ∃ m, s'.core = { s.core with minds := m } ∧ m.length = s.tries.length ∧ (∀ a < s.tries.length, m[a]!.alive = s.core.minds[a]!.alive ∧
      Residues 16 1536 m[a]!.w1 ∧ m[a]!.ct = commit s.mu m[a]!.w1 ++ .replicate 16 0 ∧ m[a]!.c = ball (commit s.mu m[a]!.w1)) ∧
      (b = true ↔ ∀ a < s.tries.length, Whole (commit s.mu m[a]!.w1)) := by
  simp only [Script.hash, run_bind, run_get] at h
  obtain ⟨_, _, e, h⟩ := h
  cases e
  have := foldlM_keeps (fun i (b : Bool) (t : Script) => ∃ m, t = { s with tries := m } ∧ m.length = s.tries.length ∧
    (∀ a, i ≤ a → m[a]! = s.tries[a]!) ∧ (∀ a < i, m[a]!.alive = s.tries[a]!.alive ∧ Residues 16 1536 m[a]!.w1 ∧
      m[a]!.cTilde = commit s.mu m[a]!.w1 ++ .replicate 16 0 ∧ m[a]!.c = ball (commit s.mu m[a]!.w1)) ∧
      (b = true ↔ ∀ a < i, Whole (commit s.mu m[a]!.w1))) h ⟨_, rfl, rfl, by simp, by simp, by simp⟩ ?_
  · obtain ⟨m, rfl, hm, _, h2, h3⟩ := this
    have get : ∀ a : ℕ, (m.map Try.mind)[a]! = m[a]!.mind := mind_get { s with tries := m }
    simp only [List.length_range] at h2 h3
    exact ⟨m.map Try.mind, rfl, by simp [hm], by simp only [get, mind_get]; exact h2, by simp only [get]; exact h3⟩
  · rintro i hi b t b' t' ⟨m, rfl, hm, h1, h2, h3⟩ e
    simp only [List.getElem_range, run_bind, run_attempt, run_need, reply, Option.map_eq_some_iff, setTry, run_modify, run_pure] at e
    obtain ⟨_, _, ⟨ha, e1⟩, _, _, ⟨_, e2⟩, _, _, ⟨w, hw, e3⟩, _, _, ⟨h16, e4⟩, _, _, e5, e6⟩ := e
    cases e1; cases e2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3; cases e4; cases e5; cases e6
    have hi' : i < s.tries.length := by simpa using hi
    have old : m[i] = s.tries[i] := by simpa [ha, hi'] using h1 i le_rfl
    have len : w.length = 1536 := by
      have : ∀ (l : List ℕ) w0 w, l.foldlM (readPiece y s.p m[i].top) w0 = some w → w.length = w0.length := by
        intro l
        induction l with
        | nil => intro w0 w e; cases e; rfl
        | cons a l ih =>
          intro w0 w e
          obtain ⟨w1, e1, e2⟩ := Option.bind_eq_some_iff.1 e
          rw [ih _ _ e2, readPiece_length e1]
      rw [this _ _ _ hw, old]
      exact hl _ (List.mem_map_of_mem (List.getElem_mem hi'))
    have ne : ∀ a x, a ≠ i → (m.set i x)[a]! = m[a]! := fun a x e => by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
    have eq : ∀ x, (m.set i x)[i]! = x := fun x => by simp [ha]
    refine ⟨_, rfl, by simp [hm], fun a h => by rw [ne a _ (by omega), h1 a (by omega)], fun a h => ?_, ?_⟩
    · by_cases e : a = i
      · subst e; rw [eq]; exact ⟨by simp [old, hi'], ⟨len, h16⟩, rfl, rfl⟩
      · rw [ne a _ e]; exact h2 a (by omega)
    · simp only [Bool.and_eq_true, h3, decide_eq_true_eq]
      constructor
      · rintro ⟨k1, k2⟩ a h
        by_cases e : a = i
        · subst e; rw [eq]; exact k2
        · rw [ne a _ e]; exact k1 a (by omega)
      · exact fun k => ⟨fun a h => by simpa only [ne a _ (by omega : a ≠ i)] using k a (by omega), by simpa only [eq] using k i (by omega)⟩

theorem tallies_core {y t s a s'} (h : tallies y t s = some (a, s')) : ∃ v ∈ s.opened y, v.length = 1536 ∧ s.current < s.tries.length ∧
    let x := s.core.minds[s.current]!
    s' = { s with v := v, shifts := .ofFn (hintShifts t x.c), count := tally v (.ofFn (hintShifts t x.c)) x.w1 s.p.range s.limits.hints.val } := by
  simp only [tallies, run_bind, run_get, run_attempt, run_need, reply, Option.map_eq_some_iff, run_set] at h
  obtain ⟨_, _, e, _, _, ⟨v, hv, e1⟩, _, _, ⟨ha, e2⟩, _, _, ⟨⟨h1, _⟩, e3⟩, e4⟩ := h
  cases e; cases e1; cases e2; cases e3; cases e4
  exact ⟨_, hv, h1, ha, by rw [mind_get, getElem!_pos s.tries _ ha]; rfl⟩
theorem banded_core {y s g s' sure doubt} (h : banded y s = some (g, s')) (hc : s.count = .band sure doubt) : s' = s ∧
    ∃ m ∈ s.opened y, doubt.length ≤ m.length ∧
      (g ↔ Banded s.v s.shifts s.core.minds[s.current]!.w1 sure doubt m s.p.range s.limits.hints.val) := by
  simp only [banded, run_bind, run_get] at h
  obtain ⟨_, _, e, h⟩ := h
  cases e
  simp only [hc, run_bind, run_attempt, run_need, reply, Option.map_eq_some_iff, run_pure] at h
  obtain ⟨_, _, ⟨ha, e2⟩, _, _, ⟨v, hv, e1⟩, _, _, ⟨h1, e3⟩, e4⟩ := h
  cases e1; cases e2; cases e3; cases e4
  exact ⟨rfl, _, hv, h1.2.2.2.1, by rw [mind_get, getElem!_pos s.tries _ ha]; rfl⟩
theorem opened_under {y : Replies} {s : Script} {v} (h : s.opened y = some v) (hy : Reduced y) :
    ∀ x ∈ v, x < q := by
  unfold opened at h
  split at h
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    clear h
    generalize s.pieces = ps at hl
    induction ps generalizing l with
    | nil => cases hl; simp
    | cons p ps ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
      obtain ⟨a, ha, b, hb, rfl⟩ := hl
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hy _ _ _ ha x hx
      · exact ih b hb x hx
  · cases h

end Model
end Refine.Yedoma.Sign
