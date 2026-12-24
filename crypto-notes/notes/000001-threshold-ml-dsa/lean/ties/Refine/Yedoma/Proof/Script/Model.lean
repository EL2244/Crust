import Refine.Yedoma.Proof.Script.ModelRound
/-! The schedule of the script is the model's. -/
noncomputable section
namespace Refine.Yedoma.Sign.Model
open Aeneas Aeneas.Std Rust yedoma Classical Script
open _root_.ExactSeeds (Reply Step PerSlot RunReq unmarked)
variable {t : List ℕ} {v : List Reply} [X : Engine] {y : Replies} {s s1 s' : Script} {b : Bool}
attribute [local irreducible] List.ofFn tally hintShifts vector

theorem step_at (run : step y t (fresh s) = some (b, s1)) : (match s.stage with
    | .top => (hash y >>= fun whole => if whole then enter 0 >>= fun _ => pure whole else pure whole : Grows Bool)
    | .fetch side => (((fresh s).living side).forM fun (a, part) => shift a part) >>= fun _ =>
        modify (fun u : Script => { u with stage := .shift side }) >>= fun _ => pure true
    | .shift side => marks y side
    | .mark side => marked y side
    | _ => step y t) (fresh s) = some (b, s1) := by
  have := run
  simp only [step, run_bind, run_get] at this
  obtain ⟨_, _, e0, this⟩ := this
  cases e0
  rw [show (fresh s).stage = s.stage from rfl] at this
  cases e : s.stage <;> first | exact run | (rw [e] at this; exact this)

theorem round_top (h : s.core.Seen t s.Due v) (st : s.stage = .top) (run : step y t (fresh s) = some (b, s1)) (e : s'.core = s1.core) :
    (b = true → Moves t s' (v ++ s.heard y s')) ∧ (b = false → ∃ x ∈ s'.tries, ¬ Whole (x.cTilde.take 48)) ∧
    ∀ x ∈ s'.tries, x.cTilde.take 48 = commit s.mu x.w1 ∧ x.c = ball (commit s.mu x.w1) := by
  have run := step_at run
  simp only [st, run_bind] at run
  obtain ⟨w, s2, h1, h2⟩ := run
  obtain ⟨m, e2, hm, hg, hb⟩ := hash_core h1 h.long
  have at' := h.stage
  simp only [Core.At, show s.core.stage = .top from st] at at'
  obtain ⟨rfl, b0, al⟩ := at'
  have minds : s'.core.minds = m ∧ b = w ∧ (w = true → s'.core = { s2.core with stage := if s.p.flat then .shift 0 else .fetch 0 }) := by
    cases w
    · cases h2; exact ⟨by rw [e, e2], rfl, by simp⟩
    · obtain ⟨_, s3, h3, e3⟩ := run_bind.1 h2
      cases e3
      have := enter_core h3
      rw [show s2.p = s.p from congrArg Core.p e2] at this
      exact ⟨by rw [e, this, e2], rfl, fun _ => by rw [e, this]; simp [Script.core]⟩
  obtain ⟨mm, rfl, ee⟩ := minds
  have each : ∀ x ∈ s'.tries, ∃ a < s.tries.length, x.mind = m[a]! := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    refine ⟨a, by rw [← show m.length = s.tries.length from hm, ← mm]; simpa [Script.core] using ha, by rw [← mm, mind_get, getElem!_pos s'.tries a ha]⟩
  have take : ∀ x ∈ s'.tries, x.cTilde.take 48 = commit s.mu x.w1 ∧ x.c = ball (commit s.mu x.w1) := fun x hx => by
    obtain ⟨a, ha, ex⟩ := each x hx
    obtain ⟨_, _, h3, h4⟩ := hg a ha
    rw [← ex] at h3 h4
    exact ⟨by rw [show x.cTilde = _ from h3, List.take_left' (commit_length _ _)]; rfl, h4⟩
  refine ⟨fun w => ?_, fun w => ?_, take⟩
  · have len : m.length = s.core.minds.length := by rw [hm]; simp [Script.core, fresh]
    have base : Base s2.core := by rw [e2]; exact ⟨h.valid, h.hints, h.gates, fun a ha => (hg a (hm ▸ ha)).2.1⟩
    have al2 : s2.core.alive = s2.core.clear [] := by
      rw [e2]; simp only [Core.alive, Core.clear, len] at al ⊢
      rw [← al]; exact List.filter_congr fun a ha => (hg a (show a < s.tries.length by simpa [Script.core] using ha)).1
    have tp : s.heard y s' = [.tops s2.core.tops] := by
      simp only [Script.heard, st]; congr 2; funext a; simp only [Core.tops]; rw [e2, ← mm, mind_get]; rfl
    refine ⟨?_, by rw [show s'.spend = _ from congrArg Core.spend (ee w), e2]; rfl⟩
    rw [lead_eq, ee w, tp]
    refine seen_of base ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩ ?_
    have : s2.core.begun = 0 := by rw [e2]; exact b0
    cases s.p.flat <;> exact ⟨rfl, this, al2⟩
  · have : ¬ ∀ a < s.tries.length, Whole (commit s.mu m[a]!.w1) := fun all => by simpa [w] using hb.2 all
    push Not at this
    obtain ⟨a, ha, no⟩ := this
    have ha' : a < s'.tries.length := by have := congrArg List.length mm; simp [Script.core] at this; exact this ▸ hm ▸ ha
    refine ⟨_, List.getElem_mem ha', ?_⟩
    rw [(take _ (List.getElem_mem ha')).1]
    rwa [← mm, mind_get, getElem!_pos s'.tries a ha'] at no

theorem round_fetch {k} (h : s.core.Seen t s.Due v) (st : s.stage = .fetch k) (run : step y t (fresh s) = some (b, s1))
    (e : s'.core = s1.core) : b = true ∧ Moves t s' v := by
  have run := step_at run
  simp only [st, run_bind, run_modify, run_pure] at run
  obtain ⟨_, s2, h1, _, _, e1, e2⟩ := run
  cases e1; cases e2
  have k2 : s2.core = (fresh s).core := Keeps.forM (fun x : ℕ × ℕ => keeps_shift x.1 x.2) _ _ _ h1
  have e' : s'.core = { (fresh s).core with stage := .shift k } := by rw [e, ← k2]; rfl
  refine ⟨rfl, ?_, congrArg Core.spend e'⟩
  rw [lead_eq, e']
  refine seen_of (k := (fresh s).core) (base_of (k := s.core) h (by simp [Script.core, st])) ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩ ?_
  have := h.stage
  rcases k with _ | _ | k <;> simp only [Core.At, show s.core.stage = _ from st] at this
  · simp only [Core.At, Core.lead, List.append_nil]; exact this
  · simp only [Core.At, Core.lead, List.append_nil]; exact this

theorem round_shift {k} (h : s.core.Seen t s.Due v) (st : s.stage = .shift k) (run : step y t (fresh s) = some (b, s1))
    (e : s'.core = s1.core) : b = true ∧ Moves t s' (v ++ s.heard y s') := by
  have run := step_at run
  simp only [st] at run
  have base : Base (fresh s).core := base_of (k := s.core) h (by simp [Script.core, st])
  have := h.stage
  rcases k with _ | _ | k <;> simp only [Core.At, show s.core.stage = _ from st] at this
  · obtain ⟨rfl, c, n, x, e2, z⟩ := marks_core run (by simp) this.2.1 h.gates
    refine ⟨rfl, ?_, congrArg Core.spend (e.trans e2)⟩
    rw [lead_eq, e, e2, this.1]
    exact seen_of base ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩ ⟨⟨_, by simp only [Script.heard, st]; rfl⟩, by simpa using z, this.2.2⟩
  · obtain ⟨x0, φ, rfl, b0, al, ne⟩ := this
    obtain ⟨rfl, c, n, x, e2, z⟩ := marks_core run (fun _ => ne) b0 h.gates
    refine ⟨rfl, ?_, congrArg Core.spend (e.trans e2)⟩
    rw [lead_eq, e, e2]
    exact seen_of base ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
      ⟨x0, φ, _, by simp only [Script.heard, st]; rfl, al, ne, by simpa only [true_and, single_iff] using z⟩

theorem round_mark {k} (h : s.core.Seen t s.Due v) (st : s.stage = .mark k) (run : step y t (fresh s) = some (b, s1))
    (e : s'.core = s1.core) : (b = false → Stops t s s' (v ++ s.heard y s')) ∧ (b = true →
      s'.core.Seen t s'.Due (v ++ s.heard y s' ++ s'.lead) ∧ s'.spend = (if k = 0 then s.core.clear [marksOn s y 0] else []) ∧
      (.pass ∈ s'.lead → s.single → ∀ c ∈ s.check, ∃ k ∈ Build.verdict c s.program, k.1 ≤ s.done + 1)) := by
  have run := step_at run
  simp only [st, marked, run_bind] at run
  obtain ⟨w, s2, h1, h2⟩ := run
  obtain ⟨l, al, hw, pr, m, e2⟩ := filter_alive h1 (Nat.min_le_right _ _)
  have base : Base (fresh s).core := base_of (k := s.core) h (by simp [Script.core, st])
  have heard : s.heard y s' = [.marks (marksOn s y k)] := by simp only [Script.heard, st]; rfl
  have := h.stage
  rw [heard]
  rcases k with _ | _ | k <;> simp only [Core.At, show s.core.stage = _ from st] at this
  · obtain ⟨⟨x, rfl⟩, b0, a0⟩ := this
    have al' : s2.core.alive = s.core.clear [marksOn s y 0] := al.trans (by rw [show (fresh s).core.alive = _ from a0]; exact (clear_snoc _ [] _).symm)
    cases w
    · cases h2
      refine ⟨fun _ r h1 h2 => ?_, by simp⟩
      have : s.core.clear [marksOn s y 0] = [] := by rw [← al']; simpa using hw
      simp [ExactSeeds.step, unmarked_eq (k := s.core) (by simpa [Script.core] using h1), this]
    · simp only [not_true, if_false, if_true, run_bind, run_pure] at h2
      obtain ⟨_, s3, h3, e3⟩ := h2
      cases e3
      have e4 := e.trans (enter_core h3)
      refine ⟨by simp, fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [lead_eq, e4]
        have b2 : s2.core.begun = 0 := by rw [e2]; exact b0
        have tp : s.core.tops = s2.core.tops := l.tops.symm
        refine seen_of (k := { (fresh s).core with spend := s2.spend ++ s2.core.alive }) base
          ⟨l.p, l.limits, l.gates, l.len, rfl, l.v, l.mind⟩ ?_
        cases s2.p.flat <;> exact ⟨x, _, by rw [tp]; rfl, b2,
          al'.trans (congrFun l.clear _).symm, hw.1 rfl⟩
      · rw [show s'.spend = _ from congrArg Core.spend e4, show s2.spend = [] from l.spend, al']; rfl
      · rw [lead_eq, e4]; cases s2.p.flat <;> simp [Core.lead]
  · obtain ⟨x, φ, x', rfl, a0, ne, b0⟩ := this
    have al' : s2.core.alive = s.core.clear [φ, marksOn s y 1] :=
      al.trans (by rw [show (fresh s).core.alive = _ from a0]; exact (clear_snoc _ [φ] _).symm)
    have hT : Tails t s.core ([.tops s.core.tops, .shifts x, .marks φ, .shifts x'] ++ [.marks (marksOn s y 1)]) s2.core.alive 0 [] :=
      ⟨x, φ, x', _, [], rfl, fun u => by rw [al']⟩
    have hT2 := Tails.like (k := (fresh s).core) hT l
    have bg : s2.begun = s.begun ∧ s2.current = s.current ∧ s2.check = s.check ∧ s2.done = s.done + 1 :=
      ⟨congrArg Core.begun e2, congrArg Core.current e2, congrArg Core.check e2, congrArg Core.done e2⟩
    have g2 : s2.gates = s.gates := l.gates
    have g0 : 0 < s.gates := h.gates
    cases w
    · cases h2; exact ⟨fun _ => stops_of hT (.inl (by simpa using hw)) (e ▸ l), by simp⟩
    simp only [not_true, if_false, Nat.succ_ne_zero, run_bind, run_get] at h2
    obtain ⟨_, _, e3, h2⟩ := h2
    cases e3
    by_cases one : s.core.minds.length = 1
    · have one2 : s2.single := (single_iff _).2 (l.len.trans one)
      simp only [if_pos one] at b0
      simp only [one2, if_true, pure_bind, not_true, if_false, run_bind, run_pure] at h2
      obtain ⟨_, s3, h3, e3⟩ := h2
      cases e3
      have a1 := alive_one (l.len.trans one) (hw.1 rfl)
      have c0 : s2.current = 0 := bg.2.1.trans b0.2
      have n1 : s2.begun = 1 := bg.1.trans b0.1
      have g := first_check (t := t) (more := []) h3 (by rw [c0, n1, ← a1]; exact hT2) (by rw [c0, a1]) (by omega) (by omega)
      have mv := moves_of base rfl ⟨l.trans g.1, g.2⟩ e
      refine ⟨by simp, fun _ => ⟨mv.1, mv.2, fun p _ => ?_⟩⟩
      rw [lead_eq, e] at p
      rcases after_core h3 with ⟨_, e4⟩ | ⟨w, _⟩
      · rw [e4] at p; simp only [Core.lead] at p; split at p <;> simp at p
      · rw [bg.2.2.1, pr, bg.2.2.2] at w; exact w
    · have one2 : ¬ s2.single := fun c => one (l.len.symm.trans ((single_iff _).1 c))
      simp only [if_neg one] at b0
      simp only [one2, if_false, run_bind] at h2
      obtain ⟨w, s3, h3, h4⟩ := h2
      have n0 : s2.begun = 0 := bg.1.trans b0
      rcases next_check (t := t) h3 (by rw [n0]; exact hT2) (by omega) with ⟨rfl, rfl, z⟩ | ⟨rfl, g⟩
      · cases h4; exact ⟨fun _ => stops_of hT (z.imp id (by omega)) (e ▸ l), by simp⟩
      · simp only [not_true, if_false, run_bind, run_pure] at h4
        obtain ⟨_, s4, h4, e3⟩ := h4
        cases e3
        have mv := moves_of base rfl ⟨l.trans (g _ _ h4).1, (g _ _ h4).2⟩ e
        exact ⟨by simp, fun _ => ⟨mv.1, mv.2, fun _ c => (one ((single_iff _).1 c)).elim⟩⟩

theorem next_cases {o} (h : next y t s = some (o, s')) : (s.stage = .release ∧ o = .ok .released) ∨ ∃ b s1,
    step y t (fresh s) = some (b, s1) ∧ s'.core = s1.core ∧ s.stage ≠ .release ∧ (b = false ↔ o = .ok .close) := by
  simp only [next, run_bind, run_modify, run_get] at h
  obtain ⟨_, _, e, _, _, e', h⟩ := h
  cases e; cases e'
  split at h
  · next e => cases h; exact .inl ⟨e, rfl⟩
  · next e =>
    obtain ⟨b, s1, h1, h⟩ := run_bind.1 h
    refine .inr ⟨b, s1, h1, ?_⟩
    cases b
    · cases h; exact ⟨rfl, e, by simp⟩
    · simp only [not_true, if_false, run_bind, run_modify, run_get] at h
      obtain ⟨m, s2, h2, _, _, e1, _, _, e2, h⟩ := h
      cases e1; cases e2
      have k2 : s2.core = s1.core := (Keeps.get.bind fun _ => Keeps.ite (keeps_due.bind fun _ => Keeps.pure _) (Keeps.pure _)) _ _ _ h2
      split at h
      · cases h; exact ⟨k2, e, by simp⟩
      · obtain ⟨x, u, h3, e3⟩ := run_map.1 h
        cases e3
        exact ⟨(Keeps.on _ _ _ _ h3).trans k2, e, by cases x <;> simp [Except.map]⟩

/-- All that one round gives. -/
theorem round {o} (h : s.core.Seen t s.Due v) (hy : Reduced y) (run : next y t s = some (o, s')) :
    (o = .ok .close → Stops t s s' (v ++ s.heard y s') ∨ s.stage = .top ∧ ∃ x ∈ s'.tries, ¬ Whole (x.cTilde.take 48)) ∧
    ∀ P, o = .ok (.send P) → s'.core.Seen t s'.Due (v ++ s.said y s') ∧
      (.pass ∈ s.said y s' → (∃ k, s.stage = .check k) ∨ s.stage = .mark 1 ∧ s.single →
        ∀ c ∈ s.check, ∃ k ∈ Build.verdict c s.program, k.1 ≤ s.done + 1) ∧
      s'.spend = if s.stage = .mark 0 then s.core.clear [marksOn s y 0] else [] := by
  rcases next_cases run with ⟨_, rfl⟩ | ⟨b, s1, h1, e, ne, hb⟩
  · simp
  have yes : ∀ P, o = .ok (.send P) → b = true := fun P e => by cases b <;> simp_all
  cases st : s.stage with
  | top =>
    obtain ⟨a1, a2, _⟩ := round_top h st h1 e
    exact ⟨fun c => .inr ⟨rfl, a2 (hb.2 c)⟩, fun P c => ⟨by simpa only [said, st, List.append_assoc] using (a1 (yes P c)).1, by simp,
      (a1 (yes P c)).2⟩⟩
  | fetch k =>
    obtain ⟨rfl, a⟩ := round_fetch h st h1 e
    exact ⟨by simp_all, fun P c => ⟨by simpa only [said, heard, st, List.nil_append] using a.1, by simp, a.2⟩⟩
  | shift k =>
    obtain ⟨rfl, a⟩ := round_shift h st h1 e
    exact ⟨by simp_all, fun P c => ⟨by simpa only [said, st, List.append_assoc] using a.1, by simp, a.2⟩⟩
  | mark k =>
    obtain ⟨a1, a2⟩ := round_mark h st h1 e
    refine ⟨fun c => .inl (a1 (hb.2 c)), fun P c => ?_⟩
    obtain ⟨b1, b2, b3⟩ := a2 (yes P c)
    exact ⟨by simpa only [said, st, List.append_assoc] using b1, fun p q => b3 (by simpa [said, heard, st] using p) (by simp at q; exact q.2),
      by simpa using b2⟩
  | check k =>
    obtain ⟨rfl, a1, a2, a3⟩ := round_check h st h1 e
    exact ⟨by simp_all, fun P c => ⟨by simpa only [said, st] using a1, fun p _ => a3 (by simpa only [said, st] using p), a2⟩⟩
  | low =>
    obtain ⟨a1, a2⟩ := round_low h hy st h1 e
    exact ⟨fun c => .inl (a2 (hb.2 c)), fun P c => ⟨by simpa only [said, st, List.append_assoc] using (a1 (yes P c)).1, by simp,
      (a1 (yes P c)).2⟩⟩
  | band =>
    obtain ⟨a1, a2⟩ := round_band h hy st h1 e
    exact ⟨fun c => .inl (a2 (hb.2 c)), fun P c => ⟨by simpa only [said, st, List.append_assoc] using (a1 (yes P c)).1, by simp,
      (a1 (yes P c)).2⟩⟩
  | release => exact (ne st).elim

end Refine.Yedoma.Sign.Model
