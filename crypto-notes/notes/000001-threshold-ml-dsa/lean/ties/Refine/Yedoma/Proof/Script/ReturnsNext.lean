import Refine.Yedoma.Proof.Script.Returns
/-! # next returns -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function Classical
open Script
open Common (q)
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {y : Replies}
attribute [-simp] List.getElem!_eq_getElem?_getD

/-- The state at the start of a round. -/
def begins (s : Script) : Script := { s with done := s.done + 1, wants := [], spend := [], spendGate := false }
theorem starts_of (h : s.Sound n) (hd : s.done < 256) : Starts (begins s) n s.done := by
  obtain ⟨⟨p1, p2, _, p4, p5⟩, a1, a2, a3, a4, _, a6, _⟩ := h.plain
  have tr := all_iff.1 h.tries
  have b : Basis (begins s) n := ⟨⟨p1, p2, hd⟩, ⟨a1, p4, a2, a3, a4, a6⟩, by simp [begins], ⟨⟨h.net.1, h.seals.1⟩, h.net.2.1, h.net.2.2.2.1.trans (Nat.le_succ _),
    fun c m => by obtain ⟨v, e, l⟩ := h.net.2.2.2.2 c m; exact ⟨v, e, by simp only [begins]; omega⟩⟩, by simp [begins],
    fun a ha => ⟨all_iff.1 p5 a ha, (tr a ha).1, (tr a ha).2.1, (tr a ha).2.2.1⟩⟩
  exact ⟨b, ⟨rfl, rfl, rfl, h.net.2.2.1⟩, fun ne => ⟨b, fun a ha => (tr a ha).2.2.2.1 ne, by simp [begins], fun a ha hl part hp z e => by
    cases e; exact (tr a ha).2.2.2.2 hl part hp⟩, h.quiet, h.seals.2.1⟩

theorem step_runs (B : Begins E) {t} (h : s.Sound n) (hd : s.done < 256) (hy : Reduced y) (S : y.Stand n (s.done + 1)) (ne : s.stage ≠ .release) :
    Runs E (begins s) n (step y t) (Out (begins s) n) := by
  have st := starts_of h hd
  have z := h.stage
  have l := h.late
  cases e : s.stage <;> simp only [e, Stage.rank, forall_true_left] at z l
  · refine step_top B st e S z.1 fun a ha => ⟨(all_iff.1 z.2 a ha).1, (all_iff.1 z.2 a ha).2, fun part hp => ?_⟩
    have := (all_iff.1 h.tries a ha).2.2.2.2 (all_iff.1 z.2 a ha).1 part hp
    simp only [Script.Placed, e, Stage.rank, Nat.zero_sub] at this
    exact this
  · exact step_fetch B st e z
  · exact step_shift B st e hy S z
  · exact step_mark B st e S z
  · exact step_check B st e z l
  · exact step_low B st e (opened_runs hy S z.1 (by unfold lanes; omega) z.2) ⟨l.1, l.2.1⟩
  · obtain ⟨sure, doubt, c, z⟩ := z
    exact step_band B st e c (opened_runs hy S z.1 (by have := (l.2.2 _ _ c).2.2.2.2.1; unfold lanes; omega) z.2) l
  · exact (ne e).elim

theorem sound_of {p k} {g : Bool} (h : Rest s n) (a : Grown k n n') (l : n'.last = n.last) (ck : n'.check = n.check) (hc : n'.calls ≤ bound s)
    (pa : n'.parties = ⟨s.online, 0#u32, s.online, s.online, !s.p.flat⟩) (off : n.sealing = false) (g0 : g → s.spendGate ∨ 0 < s.begun) (g1 : s.spendGate → g)
    (g2 : (s.stage = .mark 1 ∨ s.stage = .check 1) ∧ ¬ (s.p.flat ∧ s.p.fixed) ∧ (∃ c ∈ s.check, n.check c = some (s.done + 1)) → g) :
    Script.Sound { s with program := p, spendGate := g } n' := by
  have i := (h.inv.grown (q := p) a (l ▸ h.inv.net.2.2.1)).1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := i.sizes
  have cut : ∀ c, s.Cut n c → Script.Cut { s with program := p, spendGate := g } n' c := fun c ⟨x, l, y, z⟩ =>
    ⟨x, l, y.imp fun _ _ e => a.stands e le_rfl, z⟩
  have st := h.stage
  refine ⟨⟨⟨i.valid.1, i.valid.2.1, by have := i.valid.2.2; simp only at *; omega, a2, all_iff.2 fun b hb => (i.tries b hb).1⟩, a1, a3, a4, a5,
    fun e => (g0 e).elim i.spend.1 id, a6, i.spend.2, h.spend⟩, ⟨i.net.1.1, i.net.2.1, hc, i.net.2.2⟩,
    ⟨i.wants.1, fun w m => ⟨i.fair w m, i.wants.2 w m⟩⟩, all_iff.2 fun b hb => ⟨(i.tries b hb).2.1, (i.tries b hb).2.2.1, (i.tries b hb).2.2.2,
      fun _ => i.ball b hb, fun hl part hp => i.laid b hb hl part hp _ rfl⟩, ?_, h.late, fun c => c.elim (fun c => g1 (h.low c).1) fun c => g2 (ck ▸ c), h.quiet, pa,
    i.net.1.2, a.seals.2.1.trans off, fun c z x m => a.seals.2.2 ((h.low c).2 z x m)⟩
  show match s.stage with | .top => _ | .fetch k => _ | .shift k => _ | .mark k => _ | .check k => _ | .low => _ | .band => _ | .release => _
  cases e : s.stage <;> simp only [e] at st ⊢
  · exact st
  · exact st
  · exact st
  · exact st
  · exact cut _ st
  · obtain ⟨u, d, c, x⟩ := st; exact ⟨u, d, c, cut _ x⟩
  · exact cut _ st

theorem next_returns (B : Begins E) {m t} (G : s.Good E m) (hd : s.done < 256) (hy : Reduced y) (S : y.Stand m (s.done + 1)) :
    ∃ o s', Script.next y t s = some (o, s') ∧ (s'.p = s.p ∧ s'.online = s.online ∧ s'.gates = s.gates ∧ s'.done = s.done + 1 ∧ s'.limits = s.limits ∧
    s'.tries.map (·.facts) = s.tries.map (·.facts) ∧ (o = .ok (.send none) → s'.Good E m) ∧
    (∀ P, o = .ok (.send (some P)) → ∃ m' R, E.Plans P m' R ∧ s'.Good E m' ∧ m'.terms = m.terms) ∧
    (o = .ok .released → ∃ z ∈ s'.opened y, Residues q 1280 z ∧ s.stage = .release ∧ s'.tries = s.tries ∧ s'.current = s.current)) ∧
    ∀ P, o = .ok (.send P) → s'.stage = .low ∨ s'.stage = .band ∨ s'.stage = .release →
      ((∃ k, s.stage = .check k) ∨ s.stage = .mark 1 ∧ s.single) ∧ ∃ c ∈ s.check, ∃ k ∈ Build.verdict c s.program, k.1 ≤ s.done + 1 := by
  obtain ⟨n, sees, h, m1, m2, m3, m4, m5, m6⟩ := G
  have answered (x : ((∃ k, s.stage = .check k) ∨ s.stage = .mark 1 ∧ s.single) ∧ ¬ Waits (begins s) n) :
      ((∃ k, s.stage = .check k) ∨ s.stage = .mark 1 ∧ s.single) ∧ ∃ c ∈ s.check, ∃ k ∈ Build.verdict c s.program, k.1 ≤ s.done + 1 := by
    have b0 : s.begun ≠ 0 := by
      rcases x.1 with ⟨k, e⟩ | ⟨e, one⟩
      · exact (h.late (by rw [e]; rfl)).1.ne'
      · have := h.stage; simp only [e] at this; simp [this.2, one]
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun e => b0 (h.quiet.2.2 e)
    obtain ⟨v, hv, le⟩ := h.net.2.2.2.2 c hc
    obtain ⟨_, hx, rfl⟩ := B.verdict _ _ _ _ _ sees.choose_spec.2 hv (by unfold late; omega)
    exact ⟨x.1, c, hc, _, hx, not_lt.1 fun l => x.2 ⟨c, hc, _, hv, l⟩⟩
  have S : y.Stand n (s.done + 1) := by unfold Replies.Stand at S ⊢; rwa [← m2]
  have start : Script.next y t s = (if s.stage = .release then Pure.pure (.ok .released) else step y t >>= fun b =>
      if ¬ b then Pure.pure (.ok .close) else do
        let more ← spends
        modify fun s : Script => { s with spendGate := s.spendGate || more }
        let u ← get
        if u.wants = [] ∧ u.check = s.check then Pure.pure (.ok (.send none)) else (·.map (.send ∘ some)) <$> Script.on Build.grow : Grows _)
      (begins s) := rfl
  rw [start]
  by_cases rel : s.stage = .release
  · have z := h.stage
    simp only [rel] at z
    obtain ⟨v, hv, rv⟩ := opened_runs hy S z.1 (by unfold lanes; omega) z.2
    exact ⟨_, begins s, by rw [if_pos rel]; rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp, fun _ => ⟨v, hv, rv, rel, rfl, rfl⟩⟩, by simp⟩
  rw [if_neg rel]
  obtain ⟨b, u, k, e1, sees1, ⟨x1, x2, x3, _, x5, x6⟩, fa, out⟩ := step_runs (t := t) B h hd hy S rel sees
  cases b
  · exact ⟨_, u, run_bind.2 ⟨_, _, e1, rfl⟩, ⟨x1, x3, x5, x6, x2, fa, by simp, by simp, by simp⟩, by simp⟩
  obtain ⟨r, ⟨j, g⟩, hc, same, wt⟩ := out rfl
  have pa : k.parties = ⟨u.online, 0#u32, u.online, u.online, !u.p.flat⟩ := by rw [g.fixed.2.1, h.parties, x1, x3]; rfl
  obtain ⟨more, e2, g0, g2⟩ : ∃ more, spends u = some (more, u) ∧ (more → 0 < u.begun) ∧ ((u.stage = .mark 1 ∨ u.stage = .check 1) ∧
      ¬ (u.p.flat ∧ u.p.fixed) ∧ (∃ c ∈ u.check, k.check c = some (u.done + 1)) → more) := by
    obtain ⟨a, _, _, e, _, rfl, c⟩ := (Runs.get (Runs.ite (fun c => Runs.due B r.inv.toBasis (Runs.pure ⟨rfl,
      by intro e; by_contra z; rw [r.quiet.2.1 (by omega)] at e; simp at e,
      by rintro ⟨_, _, c, hc, e⟩; simp [show u.check = _ from hc, e]⟩)) fun c =>
      Runs.pure ⟨rfl, by simp, fun x => (c ⟨x.1, x.2.1⟩).elim⟩) : Runs E u k spends fun more v _ => v = u ∧ (more → 0 < u.begun) ∧
        ((u.stage = .mark 1 ∨ u.stage = .check 1) ∧ ¬ (u.p.flat ∧ u.p.fixed) ∧ (∃ c ∈ u.check, k.check c = some (u.done + 1)) → more)) sees1
    exact ⟨a, e, c⟩
  have so := fun {p j n'} (a : Grown j k n') l ck hc pa => sound_of (p := p) (g := u.spendGate || more) r a l ck hc pa (g.seals.2.1.trans h.seals.2.1)
    (by simpa using Or.imp_right g0) (by simp +contextual) (fun c => by rw [g2 c, Bool.or_true])
  have lim : bound u + 1 < 2 ^ 16 := by
    have := r.inv.sizes; have := r.stage; have := r.quiet
    unfold bound
    cases e : u.stage <;> simp only [e, Stage.rank, Stage.phase] at * <;> omega
  by_cases c : u.wants = [] ∧ u.check = s.check
  · obtain rfl := same c.1 c.2
    exact ⟨.ok (.send none), { u with spendGate := u.spendGate || more }, run_bind.2 ⟨_, _, e1, run_bind.2 ⟨_, _, e2, by
      show (ite (u.wants = [] ∧ u.check = s.check) _ _ : Grows _) _ = _
      rw [if_pos c]; rfl⟩⟩,
      ⟨x1, x3, x5, x6, x2, fa, fun _ => ⟨_, sees1, so (.refl _) rfl rfl (by omega) pa, m1, m2, m3, m4, by rw [m5, x1, x3]; rfl, m6⟩, by simp, by simp⟩,
      fun _ _ x => answered ((wt x).resolve_right fun y => y.2 c.2)⟩
  · obtain ⟨plan, q2, _, e3, sees2, rfl, hP⟩ := sees1.makes (j := 1) (B.grow k) (by omega) (by omega) fun _ _ e => e.1 ▸ le_rfl
    refine ⟨plan.map (.send ∘ some), { u with program := q2, spendGate := u.spendGate || more }, run_bind.2 ⟨_, _, e1, run_bind.2 ⟨_, _, e2, ?_⟩⟩,
      ⟨x1, x3, x5, x6, x2, fa, by cases plan <;> simp [Except.map], fun P e => ?_, by cases plan <;> simp [Except.map]⟩,
      fun _ e x => answered ((wt x).resolve_right fun y => by cases plan <;> cases e; exact (hP _ rfl).1 y.1)⟩
    · show (ite (u.wants = [] ∧ u.check = s.check) _ _ : Grows _) _ = _
      rw [if_neg c]; exact run_map.2 ⟨_, _, by simp only [Script.on, e3]; rfl, rfl⟩
    · cases plan <;> cases e
      obtain ⟨-, R, hR⟩ := hP P rfl
      exact ⟨_, R, hR, ⟨_, sees2, so (grown_tick k) rfl rfl (hc.elim id fun x => (c x.2).elim) pa, rfl, rfl, rfl, r.inv.net.1.1, pa, rfl⟩,
        g.fixed.1.trans m3.symm⟩

omit X in
theorem returns : ScriptReturns := fun _ B => ⟨new_returns B, fun _ _ _ _ G hd hy S =>
  let ⟨o, s', e, h, _⟩ := next_returns B G hd hy S; ⟨o, s', e, h⟩⟩
omit X in
theorem waits : ScriptWaits := fun _ B _ _ _ _ P _ G hd hy S e => by
  obtain ⟨o, s', e', _, h⟩ := next_returns B G hd hy S
  cases e.symm.trans e'; exact h P rfl

end Refine.Yedoma.Sign
