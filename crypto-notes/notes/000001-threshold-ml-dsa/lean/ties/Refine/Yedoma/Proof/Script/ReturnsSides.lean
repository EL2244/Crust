import Refine.Yedoma.Proof.Script.ReturnsTail
import Refine.Yedoma.Proof.Script.ModelSteps
/-! # The steps on a side, and the step after a check, return -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function
open _root_.seed_engine.program (Wire Public Ring Check)
open Script
open Common (q)
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {st st' : Stage} {R : Marks} {y : Replies}
attribute [-simp] List.getElem!_eq_getElem?_getD

/-- All parts as far as the rank r says, by round e. -/
def level (r e : ℕ) : Marks := fun _ part => some (r - 3 * min part 1, e, e)
theorem Inv.restage (h : Inv s n st R) (w : s.wants = []) : Inv s n st' R := ⟨h.toBasis, h.ball, by simp [w], h.laid⟩
theorem Inv.stage (h : Inv s n st R) (x : Stage) : Inv { s with stage := x } n st R :=
  ⟨⟨h.valid, h.sizes, h.spend, h.net, h.wants, h.tries⟩, h.ball, h.fair, h.laid⟩
/-- From marks by side to a level. -/
theorem Inv.level (h : Inv s n st R) {r} (k : ∀ a part, part < 3 → ∃ r' e d, R a part = some (r', e, d) ∧ e ≤ s.done ∧ d ≤ s.done ∧
    (r' = r - 3 * min part 1 ∨ 3 ≤ r' ∧ 4 ≤ r - 3 * min part 1)) : Inv s n st (level r s.done) := h.weaken fun a ha hl part hp z m => by
  obtain ⟨r', e, d, hR, he, hd, c⟩ := k a part hp
  cases m
  have := (h.laid a ha hl part hp _ hR).grown (.refl n) he hd
  exact .inr (c.elim (· ▸ this) fun c => this.past c.1 c.2)
theorem member {k i} (hk : k ≤ 1) (hi : i < (s.living k).length) {t : Script} (f : Frame s t) :
    (s.living k)[i].1 < t.tries.length ∧ t.tries[(s.living k)[i].1]!.alive ∧ (s.living k)[i].2 < 3 := by
  obtain ⟨h1, h2, h3, _⟩ := ((living_spec hk).2.2 _ _).1 (List.getElem_mem hi)
  exact ⟨f.len ▸ h1, f.alive _ ▸ h2, h3⟩
theorem living_ne {k} (hk : k ≤ 1) (h : s.living 0 ≠ []) : 0 < (s.living k).length := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨h1, h2, _⟩ := ((living_spec (k := 0) (by omega)).2.2 x.1 x.2).1 hx
  exact List.length_pos_of_mem (((living_spec hk).2.2 x.1 k).2 ⟨h1, h2, by omega, by omega⟩)

theorem afterwards_runs (B : Begins E) (h : Inv s n st R) {k r e d} (hk : k ≤ 1) (hR : ∀ a part, min part 1 = k → R a part = some (r, e, d))
    (hr : 3 ≤ r) (fl : s.p.flat) (he : e + 1 ≤ s.done) (hd : d ≤ s.done) {c} (hc : n.calls + 1000 < 2 ^ 16)
    (few : c = 1000 ∨ c = 63 ∧ s.single) :
    Runs E s n (afterwards k) fun _ s' n' => After c s n st (R.side k (r, s.done, s.done)) s' n' := by
  unfold Script.afterwards
  refine Runs.get ((h.tick (by omega) (B.plain n _ 0#u64).2.1).bind ?_)
  rintro _ s1 n1 ⟨a1, _⟩
  have c1 := a1.2.2.calls
  have fr := a1.2.1
  rw [← fr.living]
  refine (each_runs (c := 30) (z' := (r, s.done, s.done)) (fun _ _ => True) (fun _ => s1) hk a1.1 hR (by omega) trivial (.refl s1) ?_
    fun _ => rfl).bind ?_
  · intro i hi s2 n2 R2 i2 f2 _ c2 r2
    obtain ⟨m1, m2, m3⟩ := member hk hi f2
    have f := (fr.trans f2).fixed
    exact (late_runs B i2 m1 m2 m3 r2 hr (f.1 ▸ fl) (f.2.2.2.2.2 ▸ he) (f.2.2.2.2.2 ▸ hd) c2 ⟨f.1.symm, f.2.2.2.2.2.symm⟩).mono
      fun _ _ _ a => ⟨f.2.2.2.2.2 ▸ a.1, f2.trans a.2.1, a.2.2, trivial⟩
  · rintro _ s2 n2 ⟨i2, f2, g2, _⟩
    have c2 := g2.calls
    have len := (living_spec (s := s1) hk).2.1
    have l16 := a1.1.sizes.2.1
    have one := fr.single
    have : 30 * (s1.living k).length ≤ 960 := by omega
    refine (i2.tick (by omega) (B.plain n2 _ 0#u64).2.1).bind ?_
    rintro _ s3 n3 ⟨a3, _⟩
    have c3 := a3.2.2.calls
    exact (a3.1.tick (by omega) (B.plain n3 true _).2.2).mono fun _ _ _ a =>
      ((After.trans (After.trans a1 ⟨i2, f2, g2⟩) a3).trans a.1).mono (by unfold Script.single at *; omega)

theorem enter_runs (B : Begins E) (h : Inv s n st R) {k e d e0 d0} (hk : k ≤ 1) (hR : ∀ a part, min part 1 = k → R a part = some (0, e, d))
    (h0 : k = 1 → ∀ a part, min part 1 = 0 → R a part = some (3, e0, d0)) (he : e0 + 1 ≤ s.done ∧ d0 ≤ s.done) (ne : s.living 0 ≠ [])
    (sp : s.spend = []) (hc : n.calls + 4300 < 2 ^ 16) :
    Runs E s n (enter k) fun _ s' n' => let x : Stage := if s.p.flat then .shift k else .fetch k
      (∃ R', Inv s' n' st R' ∧ (∀ a part, min part 1 = k → R' a part = some (x.rank - 3 * k, s.done, s.done)) ∧
        ∀ a part, min part 1 ≠ k → R' a part = R a part ∨ R' a part = some (3, s.done, s.done) ∧ k = 1) ∧
      Frame { s with spend := s'.spend, stage := x } s' ∧ Grown (if s.p.flat then 4200 else 1600) n n' ∧ s'.wants ≠ [] ∧ s'.spend.length ≤ 16 := by
  refine Runs.mono (Runs.and (Q := fun _ t => t.spend.length ≤ 16) (P := fun _ s' n' => let x : Stage := if s.p.flat then .shift k else .fetch k
      (∃ R', Inv s' n' st R' ∧ (∀ a part, min part 1 = k → R' a part = some (x.rank - 3 * k, s.done, s.done)) ∧
        ∀ a part, min part 1 ≠ k → R' a part = R a part ∨ R' a part = some (3, s.done, s.done) ∧ k = 1) ∧
      Frame { s with spend := s'.spend, stage := x } s' ∧ Grown (if s.p.flat then 4200 else 1600) n n' ∧ s'.wants ≠ []) ?_ fun _ t e => ?_)
    fun _ _ _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2, k.2⟩
  swap
  · rw [show t.spend = s.spend ++ (if k = 1 then s.core.alive else []) from congrArg Core.spend (Model.enter_core e), sp]
    have : s.core.alive.length ≤ s.tries.length := (List.length_filter_le _ _).trans (by simp [Script.core])
    have := h.sizes.2.1
    split <;> simp <;> omega
  unfold Script.enter
  refine Runs.get ((each_runs (c := if s.p.flat then 100 else 50) (z' := (if s.p.flat then 2 else 1, s.done, s.done))
    (fun i t => t.spend.length ≤ i ∧ (0 < i → t.wants ≠ [])) (fun t => { s with spend := t.spend }) hk h hR (by split <;> omega)
    (by simp [sp]) (.refl s) ?_ fun _ => rfl).bind ?_)
  · intro i hi s2 n2 R2 i2 f2 j2 c2 r2
    obtain ⟨m1, m2, m3⟩ := member (s := { s with spend := s2.spend }) hk hi f2
    have l := (living_spec (s := s) hk).2.1
    have l16 := h.sizes.2.1
    have key : ∀ t : Script, Inv t n2 st R2 → Frame { s with spend := t.spend } t → t.spend.length ≤ i + 1 → Runs E t n2
        (if s.p.flat then shift (s.living k)[i].1 (s.living k)[i].2 else fetch (s.living k)[i].1 (s.living k)[i].2 true) fun _ s3 n3 =>
        Inv s3 n3 st (R2.set (s.living k)[i].1 (s.living k)[i].2 (some (if s.p.flat then 2 else 1, s.done, s.done))) ∧
          Frame { s with spend := s3.spend } s3 ∧ Grown (if s.p.flat then 100 else 50) n2 n3 ∧ s3.spend.length ≤ i + 1 ∧ (0 < i + 1 → s3.wants ≠ []) := by
      intro t it ft lt
      obtain ⟨m1, m2, m3⟩ := member (s := { s with spend := t.spend }) hk hi ft
      have f := ft.fixed
      refine Runs.ite (fun fl => ?_) fun fl => ?_
      · simp only [if_pos fl] at c2 ⊢
        refine (shift_runs B it m1 m2 m3 (r2.trans (by rw [if_pos (f.1 ▸ fl)])) (fun c => (c (f.1 ▸ fl)).elim) c2).mono fun _ s3 _ a => ?_
        have sp := a.1.2.1.rest.2.2.2.2.2.2.2.2.1
        exact ⟨f.2.2.2.2.2 ▸ a.1.1, sp ▸ ft.trans a.1.2.1, a.1.2.2, sp ▸ lt, fun _ => a.2⟩
      · simp only [if_neg fl] at c2 ⊢
        refine (fetch_runs B it m1 m2 m3 r2 (fun _ => rfl) c2).mono fun _ s3 _ a => ?_
        have sp := a.1.2.1.rest.2.2.2.2.2.2.2.2.1
        exact ⟨f.2.2.2.2.2 ▸ a.1.1, sp ▸ ft.trans a.1.2.1, a.1.2.2, sp ▸ lt, fun _ => a.2⟩
    refine Runs.ite (fun _ => Runs.get (Runs.need (by unfold lanes; omega) (Runs.bind
      (P := fun _ t m => t = { s2 with spend := s2.spend ++ [(s.living k)[i].1] } ∧ m = n2) (Runs.modify rfl ⟨rfl, rfl⟩) ?_))) fun _ =>
      key s2 i2 f2 (by omega)
    rintro _ _ _ ⟨rfl, rfl⟩
    refine key _ ⟨⟨i2.valid, i2.sizes, ⟨i2.spend.1, fun a m => ?_⟩, i2.net, i2.wants, i2.tries⟩, i2.ball, i2.fair, i2.laid⟩
      ⟨⟨f2.1.1, f2.1.2, f2.1.3⟩, f2.2, by obtain ⟨a, b, c, d, e, f, g, h, _, j⟩ := f2.3; exact ⟨a, b, c, d, e, f, g, h, rfl, j⟩, f2.4⟩ (by simp; omega)
    rcases List.mem_append.1 m with m | m
    · exact i2.spend.2 a m
    · exact List.mem_singleton.1 m ▸ m1
  · rintro _ s2 n2 ⟨i2, f2, g2, _, w2⟩
    replace w2 : s2.wants ≠ [] := w2 (living_ne hk ne)
    have c2 := g2.calls
    have len := (living_spec (s := s) hk).2.1
    have l16 := h.sizes.2.1
    have f := f2.fixed
    have fin : ∀ (t : Script), Frame { s with spend := t.spend } t →
        Frame { s with spend := t.spend, stage := if s.p.flat then .shift k else .fetch k } { t with stage := if s.p.flat then .shift k else .fetch k } :=
      fun t f => ⟨⟨f.1.1, f.1.2, f.1.3⟩, f.2, by obtain ⟨a, _, c, d, e, f, g, h, _, j⟩ := f.3; exact ⟨a, rfl, c, d, e, f, g, h, rfl, j⟩, f.4⟩
    have rk : (if s.p.flat then Stage.shift k else .fetch k).rank - 3 * k = if s.p.flat then 2 else 1 := by split <;> simp [Stage.rank]
    have g : (if s.p.flat then 100 else 50) * (s.living k).length ≤ if s.p.flat then 3200 else 1600 := by split <;> omega
    refine Runs.ite (fun c => ?_) fun c => Runs.modify rfl ⟨⟨_, i2.stage _, fun a part e => by simp [Marks.side, e, rk],
      fun a part e => .inl (by simp [Marks.side, e])⟩, fin s2 f2, g2.mono (by split at g <;> simp_all <;> omega), w2⟩
    obtain ⟨fl, rfl⟩ := c
    simp only [if_pos fl] at g g2 c2 ⊢
    refine (afterwards_runs B i2 (k := 0) (by omega) (fun a part e => by simp only [Marks.side, e]; exact h0 rfl a part e) le_rfl (f.1 ▸ fl)
      (f.2.2.2.2.2 ▸ he.1) (f.2.2.2.2.2 ▸ he.2) (by omega) (.inl rfl)).bind ?_
    rintro _ s3 n3 a3
    have sp := a3.2.1.rest.2.2.2.2.2.2.2.2.1
    refine Runs.modify rfl ⟨⟨_, a3.1.stage _, fun a part e => by simp [Marks.side, e, Stage.rank, fl],
      fun a part e => .inr ⟨by simp only [Marks.side]; rw [if_pos (by omega), f.2.2.2.2.2], trivial⟩⟩, ?_, (g2.trans a3.2.2).mono (by omega), a3.2.1.wants w2⟩
    simpa only [if_pos fl] using fin s3 (sp ▸ f2.trans a3.2.1)

end Refine.Yedoma.Sign
