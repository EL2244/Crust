import Refine.Yedoma.Proof.Script.ReturnsReads
/-! # Each step returns -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function Classical
open Script
open Common (q)
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {y : Replies} {d : ℕ}
attribute [-simp] List.getElem!_eq_getElem?_getD

/-- The state at the start of a round, after the reply to round d + 1 was taken. -/
structure Starts (s : Script) (n : Net) (d : ℕ) : Prop where
  basis : Basis s n
  fresh : s.done = d + 1 ∧ s.wants = [] ∧ s.spend = [] ∧ n.calls ≤ bound s
  inv : s.stage ≠ .top → Inv s n s.stage (level s.stage.rank d)
  quiet : (s.stage.rank < 7 → s.count = .closed) ∧ (s.begun = 0 ↔ s.check = none)
  off : n.sealing = false
theorem doubts_closed (h : s.count = .closed) : Doubts s := fun _ _ e => by rw [h] at e; cases e

/-- The first step on a side. -/
theorem enter_out (B : Begins E) {k r s0} (hk : k ≤ 1) (h : Inv s n s.stage (level r d)) (hr : r = 3 * k) (f : s.done = d + 1 ∧ s.wants = [] ∧ s.spend = [])
    (ne : s.living 0 ≠ []) (z : s.begun = 0 ∧ s.count = .closed ∧ s.check = none) (hc : n.calls ≤ 3500 * (r + 1))
    (e0 : (s.p = s0.p ∧ s.limits = s0.limits ∧ s.online = s0.online ∧ s.mu = s0.mu ∧ s.gates = s0.gates ∧ s.done = s0.done) ∧
      s.tries.map (·.facts) = s0.tries.map (·.facts)) : Runs E s n (enter k) fun _ => Out s0 n true := by
  refine (enter_runs B (h.restage (st' := if s.p.flat then .shift k else .fetch k) f.2.1) hk (e := d) (d := d) (e0 := d) (d0 := d)
    (fun a part e => by simp [level, e, hr]) (fun c a part e => by simp [level, e, hr, c]) (by omega) ne f.2.2 (by omega)).mono ?_
  rintro _ u m ⟨⟨R', i, r1, r2⟩, fr, g, w, sp⟩
  obtain ⟨a1, a2, a3, a4, _, _, _, a8, _⟩ := fr.rest
  have x := fr.fixed
  simp only at a1 a2 a3 a4 a8 x
  have c := g.calls
  have lv : u.living 0 ≠ [] := by rw [fr.living]; exact ne
  refine ⟨by simp only [x, e0.1, and_self], fr.facts.trans e0.2, fun _ => ⟨⟨a2 ▸ i.level fun a part hp => ?_, ?_, ?_, ?_, ⟨fun _ => a8 ▸ z.2.1,
    iff_of_true (a4 ▸ z.1) (a1 ▸ z.2.2)⟩, sp⟩, ⟨_, g⟩, .inl ?_, fun e => (w e).elim, ?_⟩⟩
  · by_cases e : min part 1 = k
    · exact ⟨_, _, _, r1 a part e, by omega, by omega, .inl (by rw [e])⟩
    · rcases r2 a part e with c | ⟨c, rfl⟩
      · exact ⟨_, _, _, c, by omega, by omega, by split <;> simp only [Stage.rank] <;> omega⟩
      · exact ⟨_, _, _, c, by omega, by omega, by split <;> simp only [Stage.rank] <;> omega⟩
  · rw [a2]; by_cases fl : s.p.flat
    · simp only [if_pos fl]; exact ⟨hk, a4 ▸ z.1, lv⟩
    · simp only [if_neg fl]; exact ⟨hk, x.1 ▸ fl, a4 ▸ z.1, lv⟩
  · rw [a2]; split <;> simp only [Stage.rank] <;> omega
  · rw [a2]; split <;> simp
  · rw [bound, a2]; by_cases fl : s.p.flat <;> simp only [fl, Stage.rank, if_true, if_false, Bool.false_eq_true] at c ⊢ <;> omega
  · rw [a2]; split <;> simp

theorem step_top (B : Begins E) {t} (h : Starts s n d) (st : s.stage = .top) (S : y.Stand n (d + 1)) (b0 : s.begun = 0)
    (hT : ∀ a < s.tries.length, s.tries[a]!.alive ∧ Topped s n (d + 1) s.tries[a]! ∧
      ∀ part < 3, Laid n s.p s.tries[a]!.facts part s.tries[a]!.parts[part]! 0 d d) : Runs E s n (step y t) (Out s n) := by
  unfold Script.step
  refine Runs.get ?_
  simp only [st]
  refine (hash_runs h.basis h.fresh.2.1 S fun a ha => (hT a ha).2.1).bind ?_
  rintro b _ _ ⟨rfl, c, bl, m, rfl, hm, same⟩
  have fa : m.map (·.facts) = s.tries.map (·.facts) := List.ext_getElem (by simp [hm]) fun i h1 h2 => by
    simp only [List.length_map] at h1 h2
    simpa [h1, h2] using (same i).1
  refine Runs.ite (fun e => Runs.bind (enter_out B (k := 0) (r := 0) (d := d) (by omega) ⟨c, bl, by simp [h.fresh.2.1], fun a ha _ part hp z e => ?_⟩ rfl
    ⟨h.fresh.1, h.fresh.2.1, h.fresh.2.2.1⟩ ?_ ⟨b0, h.quiet.1 (by simp [st, Stage.rank]), h.quiet.2.1 b0⟩ ?_ ⟨by simp, fa⟩) fun _ _ _ o => Runs.pure (e ▸ o))
    fun e => Runs.pure ⟨by simp, fa, fun c => (e c).elim⟩
  · cases e; simp only [(same a).1, (same a).2.1, Nat.zero_sub]; exact (hT a (hm ▸ ha)).2.2 part hp
  · exact List.ne_nil_of_mem (((living_spec (k := 0) (by omega)).2.2 0 0).2
      ⟨c.sizes.1, (same 0).2.2.trans (hT 0 h.basis.sizes.1).1, by omega, rfl⟩)
  · simpa [bound, st, b0, Stage.rank, Stage.phase] using h.fresh.2.2.2

theorem step_fetch (B : Begins E) {t k} (h : Starts s n d) (st : s.stage = .fetch k) (z : k ≤ 1 ∧ ¬ s.p.flat ∧ s.begun = 0 ∧ s.living 0 ≠ []) :
    Runs E s n (step y t) (Out s n) := by
  have i := (h.inv (by simp [st])).restage (st' := .shift k) h.fresh.2.1
  have hc := h.fresh.2.2.2
  simp only [bound, st, z.2.2.1, Stage.rank, Stage.phase] at hc i
  unfold Script.step
  refine Runs.get ?_
  simp only [st]
  refine Runs.get ?_
  refine (each_runs (c := 100) (z := (1, d, d)) (z' := (2, s.done, s.done)) (fun j u => 0 < j → u.wants ≠ []) (fun _ => s) z.1 i
    (fun a part e => by simp [level, e]) (by omega) (by simp) (.refl s) ?_ fun _ => rfl).bind ?_
  · intro j hj u m R i2 f _ c r
    obtain ⟨m1, m2, m3⟩ := member z.1 hj f
    have x := f.fixed
    exact (shift_runs B i2 m1 m2 m3 (r.trans (by rw [if_neg (x.1 ▸ z.2.1)])) (fun _ => by have := h.fresh.1; omega) c).mono
      fun _ _ _ a => ⟨x.2.2.2.2.2 ▸ a.1.1, f.trans a.1.2.1, a.1.2.2, fun _ => a.2⟩
  · rintro _ u m ⟨i2, f, g, w⟩
    obtain ⟨a1, a2, a3, a4, _, _, _, a8, a9, _⟩ := f.rest
    have c := g.calls
    have len := (living_spec (s := s) z.1).2.1
    have l16 := h.basis.sizes.2.1
    have dn := f.fixed.2.2.2.2.2
    have := h.fresh.1
    refine Runs.bind (P := fun _ v k' => v = { u with stage := .shift k } ∧ k' = m) (Runs.modify rfl ⟨rfl, rfl⟩) ?_
    rintro _ _ _ ⟨rfl, rfl⟩
    refine Runs.pure ⟨f.fixed, f.facts, fun _ => ⟨⟨(i2.level fun a part hp => ?_).stage _, ⟨z.1, a4 ▸ z.2.2.1, f.living 0 ▸ z.2.2.2⟩,
      by simp only [Stage.rank]; omega, by simp, ⟨fun _ => a8 ▸ h.quiet.1 (by simp only [st, Stage.rank]; omega), iff_of_true (a4 ▸ z.2.2.1) (a1 ▸ h.quiet.2.1 z.2.2.1)⟩,
      by simp [a9, h.fresh.2.2.1]⟩, ⟨_, g⟩, .inl (by simp only [bound, Stage.rank]; omega), fun e => (w (living_ne z.1 z.2.2.2) e).elim, by simp⟩⟩
    unfold Marks.side level; split
    · exact ⟨_, _, _, rfl, by omega, by omega, by simp only [Stage.rank]; omega⟩
    · exact ⟨_, _, _, rfl, by omega, by omega, by simp only [Stage.rank]; omega⟩

theorem step_mark (B : Begins E) {t k} (h : Starts s n d) (st : s.stage = .mark k) (S : y.Stand n (d + 1))
    (z : k ≤ 1 ∧ s.begun = (if k = 1 ∧ s.single then 1 else 0)) : Runs E s n (step y t) (Out s n) := by
  have i := h.inv (by simp [st])
  have hc := h.fresh.2.2.2
  have cl := h.quiet.1 (by simp only [st, Stage.rank]; omega)
  have b1 : s.begun ≤ 1 := by rw [z.2]; split <;> omega
  obtain ⟨f1, f2, f3, _⟩ := h.fresh
  simp only [bound, st, Stage.rank, Stage.phase] at hc
  unfold Script.step
  refine Runs.get ?_
  simp only [st]
  unfold Script.marked
  rw [Nat.min_eq_left z.1]
  refine (filter_runs z.1 i (e := d) (d := d) (fun a part e => by simp [level, e, st, Stage.rank]) S).bind ?_
  rintro b _ n1 ⟨en, i1, al, ⟨m, rfl⟩, lv⟩
  subst n1
  refine Runs.ite (fun e => Runs.pure ⟨al.fixed, al.facts, by simp⟩) fun e => Runs.ite (fun k0 => ?_) fun k1 => ?_
  · subst k0
    have b0 : s.begun = 0 := by simpa using z.2
    exact Runs.bind (enter_out B (k := 1) (r := 3) le_rfl (by simpa only [st, Stage.rank] using i1) rfl ⟨f1, f2, f3⟩ (lv (not_not.1 e))
      ⟨b0, cl, h.quiet.2.1 b0⟩ (by omega) ⟨al.fixed, al.facts⟩) fun _ _ _ o => Runs.pure o
  · obtain rfl : k = 1 := by omega
    have i7 : Inv { s with tries := m } n s.stage (level 7 d) := i1.weaken fun a ha hl part hp x e => .inr (by
      cases e
      exact (i1.laid a ha hl part hp _ rfl).past (by simp only [st, Stage.rank]; omega) (by simp only; omega))
    refine Runs.get (Runs.ite (fun one => Runs.read rfl (Runs.ite (fun c => (c rfl).elim) fun _ => ?_)) fun one => ?_)
    · have one' : s.single := al.single.1 one
      have bg : s.begun = 1 := by simpa [one'] using z.2
      have alive : m[s.current]!.alive := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (lv (not_not.1 e))
        obtain ⟨h1, h2, _⟩ := ((living_spec (k := 0) (by omega)).2.2 x.1 x.2).1 hx
        have := i1.sizes.2.2.2.2.2
        unfold Script.single at one
        rwa [show s.current = x.1 by simp only at *; omega]
      refine (after_runs B i7 h.off f1.ge f2 (k := 1) (by omega) (by simp [bg]) (fun e => by have := h.quiet.2.2 e; omega) alive (doubts_closed cl) (by simp [f3]) (by omega)).bind ?_
      rintro _ u k ⟨x1, x2, x3, x4, x5⟩
      refine Runs.pure ⟨(al.trans x1).fixed, (al.trans x1).facts, fun _ => ⟨x2, ?_, .inl ?_, ?_, ?_⟩⟩ <;>
        rcases x5 with ⟨a, _, rfl⟩ | ⟨nw, a, g, p, r⟩
      exacts [⟨_, .refl _⟩, ⟨_, g⟩, by simp only [bound, a, x3, Stage.rank]; omega, by have := g.calls; simp only [bound, r, x3]; omega,
        fun _ _ => rfl, fun c => (a c).elim, by simp [a], fun _ => .inl ⟨.inr ⟨st, one'⟩, nw⟩]
    · refine fresh_check B i7 h.off f1.ge f2 (doubts_closed cl) (by simp [f3]) (by omega) (Runs.ite (fun _ => Runs.pure ⟨al.fixed, al.facts, by simp⟩)
        fun c => (c (by simp)).elim) fun s1 n1 k g => Runs.ite (fun c => (c rfl).elim) fun _ => ?_
      have := g.calls
      refine Runs.bind (k (fun _ s2 n2 => Out s _ true s2 n2) fun s2 n2 x1 x2 x4 x5 x3 => ⟨(al.trans x1).fixed, (al.trans x1).facts, fun _ => ?_⟩)
        fun _ _ _ => Runs.pure
      rcases x3 with ⟨x3, rfl⟩ | ⟨rf, g2, ph, rk⟩
      · refine ⟨x2, ⟨_, g⟩, .inl ?_, fun _ c => (x5 c).elim, by simp [x3]⟩
        simp only [bound, x3, Stage.rank]; omega
      · refine ⟨x2, ⟨_, g.trans g2⟩, .inl ?_, fun _ c => (x5 c).elim, fun _ => .inr ⟨rf, x5⟩⟩
        have := g2.calls
        simp only [bound, rk]; omega

end Refine.Yedoma.Sign
