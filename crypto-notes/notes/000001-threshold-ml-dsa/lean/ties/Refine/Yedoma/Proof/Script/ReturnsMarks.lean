import Refine.Yedoma.Proof.Script.ReturnsStep
/-! # The steps on the replies to Shift, to a check, to Low and to Band -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function Classical
open Script
open Common (q)
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {y : Replies} {d : ℕ}
attribute [-simp] List.getElem!_eq_getElem?_getD

/-- Mark on all parts of a side. -/
theorem mark_all (B : Begins E) {k st R} {s0 : Script} (hk : k ≤ 1) (h : Inv s n st R) (hR : ∀ a part, min part 1 = k → R a part = some (2, d, d))
    (dn : s.done = d + 1) (e0 : s.tries = s0.tries) (ne : s.living 0 ≠ []) (hc : n.calls + 320 < 2 ^ 16)
    (hv : ∀ x ∈ s.living k, ∃ v ∈ shifted y s.p s.tries[x.1]!.facts x.2 s.tries[x.1]!.parts[x.2]!.shift, Residues 1021 (partShape x.2).slots v) :
    Runs E s n ((s0.living k).forM fun x => mark y x.1 x.2) fun _ s' n' =>
      After 320 s n st (R.side k (3, d, s.done)) s' n' ∧ s'.wants ≠ [] := by
  rw [show s0.living k = s.living k by simp only [Script.living, e0]]
  obtain ⟨nd, len, _⟩ := living_spec (s := s) hk
  have l16 := h.sizes.2.1
  refine (each_runs (c := 10) (z' := (3, d, s.done)) (fun j u => (0 < j → u.wants ≠ []) ∧ ∀ i (hi : i < (s.living k).length), j ≤ i →
    u.tries[(s.living k)[i].1]!.parts[(s.living k)[i].2]! = s.tries[(s.living k)[i].1]!.parts[(s.living k)[i].2]!) (fun _ => s) hk h hR
    (by omega) (by simp) (.refl s) ?_ fun _ => rfl).mono fun _ u m ⟨i2, f, g, w, _⟩ => ⟨⟨i2, f, g.mono (by omega)⟩, w (living_ne hk ne)⟩
  intro j hj u m R i2 f ⟨_, same⟩ c r
  obtain ⟨m1, m2, m3⟩ := member hk hj f
  have x := f.fixed
  refine (mark_runs B i2 m1 m2 m3 r (by omega) (by rw [x.1, (f.tries _).1, same j hj le_rfl]; exact hv _ (List.getElem_mem hj)) c).mono
    fun _ _ _ a => ⟨x.2.2.2.2.2 ▸ a.1.1, f.trans a.1.2.1, a.1.2.2, fun _ => a.2.1, fun i hi le => ?_⟩
  rw [a.2.2 _ _ fun e => by have := (List.Nodup.getElem_inj_iff nd).1 (Prod.ext e.1 e.2); omega, same i hi (by omega)]

theorem Runs.on_true {α} {x z : Grows α} {Q} (h : Runs E s n z Q) : Runs E s n (if ¬ true = true then x else z) Q := h
theorem Runs.on_false {α} {x z : Grows α} {Q} (h : Runs E s n x Q) : Runs E s n (if ¬ false = true then x else z) Q := h
theorem Runs.yes {α} {x : Bool → Grows α} {z : Grows α} {Q} (h : Runs E s n z Q) :
    Runs E s n (Pure.pure true >>= fun b => if ¬ b = true then x b else z) Q := Runs.read rfl h
theorem marks_end {k u m R c} (hk : k ≤ 1) (f1 : s.done = d + 1) (f3 : s.spend = []) (cl : s.count = .closed)
    (hc : n.calls ≤ 3500 * (3 * k + 2 + 1) + 350 * (6 * 0 + 0)) (i2 : Inv u m (.mark k) R) (r : ∀ a part, part < 3 → ∃ e, e ≤ s.done ∧
      (R a part = some (3, e, s.done) ∧ min part 1 = k ∨ R a part = level (3 * k + 2) d a part ∧ min part 1 ≠ k)) (al : Akin s u) (w : u.wants ≠ [])
    (g : Grown c n m) (le : c ≤ 1400) (e1 : u.count = s.count) (e2 : u.spend = s.spend) (e3 : u.begun = (if k = 1 ∧ s.single then 1 else 0))
    (e4 : u.begun = 0 ↔ u.check = none) : Runs E u m (modify ({ · with stage := .mark k }) >>= fun _ => Pure.pure true) (Out s n) := by
  refine Runs.bind (P := fun _ v k' => v = { u with stage := .mark k } ∧ k' = m) (Runs.modify rfl ⟨rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  have dn := al.fixed.2.2.2.2.2
  have := g.calls
  refine Runs.pure ⟨al.fixed, al.facts, fun _ => ⟨⟨(i2.level fun a part hp => ?_).stage _, ⟨hk, e3.trans (if_congr (and_congr_right fun _ => al.single.symm) rfl rfl)⟩,
    by simp only [Stage.rank]; omega, by simp, ⟨fun _ => e1 ▸ cl, e4⟩, by simp [e2, f3]⟩, ⟨_, g⟩, .inl (by simp only [bound, Stage.rank]; omega),
    fun e => (w e).elim, by simp⟩⟩
  obtain ⟨e, he, ⟨c, x⟩ | ⟨c, x⟩⟩ := r a part hp
  · exact ⟨_, _, _, c, by omega, by omega, by simp only [Stage.rank]; omega⟩
  · exact ⟨_, _, _, c, by omega, by omega, by simp only [Stage.rank]; omega⟩

theorem step_shift (B : Begins E) {t k} (h : Starts s n d) (st : s.stage = .shift k) (hy : Reduced y) (S : y.Stand n (d + 1))
    (z : k ≤ 1 ∧ s.begun = 0 ∧ s.living 0 ≠ []) : Runs E s n (step y t) (Out s n) := by
  have i0 := h.inv (by simp [st])
  have i := i0.restage (st' := .mark k) h.fresh.2.1
  have hc := h.fresh.2.2.2
  have cl := h.quiet.1 (by simp only [st, Stage.rank]; omega)
  have ck := h.quiet.2.1 z.2.1
  obtain ⟨f1, f2, f3, _⟩ := h.fresh
  simp only [bound, st, z.2.1, Stage.rank, Stage.phase] at hc i
  have hR : ∀ a part, min part 1 = k → level (3 * k + 2) d a part = some (2, d, d) := fun a part e => by simp [level, e]
  have hv : ∀ x ∈ s.living k, ∃ v ∈ shifted y s.p s.tries[x.1]!.facts x.2 s.tries[x.1]!.parts[x.2]!.shift,
      Residues 1021 (partShape x.2).slots v := fun x m => by
    obtain ⟨m1, m2, m3, m4⟩ := ((living_spec z.1).2.2 x.1 x.2).1 m
    have := (i.laid _ m1 m2 _ m3 _ (hR _ _ m4)).shift rfl
    exact shifted_runs hy S m3 i.valid.1 this.2 this.1
  have fin := fun {u m R c} => marks_end (E := E) (n := n) (u := u) (m := m) (R := R) (c := c) z.1 f1 f3 cl (by omega)
  have side : ∀ a part, part < 3 → ∃ e, e ≤ s.done ∧ (((level (3 * k + 2) d).side k (3, d, s.done)) a part = some (3, e, s.done) ∧ min part 1 = k ∨
      ((level (3 * k + 2) d).side k (3, d, s.done)) a part = level (3 * k + 2) d a part ∧ min part 1 ≠ k) := fun a part _ =>
    ⟨d, by omega, by unfold Marks.side; split; exacts [.inl ⟨rfl, ‹_›⟩, .inr ⟨rfl, ‹_›⟩]⟩
  unfold Script.step
  refine Runs.get ?_
  simp only [st]
  unfold Script.marks
  refine Runs.get ?_
  dsimp only
  refine Runs.ite (fun c => (begin_runs B i (by simp) (by omega)).bind ?_) fun c => Runs.yes ?_
  · rintro b u m (⟨rfl, rfl, rfl⟩ | ⟨rfl, i1, g, _, _, _, p, ch, a, rfl⟩)
    · exact Runs.on_false (Runs.pure ⟨by simp, rfl, by simp⟩)
    have := g.calls
    refine Runs.on_true <| (mark_all B z.1 i1 hR f1 rfl z.2.2 (by omega) hv).bind ?_
    rintro _ u m ⟨a2, w⟩
    obtain ⟨a1, _, _, a4, _, _, _, a8, a9, _⟩ := a2.2.1.rest
    refine Runs.ite (fun e => (e.2 c.2).elim) fun _ => Runs.yes (
      Runs.ite (fun e => (e.2.2 c.1.2).elim) fun _ => fin a2.1 side ⟨a2.2.1.1.1, a2.2.1.1.2, a2.2.1.1.3⟩ w (g.trans a2.2.2) (by omega) a8 a9
        (by rw [a4, if_pos c.1]; simp [z.2.1]) (by rw [a4, a1]; simp))
  · refine (mark_all B z.1 i hR f1 rfl z.2.2 (by omega) hv).bind ?_
    rintro _ u m ⟨a2, w⟩
    have c2 := a2.2.2.calls
    obtain ⟨a1, _, _, a4, _, _, _, a8, a9, _⟩ := a2.2.1.rest
    refine Runs.ite (fun c' => (begin_runs B a2.1 (by simp) (by omega)).bind ?_) fun c' => Runs.yes ( ?_)
    · rintro b u2 m2 (⟨rfl, rfl, rfl⟩ | ⟨rfl, i1, g, _, _, _, p, ch, a, rfl⟩)
      · exact Runs.on_false (Runs.pure ⟨a2.2.1.fixed, a2.2.1.facts, by simp⟩)
      exact Runs.on_true <| Runs.ite (fun e => (c'.2 e.2.1).elim) fun _ =>
        fin i1 side ⟨a2.2.1.1.1, a2.2.1.1.2, a2.2.1.1.3⟩ w (a2.2.2.trans g) (by omega) a8 a9 (by rw [if_pos c'.1]; simp [a4, z.2.1]) (by simp)
    · have nb : ¬ (k = 1 ∧ s.single) := fun e => by by_cases fl : s.p.flat; exacts [c ⟨e, fl⟩, c' ⟨e, fl⟩]
      refine Runs.ite (fun e => ?_) fun _ => fin a2.1 side a2.2.1.1 w a2.2.2 (by omega) a8 a9 (by rw [a4, if_neg nb, z.2.1]) (iff_of_true (a4.trans z.2.1) (a1 ▸ ck))
      obtain ⟨rfl, fl, _⟩ := e
      have x := a2.2.1.fixed
      refine (afterwards_runs B a2.1 (k := 1) (r := 3) (e := d) (d := s.done) le_rfl (fun a part e => by simp [Marks.side, e]) le_rfl (x.1 ▸ fl)
        (by omega) (by omega) (by omega) (.inl rfl)).bind ?_
      rintro _ u3 m3 a3
      obtain ⟨b1, _, _, b4, _, _, _, b8, b9, _⟩ := a3.2.1.rest
      exact fin a3.1 (fun a part _ => ⟨s.done, le_rfl, by
        by_cases e : min part 1 = 1
        · exact .inl ⟨(if_pos e).trans (by rw [x.2.2.2.2.2]), e⟩
        · exact .inr ⟨(if_neg e).trans (if_neg e), e⟩⟩) (a2.2.1.trans a3.2.1).1 (a3.2.1.wants w)
        (a2.2.2.trans a3.2.2) (by omega) (b8.trans a8) (b9.trans a9) (by rw [b4, a4, if_neg nb, z.2.1])
        (iff_of_true (b4.trans (a4.trans z.2.1)) (b1.trans (a1 ▸ ck)))

theorem step_check (B : Begins E) {t k} (h : Starts s n d) (st : s.stage = .check k) (z : 1 ≤ k ∧ k ≤ 3)
    (l : 0 < s.begun ∧ s.tries[s.current]!.alive ∧ Doubts s) : Runs E s n (step y t) (Out s n) := by
  have i := h.inv (by simp [st])
  obtain ⟨f1, f2, f3, hc⟩ := h.fresh
  have := h.basis.sizes
  simp only [bound, st, Stage.rank, Stage.phase] at hc i
  unfold Script.step
  refine Runs.get ?_
  simp only [st]
  refine (after_runs B i h.off f1.ge f2 z l.1 (fun e => l.1.ne' (h.quiet.2.2 e)) l.2.1 l.2.2 (by simp [f3]) (by omega)).bind ?_
  rintro _ u k ⟨x1, x2, x3, x4, x5⟩
  refine Runs.pure ⟨x1.fixed, x1.facts, fun _ => ⟨x2, ?_, ?_, ?_, ?_⟩⟩ <;> rcases x5 with ⟨a, w, rfl⟩ | ⟨nw, a, g, p, r⟩
  exacts [⟨_, .refl _⟩, ⟨_, g⟩, .inr ⟨by simpa only [bound, a, x3, Stage.rank, Stage.phase] using hc, w, x4⟩,
    .inl (by have := g.calls; simp only [bound, r, x3]; omega), fun _ _ => rfl, fun c => (a c).elim, by simp [a],
    fun _ => .inl ⟨.inl ⟨_, st⟩, nw⟩]

theorem step_low (B : Begins E) {t} (h : Starts s n d) (st : s.stage = .low) (hv : ∃ v ∈ s.opened y, Residues q 1536 v)
    (l : 0 < s.begun ∧ s.tries[s.current]!.alive) : Runs E s n (step y t) (Out s n) := by
  have i := h.inv (by simp [st])
  obtain ⟨f1, f2, f3, hc⟩ := h.fresh
  simp only [bound, st, Stage.rank, Stage.phase] at hc i
  unfold Script.step
  refine Runs.get ?_
  simp only [st]
  refine (tallies_runs i f2 hv).bind ?_
  rintro _ _ m ⟨en, i2, hd, v, e, c, rfl⟩
  subst m
  exact Runs.get (counted_runs B i2 h.off f1.ge f2 (.inl rfl) l.1 l.2 hd f3 _ (by simp only; omega))

theorem step_band (B : Begins E) {t sure doubt} (h : Starts s n d) (st : s.stage = .band) (hc' : s.count = .band sure doubt)
    (hv : ∃ v ∈ s.opened y, Residues q doubt.length v) (l : 0 < s.begun ∧ s.tries[s.current]!.alive ∧ Doubts s) :
    Runs E s n (step y t) (Out s n) := by
  have i := h.inv (by simp [st])
  obtain ⟨f1, f2, f3, hc⟩ := h.fresh
  simp only [bound, st, Stage.rank, Stage.phase] at hc i
  unfold Script.step
  refine Runs.get ?_
  simp only [st]
  refine (banded_runs i l.2.2 hc' hv).bind ?_
  rintro g _ _ ⟨rfl, rfl⟩
  exact counted_runs B i h.off f1.ge f2 (.inr rfl) l.1 l.2.1 l.2.2 f3 _ (by omega)

end Refine.Yedoma.Sign
