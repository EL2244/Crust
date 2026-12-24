import Refine.Yedoma.Proof.Script.ReturnsParts
/-! # Shift, the late Fetch and Mark return -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function
open _root_.seed_engine.program (Wire Public Ring Check)
open Script
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {st : Stage} {R : Marks} {a part : ℕ}
attribute [-simp] List.getElem!_eq_getElem?_getD

theorem grown_early {r e u z y} (h0 : n.early e = none)
    (h : Net.Shows { n.sends r with early := update n.early e (some z) } u y n') :
    Grown 1 n n' ∧ n'.last = max n.last r ∧ n'.shown u = some y ∧ n'.early e = some z := by
  refine ⟨?_, by rw [h.2]; rfl, h.shown, by rw [h.2]; simp [Net.tick]⟩
  obtain ⟨h1, rfl⟩ := h
  exact ⟨⟨rfl, rfl, rfl⟩, id, fun e => keep_update h1 e, fun e => keep_update h0 e, id, by simp [Net.tick, Net.sends], id, rfl, rfl, forced_mono⟩

/-- The places of a part while Shift runs over the slots, where x0 are those after Fetch. -/
def Shifting (n : Net) (s : Script) (a part i : ℕ) (x0 x : Places) : Prop :=
  x.fetch = x0.fetch ∧ x.fetched = x0.fetched ∧ x.early.length = (if s.p.flat then i else 0) ∧ x.shift.length = i ∧
  (∀ j : ℕ, ∀ v ∈ x.early[j]?, ∀ z ∈ x0.fetch[j]?, ∃ k ≤ s.done + 1, n.early v = some (z.1, z.2.1, z.2.2, k)) ∧
  ∀ j, ∀ u ∈ x.shift[j]?, Stands n u .Short (s.tries[a]!.facts.heldIn s.p part j).length (s.done + 1)

theorem shift_rest (B : Begins E) (h : Inv s n st R) (ha : a < s.tries.length) (hl : s.tries[a]!.alive) (hp : part < 3) {e d}
    (hR : R a part = some (1, e, d)) (he : e ≤ s.done ∧ (¬ s.p.flat → e + 1 ≤ s.done)) (hc : n.calls + 50 < 2 ^ 16) {s0 : Script}
    (e0 : s0.p = s.p ∧ s0.online = s.online ∧ s0.done = s.done) :
    Runs E s n (do
      Script.on (Build.named a 6)
      (List.range s0.p.slots).forM fun r => do
        let (e, b, z) ← entry (← places a part).fetch r
        Script.on (Build.turnTo r)
        let left ← want .Short (z.rows * z.cols) (.outer a part r)
        let zeta ← want .Short z.cols (.masks a part r)
        if s0.p.flat then do
          let (early, v) ← Script.on (Build.early (plain left 0) e b z zeta (s0.done + 1))
          edit a part fun x => { x with early := x.early ++ [early], shift := x.shift ++ [v] }
        else do
          let kept ← entry (← places a part).fetched r
          let v ← Script.on (Build.openDot (plain left 0) (plain kept 0) ⟨z.cols, 1, 1, z.rows⟩ zeta s0.online s0.done)
          edit a part fun x => { x with shift := x.shift ++ [v] }
      tagged 45) fun _ s' n' => After 50 s n st (R.set a part (some (2, s.done, s.done))) s' n' ∧ s'.wants ≠ [] := by
  have z : Laid n s.p s.tries[a]!.facts part s.tries[a]!.parts[part]! 1 e d := h.laid a ha hl part hp _ hR
  have sz := shape_sizes hp
  have hs := h.slots
  have l16 := h.sizes.2.1
  have lt := late_of h.toBasis
  have dn := h.valid.2.2
  obtain ⟨z1, z2⟩ := z.fetch le_rfl
  simp only [e0.1, e0.2.1, e0.2.2]
  refine ((h.drop a part).tick (by omega) (B.named n a 6 (by unfold lanes; omega) (by omega))).bind ?_
  rintro _ s1 n1 ⟨a1, t1⟩
  refine (Runs.forM (fun i s2 n2 => After (1 + 4 * i) s n st (R.set a part none) s2 n2 ∧ (0 < i → s2.wants ≠ []) ∧
    Shifting n2 s a part i s.tries[a]!.parts[part]! s2.tries[a]!.parts[part]!) ⟨a1, by simp, ?_⟩ ?_).bind ?_
  · rw [t1]; simp [Shifting, z.empty.2 le_rfl]
  · rintro i hi s2 n2 ⟨a2, _, f1, f2, f3, f4, f5, f6⟩
    simp only [List.length_range, List.getElem_range] at hi ⊢
    have fr := a2.2.1
    have c2 := a2.2.2.calls
    have cb := cols_bounds h.valid.1 s.tries[a]!.facts hp hi
    have ha2 : a < s2.tries.length := fr.len ▸ ha
    obtain ⟨u, w, su, sw, ez⟩ := z2 i s.tries[a]!.parts[part]!.fetch[i]! (by rw [getElem!_pos _ i (by omega)]; simp)
    refine Runs.places ha2 ((a2.1.tries a ha2).2.1 ▸ hp) (Runs.entry (by rw [f1]; omega) ?_)
    rw [f1, ez]
    refine (a2.1.tick (by omega) (B.turnTo n2 i (by rw [a2.1.net.2.1, fr.fixed.1]; exact hi))).bind ?_
    rintro _ s3 n3 ⟨a3, t3⟩
    have c3 := a3.2.2.calls
    have a3' := a2.trans a3
    refine (a3.1.want B (by omega) (what := .outer a part i) (c := (partShape part).rows * (s.tries[a]!.facts.heldIn s.p part i).length)
      ⟨rfl, by simp only [Want.count, a3'.2.1.fixed.1, (a3'.2.1.tries a).1]⟩ (mul_small (by omega) (by omega))
      ⟨a3'.2.1.len ▸ ha, hp, a3'.2.1.fixed.1 ▸ hi⟩).bind ?_
    rintro left s4 n4 ⟨a4, t4, hu, w4⟩
    have c4 := a4.2.2.calls
    have a4' := a3'.trans a4
    refine (a4.1.want B (by omega) (what := .masks a part i) (c := (s.tries[a]!.facts.heldIn s.p part i).length)
      ⟨rfl, by simp only [Want.count, a4'.2.1.fixed.1, (a4'.2.1.tries a).1]⟩ (by unfold lanes; omega)
      ⟨a4'.2.1.len ▸ ha, hp, a4'.2.1.fixed.1 ▸ hi⟩).bind ?_
    rintro zeta s5 n5 ⟨a5, t5, hw, w5⟩
    have c5 := a5.2.2.calls
    have a5' := a4'.trans a5
    have same : s5.tries = s2.tries := t5.trans (t4.trans t3)
    have g25 := (a3.2.2.trans a4.2.2).trans a5.2.2
    have sl : Short n5 left _ s.done := ⟨_, a5.2.2.node hu, rfl, rfl, a3'.2.1.fixed.2.2.2.2.2.le⟩
    have sz' : Short n5 zeta _ s.done := ⟨_, hw, rfl, rfl, a4'.2.1.fixed.2.2.2.2.2.le⟩
    have su := a5'.2.2.short su he.1
    have sw := a5'.2.2.short sw he.1
    have ha5 : a < s5.tries.length := a5'.2.1.len ▸ ha
    have d5 := a5'.2.1.fixed.2.2.2.2.2
    have sm := z.small.1
    have l5 := a5.1.net.2.2.1
    refine Runs.ite (fun fl => ?_) fun fl => ?_
    · refine (Runs.on (B.early n5 _ _ _ _ zeta (s.done + 1) ⟨su.has.1, sw.has.1, bounded_plain (by omega), cb.2.trans (by split <;> omega)⟩ (bounded_plain (by omega)) sl.has.1 sz'.has.1
        (Nat.lt_succ_of_le (Net.ready_le.2 (by simpa using ⟨sl.has.2.2, su.has.2.2, sw.has.2.2, sz'.has.2.2⟩))) lt) (room_of (by omega)) (by
          have := price_small (o := 1) (r := (partShape part).rows) (c := (s.tries[a]!.facts.heldIn s.p part i).length) (k := 2 ^ (partShape part).inner) (by omega)
          omega)).bind ?_
      rintro ⟨ea, v⟩ _ n7 ⟨⟨q, rfl⟩, k0, k7⟩
      obtain ⟨g7, l7, y7, e7⟩ := grown_early k0 k7
      have a7 := a5.1.grown (q := q) g7 (by omega)
      refine (a7.1.edit ha5 hp (by simp [Marks.set]) (by simp [same, f1, f2, f3, f4, fl]; omega) (.inl rfl)).mono ?_
      rintro _ s8 _ ⟨rfl, a8, e8⟩
      refine ⟨((a5'.trans a7).trans a8).mono (by omega), fun _ => a8.2.1.wants w5, ?_⟩
      rw [e8, same]
      rw [if_pos fl] at f3
      refine ⟨f1, f2, by simp [f3, fl], by simp [f4], snoc_all (fun j v m z m' => ?_) fun z m => ⟨_, le_rfl, ?_⟩,
        snoc_all (fun j u m => (g25.trans g7).stands (f6 j u m) le_rfl) ⟨_, y7, rfl, by rw [f4], rfl, le_rfl⟩⟩
      · obtain ⟨k, h1, h2⟩ := f5 j v m z m'; exact ⟨k, h1, (g25.trans g7).early h2⟩
      · rw [f3, List.getElem?_eq_getElem (by omega), ← getElem!_pos _ i (by omega), ez] at m
        cases m; exact e7
    · obtain ⟨y1, y2⟩ := z.fetched rfl fl
      refine Runs.places ha5 ((a5.1.tries a ha5).2.1 ▸ hp) (Runs.entry (by rw [same, f2, y1]; exact hi) ?_)
      rw [same, f2]
      have sk := a5'.2.2.short (y2 i s.tries[a]!.parts[part]!.fetched[i]! (by rw [getElem!_pos _ i (y1 ▸ hi)]; simp)) (he.2 fl)
      refine (Runs.on (B.openDot n5 _ _ _ zeta s.online s.done ⟨sl.has.1, sk.has.1, bounded_plain (by dsimp only; omega), by
        split <;> simp⟩ sz'.has.1 (by omega)) (room_of (by omega)) ((Nat.add_le_add_left (price_small (by dsimp only; omega)) _).trans (by omega))).bind ?_
      have rd : n5.ready [left, s.tries[a]!.parts[part]!.fetched[i]!, zeta] ≤ s.done :=
        Net.ready_le.2 (by simpa using ⟨sl.has.2.2, sk.has.2.2, sz'.has.2.2⟩)
      rintro v _ n7 ⟨⟨q, rfl⟩, k7⟩
      obtain ⟨g7, l7, y7⟩ := grown_shows k7
      have a7 := a5.1.grown (q := q) g7 (by simp only [plain] at l7; omega)
      refine (a7.1.edit ha5 hp (by simp [Marks.set]) (by simp [same, f1, f2, f3, f4, fl]; omega) (.inl rfl)).mono ?_
      rintro _ s8 _ ⟨rfl, a8, e8⟩
      refine ⟨((a5'.trans a7).trans a8).mono (by omega), fun _ => a8.2.1.wants w5, ?_⟩
      rw [e8, same]
      rw [if_neg fl] at f3
      exact ⟨f1, f2, by simp [f3, fl], by simp [f4], by simp [List.eq_nil_of_length_eq_zero f3],
        snoc_all (fun j u m => (g25.trans g7).stands (f6 j u m) le_rfl) ⟨_, y7, sl.has.2.1, by simp [f4], rfl, by simp only [plain]; omega⟩⟩
  · rintro _ s2 n2 ⟨a2, w2, f1, f2, f3, f4, f5, f6⟩
    simp only [List.length_range] at a2 w2 f3 f4
    have c2 := a2.2.2.calls
    have fr := a2.2.1
    have z' := z.grown a2.2.2 he.1 le_rfl
    have i2 := a2.1.put (a := a) (part := part) (z := some (2, s.done, s.done)) (by
      rintro _ ⟨⟩
      rw [fr.fixed.1, (fr.tries a).1]
      exact ⟨⟨f2 ▸ z'.small.1, by rw [f3]; split <;> omega, by omega⟩, ⟨by simp, by simp⟩, fun _ => f1 ▸ z'.fetch le_rfl,
        by simp, fun _ c => ⟨by simp [f3, c], f1 ▸ f5⟩, fun _ => ⟨f4, f6⟩, by simp⟩)
    rw [Marks.set_set] at i2
    exact (i2.tick (by omega) (B.plain n2 true _).2.2).mono fun _ s3 n3 ⟨a3, _⟩ =>
      ⟨(After.trans ⟨i2, a2.2⟩ a3).mono (by omega), a3.2.1.wants (w2 (by omega))⟩

theorem shift_runs (B : Begins E) (h : Inv s n st R) (ha : a < s.tries.length) (hl : s.tries[a]!.alive) (hp : part < 3) {e d}
    (hR : R a part = some (if s.p.flat then 0 else 1, e, d)) (he : ¬ s.p.flat → e + 1 ≤ s.done) (hc : n.calls + 100 < 2 ^ 16) :
    Runs E s n (shift a part) fun _ s' n' => After 100 s n st (R.set a part (some (2, s.done, s.done))) s' n' ∧ s'.wants ≠ [] := by
  unfold Script.shift
  refine Runs.get (Runs.ite (fun fl => ?_) fun fl => ?_)
  · refine (fetch_runs B h ha hl hp (by rw [hR, if_pos fl]) (fun c => (c fl).elim) (by omega)).bind ?_
    rintro _ s1 n1 ⟨a1, _⟩
    have fr := a1.2.1
    have := a1.2.2.calls
    refine (shift_rest B a1.1 (fr.len ▸ ha) (fr.alive a ▸ hl) hp (e := s.done) (d := s.done) (by simp [Marks.set])
      ⟨fr.fixed.2.2.2.2.2.ge, fun c => (c (fr.fixed.1 ▸ fl)).elim⟩ (by omega) ⟨fr.fixed.1.symm, fr.fixed.2.2.1.symm, fr.fixed.2.2.2.2.2.symm⟩).mono ?_
    rintro _ s2 n2 ⟨a2, w⟩
    rw [Marks.set_set, fr.fixed.2.2.2.2.2] at a2
    exact ⟨a1.trans a2, w⟩
  · exact (shift_rest B h ha hl hp (by rw [hR, if_neg fl]) ⟨by have := he fl; omega, he⟩ (by omega) ⟨rfl, rfl, rfl⟩).mono
      fun _ _ _ k => ⟨k.1.mono (by omega), k.2⟩

end Refine.Yedoma.Sign
