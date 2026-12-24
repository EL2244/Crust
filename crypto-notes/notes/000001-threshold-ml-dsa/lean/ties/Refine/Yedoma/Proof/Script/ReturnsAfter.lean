import Refine.Yedoma.Proof.Script.ReturnsSides
/-! # The end of a round -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function Classical
open _root_.seed_engine.program (Wire Public Ring Check)
open Script
open Common (q)
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {st : Stage} {R : Marks} {y : Replies}
attribute [-simp] List.getElem!_eq_getElem?_getD

def bound (s : Script) : ℕ := 3500 * (s.stage.rank + 1) + 350 * (6 * s.begun + s.stage.phase)
/-- What the count has left for Band. -/
def Doubts (s : Script) : Prop := ∀ sure doubt, s.count = .band sure doubt →
  Residues q 1536 s.v ∧ s.shifts.length = 1536 ∧ sure ≤ 1536 ∧ doubt ≠ [] ∧ doubt.length ≤ 1536 ∧ ∀ i ∈ doubt, i < 1536
/-- The state after a step that goes on, before the gate is marked and the plan grows. -/
structure Rest (s : Script) (n : Net) : Prop where
  inv : Inv s n s.stage (level s.stage.rank s.done)
  stage : match s.stage with
    | .top => False
    | .fetch k => k ≤ 1 ∧ ¬ s.p.flat ∧ s.begun = 0 ∧ s.living 0 ≠ []
    | .shift k => k ≤ 1 ∧ s.begun = 0 ∧ s.living 0 ≠ []
    | .mark k => k ≤ 1 ∧ s.begun = (if k = 1 ∧ s.single then 1 else 0)
    | .check k => 1 ≤ k ∧ k ≤ 3
    | .low => s.Cut n 1536
    | .band => ∃ sure doubt, s.count = .band sure doubt ∧ s.Cut n doubt.length
    | .release => s.Cut n 1280
  late : s.stage.rank = 7 → 0 < s.begun ∧ s.tries[s.current]!.alive ∧ Doubts s
  low : s.stage = .low → s.spendGate ∧ (s.p.Sealed ∧ s.p.flat ∧ s.p.fixed → ∀ u ∈ s.pieces, (u, s.done + 1) ∈ n.forced)
  quiet : (s.stage.rank < 7 → s.count = .closed) ∧ (s.begun = 0 ↔ s.check = none)
  spend : s.spend.length ≤ 16

theorem Runs.congr {α} {x y : Grows α} {Q} (e : x = y) (h : Runs E s n y Q) : Runs E s n x Q := e ▸ h
/-- The word of the program is read by no invariant. -/
theorem Inv.word (h : Inv s n st R) (b) : Inv s { n with sealing := b } st R :=
  ⟨⟨h.valid, h.sizes, h.spend, h.net, h.wants, h.tries⟩, h.ball, h.fair, fun a x y z u v w =>
    let l := h.laid a x y z u v w; ⟨l.small, l.empty, l.fetch, l.fetched, l.early, l.shift, l.mark⟩⟩
theorem sealLow_runs (B : Begins E) (h : Inv s n st R) (hc : n.calls + 1 < 2 ^ 16) (b) :
    Runs E s n (sealLow b) fun _ s' n' => (∃ q, s' = { s with program := q }) ∧ Inv s' n' st R ∧ Grown 1 n { n' with sealing := n.sealing } ∧
      n'.sealing = if s.p.Sealed ∧ s.p.flat ∧ s.p.fixed then b else n.sealing :=
  Runs.get (Runs.ite (fun c => (Runs.on (B.seal n b h.net.1.1 (by rw [h.net.1.2, if_pos c.1]; nofun)) hc).mono (by
    rintro _ _ _ ⟨⟨q, rfl⟩, rfl⟩
    exact ⟨⟨q, rfl⟩, (h.grown (grown_tick n) h.net.2.2.1).1.word b, grown_tick n, (if_pos c).symm⟩))
    fun c => Runs.pure ⟨⟨_, rfl⟩, h, (Grown.refl n).mono (by omega), (if_neg c).symm⟩)
omit X in
theorem Grown.word {k} (a : Grown k n n') (b) : Grown k { n with sealing := b } { n' with sealing := b } :=
  ⟨a.1, a.2, a.3, a.4, a.5, a.6, a.7, a.8.1, rfl, a.8.2.2⟩
/-- Low, under its seal. -/
theorem low_runs {β} {f : Unit → Grows β} {Q} (B : Begins E) (h : Inv s n .low R) (off : n.sealing = false) (hc : n.calls + 262 < 2 ^ 16)
    (fair : ∀ r < s.p.slots, ∀ first c, first + c ≤ 1536 → (wanted .low s.current r first c).Fair { s with stage := .low })
    (k : ∀ u m, Inv u m .low R ∧ Frame { s with pieces := u.pieces, stage := .low } u ∧ Grown 262 n m ∧ u.Cut m 1536 ∧ u.wants ≠ [] ∧
      (s.p.Sealed ∧ s.p.flat ∧ s.p.fixed → ∀ x ∈ u.pieces, (x, s.done + 1) ∈ m.forced) → Runs E u m (f ()) Q) :
    Runs E s n (sealLow true >>= fun _ => opens .low 1536 >>= fun _ => sealLow false >>= f) Q := by
  refine (sealLow_runs B h (by omega) true).bind ?_
  rintro _ _ n1 ⟨⟨q, rfl⟩, i1, g1, o1⟩
  have : n1.calls ≤ n.calls + 1 := g1.calls.2
  refine (opens_runs B i1 (total := 1536) (by omega) (by omega) fair).bind ?_
  rintro _ u n2 ⟨i2, f2, g2, cut, w2, fo⟩
  have := g2.calls
  refine (sealLow_runs B i2 (by omega) false).bind ?_
  rintro _ _ n3 ⟨⟨q', rfl⟩, i3, g3, o3⟩
  obtain ⟨l, l1, l2⟩ := cut.2
  have e : n3.sealing = n.sealing := by
    rw [o3, g2.seals.2.1, o1, off, show u.p = s.p from f2.fixed.1]; split <;> rfl
  have g : Grown 262 n { n3 with sealing := n.sealing } := (g1.trans (g2.word _)).trans (g3.word _)
  exact k _ _ ⟨i3, ⟨⟨f2.1.1, f2.1.2, f2.1.3⟩, f2.2, f2.3, f2.4⟩, ⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, g.8.1, e, g.8.2.2⟩, ⟨cut.1, l, l1.imp fun _ _ x => g3.stands x le_rfl, l2⟩, w2,
    fun c x m => g3.seals.2.2 (fo (o1.trans (if_pos c)) x m)⟩
theorem after_runs (B : Begins E) {e} (h : Inv s n st (level 7 e)) (off : n.sealing = false) (he : e + 1 ≤ s.done) (w : s.wants = []) {k} (hk : 1 ≤ k ∧ k ≤ 3)
    (b0 : 0 < s.begun) (ck : s.check ≠ none) (al : s.tries[s.current]!.alive) (hd : Doubts s) (sp : s.spend.length ≤ 16) (hc : n.calls + 1300 < 2 ^ 16) :
    Runs E s n (after k) fun _ s' n' => Akin s s' ∧ Rest s' n' ∧ s'.begun = s.begun ∧ s'.check = s.check ∧
      ((s'.stage = .check k ∧ s'.wants = [] ∧ n' = n) ∨ (¬ Waits s n ∧ s'.wants ≠ [] ∧ Grown 330 n n' ∧ 2 * k - 1 ≤ s'.stage.phase ∧ s'.stage.rank = 7)) := by
  have cur := h.sizes.2.2.2.2.2
  have lift : ∀ {t : Script} {m x}, t.done = s.done → Inv t m x (level 7 e) → Inv t m x (level 7 t.done) := fun d i =>
    i.level fun a part _ => ⟨_, e, e, rfl, by omega, by omega, .inl rfl⟩
  unfold Script.after
  refine Runs.bind (P := fun _ t m => t = { s with stage := .check k } ∧ m = n) (Runs.modify rfl ⟨rfl, rfl⟩) ?_
  rintro _ _ n9 ⟨rfl, en⟩
  subst n9
  refine Runs.get (Runs.due B (h.stage _).toBasis (Runs.ite (fun _ => Runs.pure ⟨⟨by simp, rfl, by simp⟩,
    ⟨lift rfl ((h.stage _).restage w), hk, fun _ => ⟨b0, al, hd⟩, by simp, ⟨by simp [Stage.rank], iff_of_false b0.ne' ck⟩, sp⟩, rfl, rfl, .inl ⟨rfl, w, rfl⟩⟩)
    fun no => ?_))
  have nw : ¬ Waits s n := fun ⟨c, hc, v, hv, lt⟩ => no ⟨v, by simp [show s.check = _ from hc, show n.check c = _ from hv], lt⟩
  have t := h.tries _ cur
  have ball := h.ball _ cur
  have fin : ∀ {g x total u m}, Frame { s with stage := x, spendGate := g, pieces := u.pieces } u → Inv u m x (level 7 u.done) → x.rank = 7 →
      (match x with | .low => total = 1536 ∧ g ∧ (s.p.Sealed ∧ s.p.flat ∧ s.p.fixed → ∀ x ∈ u.pieces, (x, s.done + 1) ∈ m.forced) | .band => ∃ sure doubt, s.count = .band sure doubt ∧ total = doubt.length
                    | .release => total = 1280 | _ => False) →
      u.Cut m total → Akin s u ∧ Rest u m ∧ u.begun = s.begun ∧ u.check = s.check := fun {g x total u m} f i r c cut => by
    obtain ⟨r1, r2, r3, r4, _, r6, r7, r8, r9, r10⟩ := f.rest
    simp only at r1 r2 r3 r4 r6 r7 r8 r9 r10
    refine ⟨⟨f.1.1, f.1.2, f.1.3⟩, ⟨by rw [r2, r]; exact i, ?_, fun _ => ⟨r4 ▸ b0, by rw [r3, f.alive]; exact al, ?_⟩, ?_,
      ⟨by rw [r2]; omega, iff_of_false (by omega) (r1 ▸ ck)⟩, r9 ▸ sp⟩, r4, r1⟩
    · rw [r2]; cases x <;> first | exact c.elim | exact c.1 ▸ cut | exact c ▸ cut | skip
      obtain ⟨a, b, c1, rfl⟩ := c; exact ⟨a, b, r8 ▸ c1, cut⟩
    · unfold Doubts; rw [r6, r7, r8]; exact hd
    · intro e; rw [r2] at e; subst e; exact ⟨r10 ▸ c.2.1, by rw [show u.p = s.p from f.fixed.1, show u.done = s.done from f.fixed.2.2.2.2.2]; exact c.2.2⟩
  refine Runs.ite (fun k1 => ?_) fun k1 => ?_
  · refine Runs.bind (P := fun _ t m => t = { s with stage := .check k, spendGate := true } ∧ m = n) (Runs.modify rfl ⟨rfl, rfl⟩) ?_
    rintro _ _ n9 ⟨rfl, en⟩
    subst n9
    have i : Inv { s with stage := .check k, spendGate := true } _ .low (level 7 e) :=
      ⟨⟨h.valid, h.sizes, ⟨fun _ => b0, h.spend.2⟩, h.net, h.wants, h.tries⟩, h.ball, by simp [w], h.laid⟩
    refine low_runs B i off (by omega) (fun r hr f c le => ⟨rfl, b0, rfl, cur, hr, le, ball, t.2.2.1⟩) ?_
    rintro u m ⟨i2, f2, g2, cut, w2, fo⟩
    have c2 := g2.calls
    have st2 : u.stage = .low := f2.rest.2.1
    have d2 : u.done = s.done := f2.fixed.2.2.2.2.2
    refine Runs.ite (fun c => ?_) fun _ => Runs.pure ?_
    · refine (afterwards_runs B i2 (k := 1) (r := 4) (e := e) (d := e) (c := 63) le_rfl (fun a part x => by simp [level, x]) (by omega) (f2.fixed.1 ▸ c.1) (by omega)
        (by omega) (by omega) (.inr ⟨rfl, f2.single.2 c.2⟩)).mono fun _ u3 m3 a3 => ?_
      have d3 : u3.done = u.done := a3.2.1.fixed.2.2.2.2.2
      have pc : u3.pieces = u.pieces := a3.2.1.rest.2.2.2.2.1
      obtain ⟨x1, x2, x3, x4⟩ := fin (g := true) (x := .low) (total := 1536) (pc ▸ f2.trans a3.2.1)
        (a3.1.level fun a part hp => by
          unfold Marks.side level; split
          · exact ⟨_, _, _, rfl, d3.ge, d3.ge, .inl (by omega)⟩
          · exact ⟨_, _, _, rfl, by omega, by omega, .inl rfl⟩) rfl ⟨rfl, rfl, fun c x m => a3.2.2.seals.2.2 (fo c x (pc ▸ m))⟩
        ⟨pc ▸ cut.1, by obtain ⟨l, l1, l2⟩ := cut.2; exact ⟨l, pc ▸ l1.imp fun _ _ x => a3.2.2.stands x (by omega), l2⟩⟩
      have : u3.stage = .low := a3.2.1.rest.2.1.trans st2
      exact ⟨x1, x2, x3, x4, .inr ⟨nw, a3.2.1.wants w2, g2.trans a3.2.2 |>.mono (by omega), by simp [this, k1, Stage.phase], by rw [this]; rfl⟩⟩
    · obtain ⟨x1, x2, x3, x4⟩ := fin (g := true) (x := .low) f2 (lift d2 i2) rfl ⟨rfl, rfl, fo⟩ cut
      exact ⟨x1, x2, x3, x4, .inr ⟨nw, w2, g2.mono (by omega), by simp [st2, k1, Stage.phase], by rw [st2]; rfl⟩⟩
  · have rel : Runs E { s with stage := .check k } n (opens .release 1280) fun _ s' m => Akin s s' ∧ Rest s' m ∧ s'.begun = s.begun ∧
        s'.check = s.check ∧ ((s'.stage = .check k ∧ s'.wants = [] ∧ m = n) ∨
          (¬ Waits s n ∧ s'.wants ≠ [] ∧ Grown 330 n m ∧ 2 * k - 1 ≤ s'.stage.phase ∧ s'.stage.rank = 7)) :=
      (opens_runs B ((h.stage (.check k)).restage (st' := .release) w) (total := 1280) (by omega) (by omega) fun r hr f c le => ⟨rfl, rfl, cur, hr, le, ball⟩).mono
        fun _ u m ⟨i2, f2, g2, cut, w2, _⟩ => by
          have st2 : u.stage = .release := f2.rest.2.1
          obtain ⟨x1, x2, x3, x4⟩ := fin (x := .release) f2 (lift f2.fixed.2.2.2.2.2 i2) rfl rfl cut
          exact ⟨x1, x2, x3, x4, .inr ⟨nw, w2, g2.mono (by omega), by simp [st2, Stage.phase]; omega, by rw [st2]; rfl⟩⟩
    have all : s.count = .closed ∨ s.count = .decided ∨ ∃ a b, s.count = .band a b := by cases s.count <;> simp
    obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
    · obtain hc' | hc' | ⟨sure, doubt, hc'⟩ := all
      · exact Runs.congr (by simp only [hc']) rel
      · exact Runs.congr (by simp only [hc']) rel
      · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd _ _ hc'
        refine Runs.congr (y := opens .band doubt.length) (by simp only [hc']) ?_
        refine (opens_runs B ((h.stage (.check 2)).restage (st' := .band) w) ⟨List.length_pos_iff.2 d4, d5⟩ (by omega)
          fun r hr f c le => ⟨b0, sure, doubt, hc', le, d5, d6⟩).mono fun _ u m ⟨i2, f2, g2, cut, w2, _⟩ => ?_
        have st2 : u.stage = .band := f2.rest.2.1
        obtain ⟨x1, x2, x3, x4⟩ := fin (x := .band) f2 (lift f2.fixed.2.2.2.2.2 i2) rfl ⟨_, _, hc', rfl⟩ cut
        exact ⟨x1, x2, x3, x4, .inr ⟨nw, w2, g2.mono (by omega), by simp [st2, Stage.phase], by rw [st2]; rfl⟩⟩
    · obtain hc' | hc' | ⟨sure, doubt, hc'⟩ := all <;> exact Runs.congr (by simp only [hc']) rel

/-- The outcome of a step from s0 on n0. -/
def Out (s0 : Script) (n0 : Net) (b : Bool) (s' : Script) (n' : Net) : Prop :=
  (s'.p = s0.p ∧ s'.limits = s0.limits ∧ s'.online = s0.online ∧ s'.mu = s0.mu ∧ s'.gates = s0.gates ∧ s'.done = s0.done) ∧
  s'.tries.map (·.facts) = s0.tries.map (·.facts) ∧ (b → Rest s' n' ∧ (∃ k, Grown k n0 n') ∧
    (n'.calls < bound s' ∨ n'.calls ≤ bound s' ∧ s'.wants = [] ∧ s'.check = s0.check) ∧
    (s'.wants = [] → s'.check = s0.check → n' = n0) ∧
    (s'.stage = .low ∨ s'.stage = .band ∨ s'.stage = .release → 
      ((∃ k, s0.stage = .check k) ∨ s0.stage = .mark 1 ∧ s0.single) ∧ ¬ Waits s0 n0 ∨ n'.refused ∧ s'.check ≠ s0.check))

/-- A new check 1 and the step after it. -/
theorem fresh_check (B : Begins E) {e} (h : Inv s n st (level 7 e)) (off : n.sealing = false) (he : e + 1 ≤ s.done) (w : s.wants = []) (hd : Doubts s)
    (sp : s.spend.length ≤ 16) (hc : n.calls + 1400 < 2 ^ 16) {β} {f : Bool → Grows β} {Q}
    (no : Runs E s n (f false) Q) (yes : ∀ s1 n1, (∀ Q', (∀ s2 n2, Akin s s2 → Rest s2 n2 → s2.begun = s.begun + 1 → s2.check ≠ s.check →
      (s2.stage = .check 1 ∧ n2 = n1 ∨ n2.refused ∧ Grown 330 n1 n2 ∧ 1 ≤ s2.stage.phase ∧ s2.stage.rank = 7) → Q' () s2 n2) → Runs E s1 n1 (after 1) Q') → Grown 19 n n1 → Runs E s1 n1 (f true) Q) :
    Runs E s n (begin >>= f) Q := by
  refine (begin_runs B (h.restage (st' := .check 1) w) (by simp) (by omega)).bind ?_
  rintro b s1 n1 (⟨rfl, rfl, rfl⟩ | ⟨rfl, i, g, ne, wt, al, p, c, a, rfl⟩)
  · exact no
  · have := g.calls
    refine yes _ _ (fun Q' k => (after_runs B i (g.seals.2.1.trans off) he w (k := 1) (by omega) (by simp) (by simp) al hd sp (by omega)).mono ?_) g
    rintro _ s2 n2 ⟨x1, x2, x3, x4, x5⟩
    exact k s2 n2 ⟨x1.1, x1.2, x1.3⟩ x2 x3 (x4 ▸ ne) (x5.imp (fun x => ⟨x.1, x.2.2⟩) fun x =>
      ⟨x.2.2.1.refused (wt.resolve_left x.1), x.2.2.1, x.2.2.2⟩)

theorem counted_runs (B : Begins E) {e} (h : Inv s n st (level 7 e)) (off : n.sealing = false) (he : e + 1 ≤ s.done) (w : s.wants = []) {k} (hk : k = 2 ∨ k = 3)
    (b0 : 0 < s.begun) (al : s.tries[s.current]!.alive) (hd : Doubts s) (sp : s.spend = []) (goes : Prop)
    (hc : n.calls ≤ 28000 + 350 * (6 * s.begun + 2 * k - 3)) : Runs E s n (counted goes k) (Out s n) := by
  have z := h.sizes
  unfold Script.counted
  refine Runs.ite (fun _ => (checks_runs B h (by omega) (by omega)).bind ?_) fun _ => ?_
  · rintro _ _ n1 ⟨i, g, ne, wt, p, c, rfl⟩
    have := g.calls
    refine (after_runs B i (g.seals.2.1.trans off) he w (by omega) b0 (by simp) al hd (by simp [sp]) (by omega)).bind ?_
    rintro _ s2 n2 ⟨x1, x2, x3, x4, ⟨x5, _, rfl⟩ | ⟨x5, x6, g2, ph, rk⟩⟩
    · refine Runs.pure ⟨x1.fixed, x1.facts, fun _ => ⟨x2, ⟨_, g⟩, .inl ?_, fun _ c => (ne (x4 ▸ c)).elim, by simp [x5]⟩⟩
      simp only [bound, x5, x3, Stage.rank, Stage.phase]; omega
    · refine Runs.pure ⟨x1.fixed, x1.facts, fun _ => ⟨x2, ⟨_, g.trans g2⟩, .inl ?_, fun c => (x6 c).elim,
        fun _ => .inr ⟨g2.refused (wt.resolve_left x5), x4 ▸ ne⟩⟩⟩
      have := g2.calls
      simp only [bound, rk, x3]; omega
  · refine Runs.get (Runs.attempt z.2.2.2.2.2 ?_)
    obtain ⟨i, a⟩ := h.setTry (t := { s.tries[s.current]! with alive := false }) z.2.2.2.2.2 (by simp) (h.tries _ z.2.2.2.2.2).2.1
      (fun _ => id) (by simp)
    refine Runs.bind (P := fun _ t m => t = { s with tries := s.tries.set s.current { s.tries[s.current]! with alive := false } } ∧ m = n)
      (Runs.modify rfl ⟨rfl, rfl⟩) ?_
    rintro _ _ n9 ⟨rfl, en⟩
    subst n9
    refine fresh_check B i off he w hd (by simp [sp]) (by omega) (Runs.pure ⟨a.fixed, a.facts, by simp⟩) fun s1 n1 k g => ?_
    have := g.calls
    refine Runs.bind (k (fun _ s2 n2 => Out s _ true s2 n2) fun s2 n2 x1 x2 x4 x5 x3 => ⟨(a.trans x1).fixed, (a.trans x1).facts, fun _ => ?_⟩)
      fun _ _ _ => Runs.pure
    rcases x3 with ⟨x3, rfl⟩ | ⟨rf, g2, ph, rk⟩
    · refine ⟨x2, ⟨_, g⟩, .inl ?_, fun _ c => (x5 c).elim, by simp [x3]⟩
      simp only [bound, x3, x4, Stage.rank, Stage.phase]; omega
    · refine ⟨x2, ⟨_, g.trans g2⟩, .inl ?_, fun _ c => (x5 c).elim, fun _ => .inr ⟨rf, x5⟩⟩
      have := g2.calls
      simp only [bound, rk, x4]; omega

end Refine.Yedoma.Sign
