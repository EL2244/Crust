import MoulinHelped.Sealed.OnBytes.Proof.CoreFrame
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}

/-- The process b after a step of a, with its new age, and the mark of the step. -/
def aged (a b : Proc G) : Proc G := { b with age := if b.depth = 0 then 0 else a.age + 1 }
def stamp (a b : Proc G) : Option (Task G × Dig × ℕ) := if b.depth = 0 then none else some (b.t, b.rid, a.age)
namespace Both
/-- The shares of a shadow. -/
abbrev shares (w : Both D) : Shares G := w.B.kept.map fun z => (z.1, z.2, 0)
/-- The desk d with process p set. -/
abbrev placed (d : Desk G V) (p : ℕ) (a : Proc G) : Desk G V := { d with procs := update d.procs p (some a) }
abbrev mendedDesk (w : Both D) (i : Party G) : Desk G V := { w.B.desk i with procs := fun q => ((w.B.desk i).procs q).map (w.B.mended i) }
/-- The books when truly starts. -/
abbrev booked (w : Both D) (i : Party G) (p : ℕ) (b : Proc G) : Books D := { w.B with desk := update w.B.desk i (placed (w.mendedDesk i) p b) }
theorem left_some {a x wd b s'} (hl : (w.S.desk i).procs p = some a)
    (L : lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed x) w.s = (some (wd, b), s')) :
    w.left i (.inr (.give p x)) = (((wd, stamp a b), placed (w.S.desk i) p (aged a b)), s') := by
  simp only [left, Desk.step, Desk.give, hl, runs_bind, lefts, L]; rfl
theorem left_none {a x s'} (hl : (w.S.desk i).procs p = some a)
    (L : lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed x) w.s = (none, s')) :
    w.left i (.inr (.give p x)) = (((.nothing, none), w.S.desk i), s') := by
  simp only [left, Desk.step, Desk.give, hl, runs_bind, lefts, L]; rfl
theorem _root_.MoulinHelped.Sealed.OnBytes.Core.acts_map {g : Fix G} (f : α → β) (q : Act D α) (b : Books D) (σ) :
    acts g (f <$> q) b σ = (acts g q b σ).map fun r => ((f r.1.1, r.1.2), r.2) := by
  have : (f <$> q).run b = (fun r => (f r.1, r.2)) <$> q.run b := StateT.run_map ..
  rw [acts, this, map_eq_pure_bind, rights_bind]; rfl
/-- A step that a process takes. -/
theorem steps_some {a a' x wd b s'} (h : w.Inv m) (hl : (w.S.desk i).procs p = some a) (hr : (w.B.desk i).procs p = some a')
    (L : lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed x) w.s = (some (wd, b), s')) {m'}
    (R : let e : Event (layered D) := .step i run (.inr (.give p x)) (wd, stamp a b) []; let a'' := w.B.mended i a'
      Apart s'.seen → Budget (w.S.log.add e) → ∃ wd' b' B z u fedX opened fedY told,
      rights w.g ((a''.take i D w.shares (w.S.desk i).armed x).via (w.B.mock i)) (w.z, w.u) = .pure (some (wd', b'), w.z, w.u) ∧
      stamp a'' b' = stamp a b ∧
      acts w.g (truly i a'' (aged a'' b') x wd') (w.booked i p (aged a'' b')) (w.z, w.u) = .pure ((wd, B), z, u) ∧
      Inv ⟨w.g, ⟨w.S.log.add e, w.S.recs, update w.S.desk i (placed (w.S.desk i) p (aged a b))⟩, s', { B with log := w.B.log.add e }, z, u, fedX, opened, fedY, told⟩ m') :
    w.Steps i run (.inr (.give p x)) m' := by
  have l := left_some hl L
  intro A bu
  simp only [seats, l] at A bu ⊢
  obtain ⟨wd', b', B, z, u, fedX, opened, fedY, told, r, st, T, I⟩ := R A bu
  refine ⟨B, z, u, fedX, opened, fedY, told, ?_, I⟩
  have r' : rights w.g (((w.mendedDesk i).step i D w.shares (.inr (.give p x))).via (w.B.mock i)) (w.z, w.u) =
      .pure (((wd', stamp a b), placed (w.mendedDesk i) p (aged (w.B.mended i a') b')), w.z, w.u) := by
    simp only [Desk.step, Desk.give, hr, Option.map_some, Common.via_bind, (h.static.armed i).1]
    rw [rights_then _ r, ← st, ← (h.static.armed i).1]; exact rights_pure ..
  unfold giving
  refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ r')).trans ((acts_then _ (acts_set ..)).trans ?_))
  simp only [hr, Option.map_some, update_self]
  exact (acts_then (fun y => pure (y, stamp a b)) T).trans (acts_pure ..)
/-- The books with another desk and log. -/
abbrev shell (b : Books D) (d : Party G → Desk G V) (l : Log (layered D)) : Books D := { b with desk := d, log := l }
/-- The same, for a run of truly that reads neither desks nor the log. -/
theorem steps_shell {a a' x wd b s'} (h : w.Inv m) (hl : (w.S.desk i).procs p = some a) (hr : (w.B.desk i).procs p = some a')
    (L : lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed x) w.s = (some (wd, b), s')) {m'}
    (R : let e : Event (layered D) := .step i run (.inr (.give p x)) (wd, stamp a b) []; let a'' := w.B.mended i a'
      Apart s'.seen → Budget (w.S.log.add e) → ∃ wd' b' B z u fedX opened fedY told,
      rights w.g ((a''.take i D w.shares (w.S.desk i).armed x).via (w.B.mock i)) (w.z, w.u) = .pure (some (wd', b'), w.z, w.u) ∧
      stamp a'' b' = stamp a b ∧
      (∀ d l, acts w.g (truly i a'' (aged a'' b') x wd') (shell w.B d l) (w.z, w.u) = .pure ((wd, shell B d l), z, u)) ∧
      Inv ⟨w.g, ⟨w.S.log.add e, w.S.recs, update w.S.desk i (placed (w.S.desk i) p (aged a b))⟩, s',
        shell B (w.booked i p (aged a'' b')).desk (w.B.log.add e), z, u, fedX, opened, fedY, told⟩ m') :
    w.Steps i run (.inr (.give p x)) m' := steps_some h hl hr L fun A bu =>
  let ⟨wd', b', B, z, u, f, o, f', o', r, st, T, I⟩ := R A bu; ⟨wd', b', _, z, u, f, o, f', o', r, st, T _ w.B.log, I⟩
/-- A step that a process takes, where the game may draw. -/
theorem steps_some' {a a' x wd b s'} (h : w.Inv m) (hl : (w.S.desk i).procs p = some a) (hr : (w.B.desk i).procs p = some a')
    (L : lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed x) w.s = (some (wd, b), s')) {m'}
    (R : let e : Event (layered D) := .step i run (.inr (.give p x)) (wd, stamp a b) []; let a'' := w.B.mended i a'
      Apart s'.seen → Budget (w.S.log.add e) → ∃ wd' b',
      rights w.g ((a''.take i D w.shares (w.S.desk i).armed x).via (w.B.mock i)) (w.z, w.u) = .pure (some (wd', b'), w.z, w.u) ∧
      stamp a'' b' = stamp a b ∧ ∀ r ∈ (acts w.g (truly i a'' (aged a'' b') x wd') (w.booked i p (aged a'' b')) (w.z, w.u)).support, r.1.1 = wd ∧
      ∃ fedX opened fedY told, Inv ⟨w.g, ⟨w.S.log.add e, w.S.recs, update w.S.desk i (placed (w.S.desk i) p (aged a b))⟩, s',
        { r.1.2 with log := w.B.log.add e }, r.2.1, r.2.2, fedX, opened, fedY, told⟩ m') :
    w.Steps' i run (.inr (.give p x)) m' := by
  have l := left_some hl L
  intro A bu
  simp only [seats, l] at A bu ⊢
  obtain ⟨wd', b', r, st, T⟩ := R A bu
  have r' : rights w.g (((w.mendedDesk i).step i D w.shares (.inr (.give p x))).via (w.B.mock i)) (w.z, w.u) =
      .pure (((wd', stamp a b), placed (w.mendedDesk i) p (aged (w.B.mended i a') b')), w.z, w.u) := by
    simp only [Desk.step, Desk.give, hr, Option.map_some, Common.via_bind, (h.static.armed i).1]
    rw [rights_then _ r, ← st, ← (h.static.armed i).1]; exact rights_pure ..
  have e : acts w.g (giving i (.inr (.give p x))) w.B (w.z, w.u) = (acts w.g (truly i (w.B.mended i a') (aged (w.B.mended i a') b') x wd')
      (w.booked i p (aged (w.B.mended i a') b')) (w.z, w.u)).map fun r => (((r.1.1, stamp a b), r.1.2), r.2) := by
    unfold giving
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ r')).trans ((acts_then _ (acts_set ..)).trans ?_))
    simp only [hr, Option.map_some, update_self]
    exact acts_map ..
  intro y my
  rw [e] at my
  obtain ⟨y₀, m₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 my
  obtain ⟨e₁, I⟩ := T y₀ m₀
  exact ⟨congrArg (·, _) e₁, I⟩
theorem ProcOk.grow (h : w.Inv m) {a a' new e} (ok : w.ProcOk i a a') (hi : i ∉ G.corrupt) (A : Apart (new ++ w.s.seen)) :
    (w.grown i p new e).ProcOk i a (w.B.mended i a') := (ok.mended w.B).ext A
/-- The line premise of seat, for a process that was on the desk. -/
theorem Inv.line_old (h : w.Inv m) {a new e} (hl : (w.S.desk i).procs p = some a) (A : Apart (new ++ w.s.seen)) :
    let w' := w.grown i p new e
    ∀ f v₀ t x th H b ts msg, w'.Began i f v₀ t x th H b ts msg → w'.Opened f v₀ i → w'.Line i x.rid → a.live → a.depth ≠ 0 →
      a.rid = x.rid → w'.opened (v₀, i) < a.age → a.th = th ∧ ready a.memory ∧ ∀ τ ∈ ts, Spent a τ := fun f v₀ t x th H b ts msg bg s l =>
  ((h.phases.opened i f v₀ t x th H b ts msg (h.began_old A s bg) s).2.2.2.2.2.2.2 (Line.ext l)).1 p a hl
/-- The record of a context, read on any account of its phase. -/
theorem Inv.told_line (h : w.Inv m) (A : Apart w.s.seen) {v v₀ t x th H b ts msg Y} (s : (w.B.spoke.lookup (v, i)).isSome)
    (bg : w.Began i true v₀ t x th H b ts msg) (sm : Summed w.s.seen v₀ v Y) : w.Aged i x.rid (w.told (v, i) + 1) ∧ (w.Line i x.rid →
      ∀ p c, (w.S.desk i).procs p = some c → c.live → c.depth ≠ 0 → c.rid = x.rid → w.told (v, i) < c.age → Beyond c v₀ Y.length) := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, Y₀, c, b₀, -, sm₀, -, -, -, -, -, -, -, -, -, -, -, ag, ln⟩ := h.pads.record v i f u
  obtain ⟨rfl, rfl⟩ := Summed.one A b₀.seen bg.seen sm₀ sm
  cases A.eq b₀.seen bg.seen
  obtain ⟨rfl, rfl, rfl⟩ := At.same A b₀.1 bg.1
  exact ⟨ag, fun l => (ln l).1⟩
theorem Inv.spoke_opened (h : w.Inv m) (A : Apart w.s.seen) {v v₀ th f ts msg Y} (s : (w.B.spoke.lookup (v, i)).isSome)
    (o : (.inl (.opening th f ts msg), v₀) ∈ w.s.seen) (sm : Summed w.s.seen v₀ v Y) : w.Opened true v₀ i := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, Y₀, c, b₀, op, sm₀, -⟩ := h.pads.record v i f u
  obtain ⟨rfl, -⟩ := Summed.one A b₀.seen o sm₀ sm
  exact op
/-- The second premise of seat, for a process that was on the desk. -/
theorem Inv.told_old (h : w.Inv m) {a new e} (hl : (w.S.desk i).procs p = some a) (A : Apart (new ++ w.s.seen)) :
    let w' := w.grown i p new e
    ∀ v v₀ t x th H b ts msg Y, (w'.B.spoke.lookup (v, i)).isSome → w'.Began i true v₀ t x th H b ts msg → Summed w'.s.seen v₀ v Y → w'.Line i x.rid →
      a.live → a.depth ≠ 0 → a.rid = x.rid → w'.told (v, i) < a.age → Beyond a v₀ Y.length := fun v v₀ t x th H b ts msg Y s bg sm l => by
  have A' : Apart w.s.seen := fun a u b u' => A a (List.mem_append_right _ u) b (List.mem_append_right _ u')
  have sm' := h.summed_old A bg.seen s sm
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, Y₀, c, b₀, -, sm₀, -⟩ := h.pads.record v i f u
  obtain ⟨rfl, -⟩ := Summed.one A (List.mem_append_right new b₀.seen) bg.seen (sm₀.grow (List.subset_append_right ..)) sm
  exact (h.told_line A' s (b₀.back A bg) sm').2 (Line.ext l) p a hl
theorem seated_grown {a new e b} : (w.grown i p new e).seated i p a b =
    ⟨w.g, ⟨w.S.log.add e, w.S.recs, update w.S.desk i (placed (w.S.desk i) p a)⟩, { w.s with seen := new ++ w.s.seen },
      { w.booked i p b with log := w.B.log.add e }, w.z, w.u, w.fedX, w.opened, w.fedY, w.told⟩ := by
  simp only [seated, grown, update_self, update_idem]
/-- An input that is refused on both sides. -/
theorem steps_none {x m'} (h : w.Inv m) (le : m' ≤ m) (hi : i ∉ G.corrupt)
    (no : ∀ a a', (w.S.desk i).procs p = some a → (w.B.desk i).procs p = some a' → w.ProcOk i a a' → ∃ new,
      lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed x) w.s = (none, { w.s with seen := new ++ w.s.seen }) ∧ True' w.g new ∧
      (Apart (new ++ w.s.seen) → rights w.g (((w.B.mended i a').take i D w.shares (w.S.desk i).armed x).via (w.B.mock i)) (w.z, w.u) = .pure (none, w.z, w.u))) :
    w.Steps i run (.inr (.give p x)) m' := by
  rcases h.procs i hi p with ⟨hl, hr⟩ | ⟨a, a', hl, hr, ok⟩
  · have l : w.left i (.inr (.give p x)) = (((.nothing, none), w.S.desk i), w.s) := by simp only [left, Desk.step, Desk.give, hl]; rfl
    intro A bu
    simp only [seats, l] at A bu ⊢
    refine ⟨{ w.B with desk := update w.B.desk i (w.mendedDesk i) }, w.z, w.u, w.fedX, w.opened, w.fedY, w.told, ?_, ?_⟩
    · have r' : rights w.g (((w.mendedDesk i).step i D w.shares (.inr (.give p x))).via (w.B.mock i)) (w.z, w.u) =
          .pure (((.nothing, none), w.mendedDesk i), w.z, w.u) := by simp only [Desk.step, Desk.give, hr, Option.map_none]; exact rights_pure ..
      unfold giving
      refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ r')).trans ((acts_then _ (acts_set ..)).trans ?_))
      simp only [hr, Option.map_none]; exact acts_pure ..
    · have := (h.mono le).grow (i := i) (p := p) (run := run) (new := []) (x := .inr (.give p x)) (y := (.nothing, none)) nofun A
      have e₁ : update (w.S.desk i).procs p none = (w.S.desk i).procs := by rw [← hl, update_eq_self]
      have e₂ : update (fun q => ((w.B.desk i).procs q).map (w.B.mended i)) p none = fun q => ((w.B.desk i).procs q).map (w.B.mended i) := by
        funext q; by_cases c : q = p
        · subst c; simp [hr]
        · simp [c]
      simp only [grown, e₁, e₂, List.nil_append] at this
      exact this
  obtain ⟨new, L, tr, R⟩ := no a a' hl hr ok
  have l := left_none hl L
  intro A bu
  simp only [seats, l] at A bu ⊢
  refine ⟨{ w.B with desk := update w.B.desk i (w.mendedDesk i) }, w.z, w.u, w.fedX, w.opened, w.fedY, w.told, ?_, ?_⟩
  · have r' : rights w.g (((w.mendedDesk i).step i D w.shares (.inr (.give p x))).via (w.B.mock i)) (w.z, w.u) =
        .pure (((.nothing, none), w.mendedDesk i), w.z, w.u) := by
      simp only [Desk.step, Desk.give, hr, Option.map_some, Common.via_bind, (h.static.armed i).1]
      rw [rights_then _ (R A)]; exact rights_pure ..
    unfold giving
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ r')).trans ((acts_then _ (acts_set ..)).trans ?_))
    simp only [hr, Option.map_some]
    cases x <;> exact (acts_then _ (acts_pure ..)).trans (acts_pure ..)
  · have h' := h.mono le
    have := (h'.grow (i := i) (p := p) (run := run) (x := .inr (.give p x)) (y := (.nothing, none)) tr A).seat (p := p) hi (ok.grow h' hi A) (h'.line_old hl A) (h'.told_old hl A)
    rw [seated_grown] at this
    have e₁ : placed (w.S.desk i) p a = w.S.desk i := by simp only [placed, ← hl, update_eq_self]
    have e₂ : placed (w.mendedDesk i) p (w.B.mended i a') = w.mendedDesk i := by
      have : update (w.mendedDesk i).procs p (some (w.B.mended i a')) = (w.mendedDesk i).procs := by
        rw [show some (w.B.mended i a') = (w.mendedDesk i).procs p by simp [hr], update_eq_self]
      simp only [placed, this]
    simp only [booked, e₁, e₂] at this
    exact this
end Both
end MoulinHelped.Sealed.OnBytes.Core
