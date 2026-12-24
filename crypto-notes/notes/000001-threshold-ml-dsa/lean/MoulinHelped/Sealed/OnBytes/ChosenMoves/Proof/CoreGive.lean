import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFrame
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (lockAt answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}

/-- The seat b after a step of a, with its new age, and what the step says. -/
def aged (a b : Seat G) : Seat G := { b with proc.age := if b.proc.depth = 0 then 0 else a.proc.age + 1 }
def stamp (a b : Seat G) : Option (Task G × Dig × ℕ) := if b.proc.depth = 0 then none else some (b.proc.t, b.proc.rid, a.proc.age)
def nameOf (i : Party G) (b : Seat G) (y : Option (Record G)) : Bytes × Bytes := (y.elim [] fun _ => List.ofFn b.proc.th, y.elim [] fun _ => listing b.proc.t b.about i)
abbrev spoke' (i : Party G) (wd : Word G) (a b : Seat G) (y : Option (Record G)) : Said G := { word := wd, mark := stamp a b, stored := y.map (·.1), name := (nameOf i b y).1, about := (nameOf i b y).2 }
/-- The share y under the hash on which b stands. -/
abbrev titled (b : Seat G) (y : Option (Record G)) : Option (Bytes × Record G) := y.map (List.ofFn b.proc.th, ·)
/-- The task and the nonces that a shadow is given. -/
def told' (a : Seat G) : Given G → (Task G × List Bytes) × (Party G → Dig) | .greet nonces .. => ((bare a.proc.t, a.proc.parts), nonces) | _ => ((.keygen 0, []), 0)
/-- The answers to the shadow a on the input x. -/
abbrev mockFor (b : Books W) (i : Party G) (a : Seat G) (x : Given G) : (y : Wish G) → Deeds G y.Ans := b.mock i (told' a x).1 (told' a x).2
namespace Both
/-- The books when truly starts. -/
abbrev booked (w : Both W) (i : Party G) (p : ℕ) (b : Seat G) (y : Option (Bytes × Record G) := none) : Books W :=
  { w.B with desk := update w.B.desk i (placed (w.mendedDesk i) p (some b) y) }
theorem left_some {a x wd b y s'} (hl : (w.S.desk i).procs p = some a) (L : lefts w.g i (a.take i W (w.S.desk i).armed x) w.s = (some (wd, b, y), s')) :
    w.left i (.inr (.give p x)) = ((spoke' i wd a b y, placed (w.S.desk i) p (some (aged a b)) (titled b y)), s') := by
  simp only [left, Desk.step, Desk.give, hl, runs_bind, lefts, L]; rfl
theorem left_none {a x s'} (hl : (w.S.desk i).procs p = some a) (L : lefts w.g i (a.take i W (w.S.desk i).armed x) w.s = (none, s')) :
    w.left i (.inr (.give p x)) = (({}, w.S.desk i), s') := by
  simp only [left, Desk.step, Desk.give, hl, runs_bind, lefts, L]; rfl
theorem acts_give {x a' y d} (hr : (w.B.desk i).procs p = some a')
    (r : rights w.g (((w.mendedDesk i).step i W (.inr (.give p x))).via (mockFor w.B i (w.B.mended i a') x)) w.σ = .pure ((y, d), w.σ)) :
    acts w.g (giving i (.inr (.give p x))) w.B w.σ = acts w.g (match d.procs p with
      | some c => (fun wd => { y with word := wd }) <$> truly i (w.B.mended i a') c y.stored x y.word
      | none => pure y) { w.B with desk := update w.B.desk i d } w.σ := by
  unfold giving
  refine (acts_then _ (acts_get ..)).trans ?_
  refine (acts_then (a := (y, d)) (b' := w.B) (σ' := w.σ) _ (acts_lift _ ?_)).trans ?_
  swap; refine (acts_then _ (acts_set ..)).trans ?_; swap
  · rw [← r]; cases x <;> simp only [hr, Option.map_some, Option.elim_some, mockFor, told']
  · simp only [hr, Option.map_some]; cases d.procs p <;> rfl
/-- A step that a process takes. -/
theorem steps_some {a a' x wd b y s'} (h : w.Inv m) (hl : (w.S.desk i).procs p = some a) (hr : (w.B.desk i).procs p = some a')
    (L : lefts w.g i (a.take i W (w.S.desk i).armed x) w.s = (some (wd, b, y), s')) {m'}
    (R : let e : Event (layered W) := .step i run (.inr (.give p x)) (spoke' i wd a b y) []; let a'' := w.B.mended i a'
      s'.Good → Budget (w.S.log.add e) → Caps (w.S.log.add e) → ∃ wd' b' y' B d z u used fedX opened fedY told,
      rights w.g ((a''.take i W (w.S.desk i).armed x).via (mockFor w.B i a'' x)) w.σ = .pure (some (wd', b', y'), w.σ) ∧
      stamp a'' b' = stamp a b ∧ (y'.map (·.1) = y.map (·.1) ∧ nameOf i b' y' = nameOf i b y) ∧
      acts w.g (truly i a'' (aged a'' b') (y.map (·.1)) x wd') (w.booked i p (aged a'' b') (titled b' y')) w.σ = .pure ((wd, B), d, z, u, used) ∧
      Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (placed (w.S.desk i) p (some (aged a b)) (titled b y))⟩, s', { B with log := w.B.log.add e }, d, z, u, used, fedX, opened, fedY, told⟩ m') :
    w.Steps i run (.inr (.give p x)) m' := by
  have l := left_some hl L
  intro A bu cp
  simp only [seats, l] at A bu cp ⊢
  obtain ⟨wd', b', y', B, d, z, u, used, fedX, opened, fedY, told, r, st, ey, T, I⟩ := R A bu cp
  refine ⟨B, d, z, u, used, fedX, opened, fedY, told, ?_, I⟩
  have r' : rights w.g (((w.mendedDesk i).step i W (.inr (.give p x))).via (mockFor w.B i (w.B.mended i a') x)) w.σ =
      .pure ((spoke' i wd' (w.B.mended i a') b' y', placed (w.mendedDesk i) p (some (aged (w.B.mended i a') b')) (titled b' y')), w.σ) := by
    simp only [Desk.step, Desk.give, hr, Option.map_some, Common.via_bind, (h.static.armed i).1]
    rw [rights_then _ r, ← (h.static.armed i).1]; exact rights_pure ..
  rw [acts_give hr r']
  simp only [update_self, spoke', st, ey.1, ey.2]
  exact (acts_then (fun v => pure ({ word := v, mark := stamp a b, stored := y.map (·.1), name := (nameOf i b y).1, about := (nameOf i b y).2 } : Said G)) T).trans (acts_pure ..)
/-- The books with another desk and log. -/
abbrev shell (b : Books W) (d : Party G → Desk G) (l : Log (layered W)) : Books W := { b with desk := d, log := l }
/-- The same, for a run of truly that reads neither desks nor the log. -/
theorem steps_shell {a a' x wd b y s'} (h : w.Inv m) (hl : (w.S.desk i).procs p = some a) (hr : (w.B.desk i).procs p = some a')
    (L : lefts w.g i (a.take i W (w.S.desk i).armed x) w.s = (some (wd, b, y), s')) {m'}
    (R : let e : Event (layered W) := .step i run (.inr (.give p x)) (spoke' i wd a b y) []; let a'' := w.B.mended i a'
      s'.Good → Budget (w.S.log.add e) → Caps (w.S.log.add e) → ∃ wd' b' y' B d z u used fedX opened fedY told,
      rights w.g ((a''.take i W (w.S.desk i).armed x).via (mockFor w.B i a'' x)) w.σ = .pure (some (wd', b', y'), w.σ) ∧
      stamp a'' b' = stamp a b ∧ (y'.map (·.1) = y.map (·.1) ∧ nameOf i b' y' = nameOf i b y) ∧
      (∀ k l, acts w.g (truly i a'' (aged a'' b') (y.map (·.1)) x wd') (shell w.B k l) w.σ = .pure ((wd, shell B k l), d, z, u, used)) ∧
      Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (placed (w.S.desk i) p (some (aged a b)) (titled b y))⟩, s',
        shell B (w.booked i p (aged a'' b') (titled b' y')).desk (w.B.log.add e), d, z, u, used, fedX, opened, fedY, told⟩ m') :
    w.Steps i run (.inr (.give p x)) m' := steps_some h hl hr L fun A bu cp =>
  let ⟨wd', b', y', B, d, z, u, us, f, o, f', o', r, st, ey, T, I⟩ := R A bu cp; ⟨wd', b', y', _, d, z, u, us, f, o, f', o', r, st, ey, T _ w.B.log, I⟩
theorem _root_.MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.acts_map {g : Fix G} (f : α → β) (q : Act W α) (b : Books W) (σ) :
    acts g (f <$> q) b σ = (acts g q b σ).map fun r => ((f r.1.1, r.1.2), r.2) := by
  have : (f <$> q).run b = (fun r => (f r.1, r.2)) <$> q.run b := StateT.run_map ..
  rw [acts, this, map_eq_pure_bind, rights_bind]
  exact congrArg _ (funext fun _ => rights_pure ..)
/-- A step that a process takes, where the game may draw. -/
theorem steps_some' {a a' x wd b y s'} (h : w.Inv m) (hl : (w.S.desk i).procs p = some a) (hr : (w.B.desk i).procs p = some a')
    (L : lefts w.g i (a.take i W (w.S.desk i).armed x) w.s = (some (wd, b, y), s')) {m'}
    (R : let e : Event (layered W) := .step i run (.inr (.give p x)) (spoke' i wd a b y) []; let a'' := w.B.mended i a'
      s'.Good → Budget (w.S.log.add e) → Caps (w.S.log.add e) → ∃ wd' b' y',
      rights w.g ((a''.take i W (w.S.desk i).armed x).via (mockFor w.B i a'' x)) w.σ = .pure (some (wd', b', y'), w.σ) ∧
      stamp a'' b' = stamp a b ∧ (y'.map (·.1) = y.map (·.1) ∧ nameOf i b' y' = nameOf i b y) ∧
      ∀ r ∈ (acts w.g (truly i a'' (aged a'' b') (y.map (·.1)) x wd') (w.booked i p (aged a'' b') (titled b' y')) w.σ).support, r.1.1 = wd ∧ ∃ fedX opened fedY told,
      Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (placed (w.S.desk i) p (some (aged a b)) (titled b y))⟩, s', { r.1.2 with log := w.B.log.add e },
        r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, fedX, opened, fedY, told⟩ m') :
    w.Steps' i run (.inr (.give p x)) m' := by
  have l := left_some hl L
  intro A bu cp
  simp only [seats, l] at A bu cp ⊢
  obtain ⟨wd', b', y', r, st, ey, T⟩ := R A bu cp
  have r' : rights w.g (((w.mendedDesk i).step i W (.inr (.give p x))).via (mockFor w.B i (w.B.mended i a') x)) w.σ =
      .pure ((spoke' i wd' (w.B.mended i a') b' y', placed (w.mendedDesk i) p (some (aged (w.B.mended i a') b')) (titled b' y')), w.σ) := by
    simp only [Desk.step, Desk.give, hr, Option.map_some, Common.via_bind, (h.static.armed i).1]
    rw [rights_then _ r, ← (h.static.armed i).1]; exact rights_pure ..
  rw [acts_give hr r']
  simp only [update_self, spoke', st, ey.1, ey.2]
  rw [acts_map]
  intro z mz
  obtain ⟨z₀, m₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 mz
  obtain ⟨e₁, I⟩ := T z₀ m₀
  exact ⟨by rw [e₁], I⟩
theorem seated_grown (h : w.S.log = w.B.log) {a b N e y y'} : (w.grown i p N e y y').seated i p a b =
    ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (placed (w.S.desk i) p (some a) y)⟩, noted w.s N,
      { w.booked i p b y' with log := w.B.log.add e }, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told⟩ := by
  simp only [seated, grown, ext, update_self, update_idem, h]
/-- The logs grow by hashes and the shadows of i take the open messages. All processes stay. -/
theorem Inv.keep (h : w.Inv m) {new x} {y : Said G} (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inr (.inl c)), v) ∉ new)
    (n : y.stored = none) : let e : Event (layered W) := .step i run x y []
    Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (w.S.desk i)⟩, { w.s with seen := new ++ w.s.seen },
      { w.B with desk := update w.B.desk i (w.mendedDesk i), log := w.B.log.add e }, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told⟩ m := by
  have V := h.wider (dS := update w.S.desk i (w.S.desk i)) A tr (later_step (i := i) (run := run) w.S.log x y []) fun j => by rw [update_eq_self]
  have := h.desks (d' := w.mendedDesk i) (dr := w.B.drawn) V (h.names_hashed V no) (h.stores_ext V (recs_same _ rfl) (recs_same _ rfl) (stored_step n))
    ⟨(h.static.armed i).1, fun r u => ((h.static.armed i).2 r u).ext V⟩ fun q => .inr ⟨q, rfl, rfl⟩
  rw [← h.static.log]; exact this
/-- An input that is refused on both sides. -/
theorem steps_none {x m'} (h : w.Inv m) (le : m' ≤ m) (hi : i ∉ G.corrupt)
    (no : ∀ a a', (w.S.desk i).procs p = some a → (w.B.desk i).procs p = some a' → w.ProcOk i a a' → ∃ new,
      lefts w.g i (a.take i W (w.S.desk i).armed x) w.s = (none, { w.s with seen := new ++ w.s.seen }) ∧ True' w.g new [] ∧ (∀ c v, (.inr (.inr (.inl c)), v) ∉ new) ∧
      (Seen.Apart (new ++ w.s.seen) → let a'' := w.B.mended i a'
        rights w.g ((a''.take i W (w.S.desk i).armed x).via (mockFor w.B i a'' x)) w.σ = .pure (none, w.σ))) :
    w.Steps i run (.inr (.give p x)) m' := by
  rcases h.procs i hi p with ⟨hl, hr⟩ | ⟨a, a', hl, hr, ok⟩
  · have l : w.left i (.inr (.give p x)) = (({}, w.S.desk i), w.s) := by simp only [left, Desk.step, Desk.give, hl]; rfl
    intro A bu cp
    simp only [seats, l] at A bu cp ⊢
    refine ⟨{ w.B with desk := update w.B.desk i (w.mendedDesk i) }, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told, ?_,
      (h.mono le).keep (new := []) A.1 ⟨nofun, nofun⟩ nofun rfl⟩
    unfold giving
    refine (acts_then _ (acts_get ..)).trans ?_
    refine (acts_then (a := ({}, w.mendedDesk i)) (b' := w.B) (σ' := w.σ) _ (acts_lift _ ?_)).trans ?_
    swap; refine (acts_then _ (acts_set ..)).trans ?_; swap
    · simp only [Desk.step, Desk.give, hr, Option.map_none]; exact rights_pure ..
    · simp only [hr, Option.map_none]; exact acts_pure ..
  obtain ⟨new, L, tr, nc, R⟩ := no a a' hl hr ok
  have l := left_none hl L
  intro A bu cp
  simp only [seats, l] at A bu cp ⊢
  refine ⟨{ w.B with desk := update w.B.desk i (w.mendedDesk i) }, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told, ?_, (h.mono le).keep A.1 tr nc rfl⟩
  have r' : rights w.g (((w.mendedDesk i).step i W (.inr (.give p x))).via (mockFor w.B i (w.B.mended i a') x)) w.σ = .pure (({}, w.mendedDesk i), w.σ) := by
    simp only [Desk.step, Desk.give, hr, Option.map_some, Common.via_bind, (h.static.armed i).1]
    rw [rights_then _ (R A.1)]; exact rights_pure ..
  rw [acts_give hr r']
  simp only [hr, Option.map_some]
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> exact (acts_then _ (acts_pure ..)).trans (acts_pure ..)
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
