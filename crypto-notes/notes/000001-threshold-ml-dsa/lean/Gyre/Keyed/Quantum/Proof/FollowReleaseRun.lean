import Gyre.Keyed.Quantum.Proof.FollowTake
/-! # The move release of Follows -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π} {bk : Book p.N π}

theorem drive_release (keys : Public p.N π) (n) (s : State p π) : drive enc mat Γ H E keys (.release n) s =
    match s.record, s.procs[n]? with
    | some c, some x => x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E c n x b (.release n) s
    | _, _ => pure ({}, s) := by
  cases hr : s.record <;> cases hp : s.procs[n]? <;> simp only [drive, Move.proc, hr, hp] <;> rfl
theorem gives_release_idle (keys : Public p.N π) {n} {s : State p π} (h : ∀ c x b V, s.record = some c → s.procs[n]? = some x → x.batch = some b →
    x.halted = false → x.seen = some V → (∃ v note k, (place Γ H E x).1 = .show v note k) ∨ (∃ v k, (place Γ H E x).1 = .tell v k) → False) :
    Gives T z ν inlaid m bk (drive enc mat Γ H E keys (.release n) s) ({}, s) ∅ := by
  rw [drive_release]
  split
  · rename_i c x hr hp
    cases hb : x.batch with
    | none => exact .pure _
    | some b =>
      dsimp only [Option.elim]
      cases hh : x.halted with
      | true => simp only [step, hh]; exact .pure _
      | false =>
        cases hs : x.seen with
        | none => simp only [step, hh, hs]; exact .pure _
        | some V =>
          simp only [step, hh, hs]
          refine .next (gives_sharing _ _ _ _ _) ?_
          split
          · exact (h c x b V hr hp hb hh hs (.inl ⟨_, _, _, ‹_›⟩)).elim
          · exact (h c x b V hr hp hb hh hs (.inr ⟨_, _, ‹_›⟩)).elim
          · exact .done rfl (by simp)
  · exact .pure _
/-- The list of first openings after a release. -/
def firsts (s : State p π) (x : Proc p π) (b : Batch p π) (V : Seen p) (k : ℕ) : List (Typed.Job × Digest × Digest × ℕ) :=
  if (place Γ H E x).2 ∧ ¬ ∃ k, (x.job, b.sid, V.V, k) ∈ s.first then (x.job, b.sid, V.V, k) :: s.first else s.first
def lfirsts (s : Late.State (kinds p π)) (y : Late.Proc (kinds p π)) (sid : Digest) (V : Late.Seen (kinds p π)) (k : ℕ) :=
  if (Late.place Γ H E s y).2 ∧ ¬ ∃ k, (y.job, sid, V.V, k) ∈ s.first then (y.job, sid, V.V, k) :: s.first else s.first
def saying (x : Proc p π) (d : Digest) : Proc p π := { x with said := d :: x.said }
def lsaying (T : Table p π) (y : Late.Proc (kinds p π)) (V : Late.Seen (kinds p π)) (v : List Fq) : Late.Proc (kinds p π) :=
  { y with said := (.shares V.V (T.hash (.body v)), V.rest) :: y.said }
variable (keys : Public p.N π) {n : ℕ} {s : State p π} {c : Record p π} {x : Proc p π} {b : Batch p π} {V : Seen p}
theorem gives_release_show (hr : s.record = some c) (hp : s.procs[n]? = some x) (hb : x.batch = some b) (hh : x.halted = false) (hs : x.seen = some V)
    {v note k} (hk : (place Γ H E x).1 = .show v note k) : Gives T z ν inlaid m bk (drive enc mat Γ H E keys (.release n) s)
      ({ values := v, tags := tagsV T z ν inlaid m x b.sid (T.hash (shareNode Γ H E T x b V v)) }, { s with
        procs := s.procs.set n (saying x (T.hash (shareNode Γ H E T x b V v))), first := firsts Γ H E s x b V note.length })
      {.body v, shareNode Γ H E T x b V v} := by
  rw [drive_release]; simp only [hr, hp, hb, Option.elim, step, hh, hs, hk]
  refine .next (gives_sharing _ _ _ _ _) (.next (gives_tagsOn _ _ _) (.done ?_ fun y ⟨⟨a, b⟩, _⟩ => b a))
  obtain ⟨⟩ := x; simp only at hh hs hb; subst hh hs hb
  obtain ⟨⟩ := s; simp only at hr; subst hr
  unfold firsts
  refine Prod.ext rfl ?_
  dsimp only
  exact (apply_ite (fun f => State.mk _ _ _ _ f _ _) _ _ _).symm
theorem gives_release_tell (hr : s.record = some c) (hp : s.procs[n]? = some x) (hb : x.batch = some b) (hh : x.halted = false) (hs : x.seen = some V)
    {v k} (hk : (place Γ H E x).1 = .tell v k) : Gives T z ν inlaid m bk (drive enc mat Γ H E keys (.release n) s)
      ({ values := v }, { s with
        procs := s.procs.set n (went T (saying x (T.hash (shareNode Γ H E T x b V v))) V .told), first := firsts Γ H E s x b V 0 })
      {.body v, shareNode Γ H E T x b V v} := by
  rw [drive_release]; simp only [hr, hp, hb, Option.elim, step, hh, hs, hk]
  refine .next (gives_sharing _ _ _ _ _) (.next ((Gives.hash _).map _) (.done ?_ fun y ⟨⟨a, b⟩, _⟩ => b a))
  obtain ⟨⟩ := x; simp only at hh hs hb; subst hh hs hb
  obtain ⟨⟩ := s; simp only at hr; subst hr
  unfold firsts
  refine Prod.ext rfl ?_
  dsimp only
  exact (apply_ite (fun f => State.mk _ _ _ _ f _ _) _ _ _).symm
variable (ω : Late.Draws (kinds p π)) {t : Late.State (kinds p π)} {y : Late.Proc (kinds p π)} {sid : Digest} {M : Late.Hellos (kinds p π)}
  {W : Late.Seen (kinds p π)}
theorem act_hook (v : List Fq) : LQuiet T mat ((pure (v, ()) : Prog Empty (fun _ => Unit) _).via fun a =>
    call (R := Two (fun _ => Unit) (Two (fun _ => (kinds p π).Digest) Late.In.Out)) (.inl a)) (v, ()) := .pure _
theorem lq_release_show (hy : t.procs[n]? = some y) (hb : y.batch = some (sid, M)) (hh : y.halted = false) (hs : y.seen = some W)
    {v note k} (hk : (Late.place Γ H E t y).1 = .show v note k) : LQuiet T mat (Late.drive (format mat) Γ H E plainHook ω (.release n) t ())
      (v, { t with procs := t.procs.set n (lsaying T y W v), first := lfirsts Γ H E t y sid W note.length }, ()) := by
  simp only [Late.drive, Late.Move.proc, hy, hb, Option.elim]
  simp only [Late.step, hh, hs, hk]
  refine .bind (act_hook mat v) (.bind (.hash _) ?_)
  simp only [Bool.false_eq_true, if_false]
  refine .bind (.pure _) ((LQuiet.pure _).congr ?_)
  obtain ⟨⟨⟩, _, _⟩ := y; simp only at hh hs; subst hh hs
  unfold lfirsts; split <;> rfl
theorem lq_release_tell (hy : t.procs[n]? = some y) (hb : y.batch = some (sid, M)) (hh : y.halted = false) (hs : y.seen = some W)
    {v k} (hk : (Late.place Γ H E t y).1 = .tell v k) : LQuiet T mat (Late.drive (format mat) Γ H E plainHook ω (.release n) t ())
      (v, { t with procs := t.procs.set n (lwent T (lsaying T y W v) W .told), first := lfirsts Γ H E t y sid W 0 }, ()) := by
  simp only [Late.drive, Late.Move.proc, hy, hb, Option.elim]
  simp only [Late.step, hh, hs, hk]
  refine .bind (act_hook mat v) (.bind (.hash _) ?_)
  simp only [if_true]
  refine .bind ((LQuiet.hash _).map _) ((LQuiet.pure _).congr ?_)
  obtain ⟨⟨⟩, _, _⟩ := y; simp only at hh hs; subst hh hs
  unfold lfirsts; split <;> rfl
/-- The simulator's release, once the late game has answered. -/
theorem sim_release {m : Mem p π} (hp : m.state.procs[n]? = some x) (hb : x.batch = some b) (hh : x.halted = false) (hs : x.seen = some V)
    (shows : Bool) (hk : if shows then ∃ v note k, (place Γ H E x).1 = .show v note k else ∃ v k, (place Γ H E x).1 = .tell v k)
    {v t' y₁} (q : LQuiet T mat (Late.drive (format mat) Γ H E plainHook ω (.release n) t ()) (v, t', ())) (hy : t'.procs[n]? = some y₁) :
    ∃ ll, sim T ω mat Γ H E (mimic z enc mat Γ H E (.release n) m) t = pure ((
      { values := v, tags := if shows then tagsV (cut T { t' with log := ll }) z 0 True m x b.sid
          (T.hash (shareNode Γ H E (cut T { t' with log := ll }) x b V v)) else fun _ => none },
      { m with state := { m.state with procs := m.state.procs.set n { x with
        said := T.hash (shareNode Γ H E (cut T { t' with log := ll }) x b V v) :: x.said
        seen := y₁.seen.map fun W => ⟨W.D, W.rest, W.V⟩ } } }), { t' with log := ll }) := by
  obtain ⟨ll, q⟩ := q t.log
  refine ⟨ll, ?_⟩
  cases shows
  · obtain ⟨w, k, hk⟩ := hk
    simp only [mimic, Move.proc, hp, hb, hh, hs, hk, if_true, Bool.false_eq_true, if_false]
    rw [sim_bind, sim_ideal, q, map_pure, pure_bind]
    refine (sim_gives T z ω mat Γ H E ((gives_sharing _ _ _ _ _).bind (f := fun y => (y, ·) <$> pure fun _ => none) ((Gives.pure _).map _)) _).trans ?_
    simp only [face, Late.Move.proc, hy]; rfl
  · obtain ⟨w, note, k, hk⟩ := hk
    simp only [mimic, Move.proc, hp, hb, hh, hs, hk, if_true]
    rw [sim_bind, sim_ideal, q, map_pure, pure_bind]
    refine (sim_gives T z ω mat Γ H E ((gives_sharing _ _ _ _ _).bind (f := fun y => (y, ·) <$> tagsOn x b.sid y) ((gives_tagsOn _ _ _).map _)) _).trans ?_
    simp only [face, Late.Move.proc, hy]; rfl
end Gyre.Keyed.Typed.Lifted
