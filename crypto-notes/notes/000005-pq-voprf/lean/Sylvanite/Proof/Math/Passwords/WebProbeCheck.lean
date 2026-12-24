import Sylvanite.Proof.Math.Passwords.WebProbeLocal
/-! A check with a given handle. -/
namespace Sylvanite.Pw.Probe
open Final Harden Web Account
open Sylvanite.Comp hiding pure
variable {K St SK τ α β : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)} (shape : Bytes → Option Shape) (w : Web K)

theorem ready_form (d : Desk) : ∃ e l x, ∀ K St SK r, (ready : Act K St SK Unit).run { d with records := r } =
    pure (e, { d with records := r, ledger := l, written := x }) := by
  obtain ⟨rate, now, _ | ⟨_ | x, l⟩, _, _, _, _, wr, _⟩ := d
  · exact ⟨_, _, _, fun _ _ _ _ => rfl⟩
  · exact ⟨_, _, _, fun _ _ _ _ => rfl⟩
  refine ⟨l.head?.join.elim (.error none) fun _ => ((charge (rate, rate) (x, x) 1 now).mapError some).map fun _ => (),
    l.tail, wr ++ [x], fun _ _ _ _ => ?_⟩
  unfold ready
  rw [act_bind]; simp only [Web.read, ExceptT.run, pure_bind, List.head?_cons, Option.join_some, Option.elim]
  refine (act_bind ..).trans ?_
  simp only [charged, ExceptT.run, pure_bind]
  refine (act_bind ..).trans ?_
  simp only [write, ExceptT.run, pure_bind, List.tail_cons]
  cases l.head?.join
  · rfl
  cases charge (rate, rate) (x, x) 1 now <;> rfl

/-- The check against the record `r`. -/
def against (a pw : Bytes) (r : Record) : Party K St SK (Bytes × Waiting St × Bool) := do
  let (msg, p) ← start shape w a (← input pw) r 1
  pure (msg, p, r.kref ≠ w.key.1 ∨ r.stretch ≠ w.stretch)
def verifyAt (x a pw : Bytes) (record : Option Bytes) : Party K St SK (Bytes × Waiting St × Bool) :=
  record.elim (pure (w.blank x)) (fun b => lift (Record.read.all b)) >>= against shape w a pw

def found (a : Bytes) (g : Luck) (r : Bytes → Option Bytes) : Except Why (Option Bytes) := match g with
  | .works => .ok (r a)
  | .fails => .error none
  | .odd => .ok ((r a).map fun _ => [])

/-- The record that is checked, and what the waiting call keeps. -/
def chosen (pw : Bytes) (new : Option Bytes) : Option Bytes → Except Why (Option Bytes × (Bool → Option Bytes × Option Bytes × Bool))
  | none => .ok (none, fun _ => (none, none, false))
  | some b => match Record.read.all b with
    | .error _ => .error none
    | .ok r => if ((w.key :: w.older).lookup r.kref).isSome then
        .ok (some b, fun s => (some b, new.or (if s then some pw else none), new.isNone))
      else ((w.blank r.handle).bytes.mapError some).map fun z => (some z, fun _ => (none, none, false))

def sends (F : Bool → Option Bytes × Option Bytes × Bool) (o : Except Err (Bytes × Waiting St × Bool)) : Except Why (Account.Next St) :=
  (o.mapError some).map fun o => .send o.1 (.check o.2.1 (F o.2.2).1 (F o.2.2).2.1 (F o.2.2).2.2)

theorem test_form (a pw new) (d : Desk) : (Account.test (St := St) (SK := SK) shape w a pw new).run d =
    match found a d.get d.records >>= chosen w pw new with
    | .error e => pure (.error e, d)
    | .ok y => (fun o => (sends y.2 o, d)) <$> (verify shape w a pw y.1).run := by
  have one (r) (F : Bool → Option Bytes × Option Bytes × Bool) : ((fun o => Account.Next.send o.1 (.check o.2.1 (F o.2.2).1 (F o.2.2).2.1 (F o.2.2).2.2)) <$>
      party (verify (St := St) (SK := SK) shape w a pw r)).run d = (fun o => (sends F o, d)) <$> (verify shape w a pw r).run := by
    rw [map_eq_pure_bind, (Calm.verify ..).party]
    refine (act_bind ..).trans ((bind_map_left ..).trans (Eq.trans (bind_congr ?_) (map_eq_pure_bind ..).symm))
    rintro (_ | _) <;> rfl
  have : (lookup a : Act K St SK _).run d = pure (found a d.get d.records, d) := rfl
  rw [Account.test, act_bind, this, pure_bind]
  rcases found a d.get d.records with _ | _ | b
  · rfl
  · exact one _ fun _ => (none, none, false)
  simp only [Bind.bind, Except.bind, chosen]
  cases Record.read.all b
  · rfl
  dsimp only
  split_ifs
  · exact one _ fun s => (some b, new.or (if s then some pw else none), new.isNone)
  refine (act_bind ..).trans ?_
  cases Record.bytes _
  · rfl
  · exact one _ fun _ => (none, none, false)

theorem try_form (d : Desk) {v a} (hv : (Event.visit v).tries = some a) : ∃ (e : Except Why Unit) (l : _) (x : _) (pw : _) (new : _),
    ∀ (w : Web K) r, let d' := { d with records := r, ledger := l, written := x }
    (Account.begin (St := St) (SK := SK) shape w v).run { d with records := r } = match e >>= fun _ => found a d.get r >>= chosen w pw new with
      | .error e => pure (.error e, d')
      | .ok y => (fun o => (sends y.2 o, d')) <$> (verify shape w a pw y.1).run := by
  obtain ⟨e, l, x, f⟩ := ready_form d
  have go (big : Bool) (pw new) : ∃ (e : Except Why Unit) (l : _) (x : _), ∀ (w : Web K) r,
      let d' := { d with records := r, ledger := l, written := x }
      (if big then fail .malformed >>= fun (_ : Unit) => ready >>= fun _ => Account.test shape w a pw new else
        pure () >>= fun (_ : Unit) => ready >>= fun _ => Account.test (St := St) (SK := SK) shape w a pw new).run { d with records := r } =
      match e >>= fun _ => found a d.get r >>= chosen w pw new with
      | .error e => pure (.error e, d')
      | .ok y => (fun o => (sends y.2 o, d')) <$> (verify shape w a pw y.1).run := by
    cases big
    · refine ⟨e, l, x, fun w r => ?_⟩
      simp only [Bool.false_eq_true, if_false, pure_bind]
      rw [act_bind, f]
      cases e
      · rfl
      · exact test_form ..
    · exact ⟨.error (some .malformed), _, _, fun _ _ => rfl⟩
  rcases v with _ | ⟨_, pw⟩ | ⟨_, pw, new⟩ <;> cases hv
  · obtain ⟨e, l, x, g⟩ := go _ pw none; exact ⟨e, l, x, pw, none, g⟩
  · obtain ⟨e, l, x, g⟩ := go _ pw (some new); exact ⟨e, l, x, pw, some new, g⟩

theorem verify_run {a y} (e : ∀ t, h (.block (frame "decoy handle" [w.decoy, a])) t = .pure (y, t)) (pw r t) :
    (verify shape w a pw r).run.run h t = (verifyAt shape w (first 32 y) a pw r).run.run h t := by
  have : (verify (St := St) (SK := SK) shape w a pw r).run = .query (.block (frame "decoy handle" [w.decoy, a])) fun y =>
    (verifyAt shape w (first 32 y) a pw r).run := rfl
  rw [this, run_query, e, PMF.pure_bind]

def forced (a : Bytes) (x : Block) : ∀ q : Call K St SK, Hon K St SK q.Ans
  | .block b => if b = frame "decoy handle" [blanks, a] then pure x else Comp.ask (R := Call.Ans) (.block b)
  | q => Comp.ask q

/-- No hash under the label of decoys. -/
structure Clear (a : Bytes) (x : Block) (p : Party K St SK α) : Prop where
  run : p.run.subst (forced a x) = p.run
namespace Clear
variable {a : Bytes} {x : Block}
theorem lift (e : Except Err α) : Clear a x (lift e : Party K St SK α) := ⟨rfl⟩
theorem need (e) (o : Option α) : Clear a x (need e o : Party K St SK α) := by cases o <;> exact ⟨rfl⟩
theorem check (e p) : Clear a x (check e p : Party K St SK Unit) := by cases p <;> exact ⟨rfl⟩
theorem oprf (q) : Clear a x (call (.oprf q) : Party K St SK _) := ⟨rfl⟩
theorem bind {p : Party K St SK α} {k : α → Party K St SK β} (u : Clear a x p) (v : ∀ y, Clear a x (k y)) : Clear a x (p >>= k) := ⟨by
  rw [ExceptT.run_bind, subst_bind, u.run]
  refine bind_congr ?_
  rintro (_ | y)
  exacts [rfl, (v y).run]⟩
theorem input (pw) : Clear a x (input pw : Party K St SK _) := ⟨by
  have : frame "input" [pw] ≠ frame "decoy handle" [blanks, a] := fun e => absurd (frame_inj e).1 (by decide)
  show Comp.bind (forced a x (.block _)) _ = _
  simp only [forced, this, if_false]; rfl⟩
theorem against (pw r) : Clear a x (against (St := St) (SK := SK) shape w a pw r) :=
  (input _).bind fun _ => Clear.bind ((need ..).bind fun _ => (lift _).bind fun _ => (lift _).bind fun _ => Clear.bind
    (Clear.bind ((need ..).bind fun _ => (oprf _).bind fun _ => (need ..).bind fun _ => (check ..).bind fun _ => lift (.ok _))
      fun _ => lift (.ok _)) fun _ => lift (.ok _)) fun _ => lift (.ok _)
end Clear

theorem verify_over (e : w.decoy = blanks) (a x pw r) : (verify (St := St) (SK := SK) shape w a pw r).run.subst (forced a x) =
    (verifyAt shape w (first 32 x) a pw r).run := by
  have : (verify (St := St) (SK := SK) shape w a pw r).run = .query (.block (frame "decoy handle" [w.decoy, a])) fun y =>
    (verifyAt shape w (first 32 y) a pw r).run := rfl
  rw [this, subst_query, e]
  simp only [forced, if_true, pure_bind]
  exact (Clear.bind (by cases r; exacts [.lift (.ok _), .lift _]) fun _ => .against ..).run

end Sylvanite.Pw.Probe
