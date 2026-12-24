import Sylvanite.Proof.Math.Passwords.WebTieRel
import Sylvanite.Proof.Math.Passwords.HardenRogueWp
/-! The first steps of a call, on both sides. -/
namespace Sylvanite.Pw.Web
open Final Harden Back
open Sylvanite.Comp hiding pure

variable {K St SK τ α β γ : Type}

/-! ### Programs without calls that can fail -/

theorem faulty_bind (c : Hon K St SK α) (k : α → Hon K St SK β) (f) :
    faulty (c >>= k) f = faulty c f >>= fun o => o.1.elim (pure (none, o.2)) fun a => faulty (k a) o.2 := by
  induction c generalizing f with
  | pure => rfl
  | sample p c ih => exact congrArg (Comp.sample p) (funext fun x => ih x f)
  | query q c ih =>
    rcases q with _ | _ | _ | _
    case rand | hard =>
      show faulty (.query _ _) _ = _
      simp only [faulty]
      split
      · rfl
      · exact congrArg (Comp.query _) (funext fun x => ih x _)
    all_goals exact congrArg (Comp.query _) (funext fun x => ih x f)

structure Calm (p : Party K St SK α) : Prop where
  run : ∀ f, faulty p.run f = (some ·, f) <$> p.run

namespace Calm
theorem lift (e : Except Err α) : Calm (lift e : Party K St SK α) := ⟨fun _ => rfl⟩
theorem pure (a : α) : Calm (pure a : Party K St SK α) := ⟨fun _ => rfl⟩
theorem need (e) (o : Option α) : Calm (need e o : Party K St SK α) := by cases o <;> exact ⟨fun _ => rfl⟩
theorem check (e p) : Calm (check e p : Party K St SK Unit) := by cases p <;> exact ⟨fun _ => rfl⟩
theorem hash (n l fs) : Calm (hash n l fs : Party K St SK _) := ⟨fun _ => rfl⟩
theorem oprf (q) : Calm (call (.oprf q) : Party K St SK _) := ⟨fun _ => rfl⟩
theorem bind {p : Party K St SK α} {k : α → Party K St SK β} (x : Calm p) (y : ∀ a, Calm (k a)) : Calm (p >>= k) := .mk fun f => by
  rw [ExceptT.run_bind, faulty_bind, x.run, bind_map_left, map_bind]
  refine bind_congr ?_
  rintro (_ | a)
  exacts [rfl, (y a).run f]
theorem mapM {k : α → Party K St SK β} (y : ∀ a, Calm (k a)) (l : List α) : Calm (l.mapM k) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (y a).bind fun _ => ih.bind fun _ => pure _

variable (shape : Bytes → Option Shape) (w : Web K)
theorem start (a x r n) : Calm (start (St := St) (SK := SK) shape w a x r n) :=
  (need ..).bind fun _ => (lift _).bind fun _ => (lift _).bind fun _ => (mapM (fun _ =>
    (need ..).bind fun _ => (oprf _).bind fun _ => (need ..).bind fun _ => (check ..).bind fun _ => pure _) _).bind fun _ => pure _
theorem enrolment (k) : Calm (enrolment (K := K) (St := St) (SK := SK) shape k) := (need ..).bind fun _ => pure _
theorem verify (a pw r) : Calm (verify (St := St) (SK := SK) shape w a pw r) :=
  (hash ..).bind fun _ => Calm.bind (by cases r; exacts [pure _, lift _]) fun _ => (hash ..).bind fun _ =>
    (start ..).bind fun _ => pure _
end Calm

/-- A party on a host that does not fail, and the next call that may. -/
def plain (p : Party K St SK α) : Act K St SK α := fun d => (fun r => (r.mapError some, d)) <$> p.run
def luckA : Act K St SK Unit := fun d =>
  pure (if d.faults.headD false then .error none else .ok (), { d with faults := d.faults.tail })

theorem Calm.party {p : Party K St SK α} (x : Calm p) : party p = plain p := funext fun d => by
  simp only [Web.party, x.run d.faults, Functor.map_map]; rfl

theorem party_rand (n) (k : Bytes → Party K St SK α) :
    party (rand n >>= k) = luckA >>= fun _ => plain (rand n) >>= fun r => party (k r) := funext fun d => by
  obtain ⟨_, _, _, _, _, _ | ⟨_ | _, _⟩, _, _, _⟩ := d <;> rfl

theorem plain_bind (p : Party K St SK α) (k : α → Party K St SK β) : plain (p >>= k) = plain p >>= fun a => plain (k a) :=
  funext fun d => by
    show _ <$> (p >>= k).run = plain p d >>= _
    rw [ExceptT.run_bind, map_bind, plain, bind_map_left]
    refine bind_congr ?_
    rintro (_ | _) <;> rfl

theorem party_enrol (shape) (w : Web K) (a pw k) : party (St := St) (SK := SK) (enrol shape w a pw (some k)) =
    luckA >>= fun _ => plain (enrol shape w a pw (some k)) := by
  have e : enrol (St := St) (SK := SK) shape w a pw (some k) = rand 32 >>= fun r => (do
      let n ← enrolment shape (w.blank r).kref
      let o ← start shape w a (← input pw) (w.blank r) n
      return (o.1, o.2, k)) := rfl
  rw [e, party_rand, plain_bind]
  refine bind_congr fun _ => bind_congr fun _ => Calm.party ?_
  exact (Calm.enrolment ..).bind fun _ => (Calm.hash ..).bind fun _ => (Calm.start ..).bind fun _ => .pure _

/-! ### What the first steps return -/

variable {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)}

variable (h) in
structure Gives (p : Party K St SK α) (P : α → Prop) : Prop where
  run : Sure h p.run fun r => ∀ a, r = .ok a → P a

namespace Gives
theorem any (p : Party K St SK α) : Gives h p fun _ => True := ⟨fun _ _ _ _ _ => trivial⟩
theorem pure {a : α} {P} (x : P a) : Gives h (pure a) P := ⟨Sure.pure (by rintro _ ⟨⟩; exact x)⟩
theorem lift (e : Except Err α) : Gives h (lift e) (e = .ok ·) := ⟨Sure.pure fun _ => id⟩
theorem bind {p : Party K St SK α} {k : α → Party K St SK β} {P Q} (x : Gives h p P) (y : ∀ a, P a → Gives h (k a) Q) :
    Gives h (p >>= k) Q := by
  constructor
  rw [ExceptT.run_bind]
  refine Sure.bind x.run ?_
  rintro (_ | a) z
  exacts [Sure.pure nofun, (y a (z a rfl)).run]
theorem mapM (k : α → Party K St SK β) (l : List α) : Gives h (l.mapM k) (·.length = l.length) := by
  induction l with
  | nil => exact pure rfl
  | cons a l ih => rw [List.mapM_cons]; exact (any _).bind fun _ _ => ih.bind fun _ e => pure (by simp [e])
theorem hash {n} (hn : n ≤ 136) (l fs) : Gives h (hash n l fs) (·.length = n) := by
  rw [Pw.hash, map_eq_pure_bind]; exact (any _).bind fun _ _ => pure (by simp [first, Hash.bytes, Fips202.bytesOfLane]; omega)
theorem rand (hs : Still h) (n) : Gives h (Pw.rand n) (·.length = n) := .mk fun t o ho a e => by
  have : (Pw.rand n : Party K St SK _).run = Except.ok <$> Comp.ask (R := Call.Ans) (.rand n) := rfl
  rw [this, run_map, run_ask, hs.rand, PMF.map_comp, PMF.mem_support_map_iff] at ho
  obtain ⟨x, hx, rfl⟩ := ho
  cases e; exact mem_bytes.1 hx

variable (shape : Bytes → Option Shape) (w : Web K)
theorem start (a x r n) : Gives h (start shape w a x r n) fun o =>
    o.2.account = a ∧ o.2.record = r ∧ o.2.states.length = n ∧ r.kref.length < 256 :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => (lift _).bind fun _ e => (mapM _ _).bind fun _ l =>
    pure ⟨rfl, rfl, by simpa using l, by by_contra n; simp [put8, n] at e⟩
theorem enrolment (k) : Gives h (enrolment shape k) (· ≠ 0) := (any _).bind fun _ _ => pure (by split <;> simp)

variable {w} (hw : w.stretch.ok)
include hw
/-- A call that will store a record. -/
def Sets (w : Web K) (a k : Bytes) (o : Bytes × Waiting St × Bytes) : Prop :=
  o.2.1.account = a ∧ Fits o.2.1 ∧ o.2.1.record.kref = w.key.1 ∧ o.2.1.record.stretch = w.stretch ∧ o.2.2 = k
theorem sets {a k r n m} {p : Waiting St} (hr : r.length = 32) (hn : n ≠ 0) (y : p.account = a ∧ p.record = w.blank r ∧
    p.states.length = n ∧ (w.blank r).kref.length < 256) : Sets w a k (m, p, k) :=
  ⟨y.1, ⟨fun e => hn (by rw [← y.2.2.1, e]; rfl), by rw [y.2.1]; exact hr, by rw [y.2.1]; exact y.2.2.2,
    by rw [y.2.1]; exact hw⟩, by rw [y.2.1]; rfl, by rw [y.2.1]; rfl, rfl⟩
theorem enrol (hs : Still h) (a pw k) : Gives h (enrol shape w a pw (some k)) (Sets w a k) :=
  (pure (P := (· = k)) rfl).bind fun _ e => (rand hs 32).bind fun _ r => (enrolment ..).bind fun _ n =>
    (any _).bind fun _ _ => (start ..).bind fun _ y => pure (e ▸ sets hw r n y)
theorem verify (a pw r) : Gives h (verify shape w a pw r) fun o => o.2.1.account = a ∧ Fits o.2.1 ∧
    ∀ x ∈ r, ∀ R, Record.read.all x = .ok R → o.2.2 = decide (R.kref ≠ w.key.1 ∨ R.stretch ≠ w.stretch) :=
  (hash (by decide) _ _).bind fun _ l => Gives.bind (P := fun R => R.handle.length = 32 ∧ R.stretch.ok ∧
      ∀ x ∈ r, Record.read.all x = .ok R) (by
      cases r
      · exact pure ⟨l, hw, nofun⟩
      · exact ⟨(lift _).run.mono fun _ x R e => have := x R e
          ⟨(Record.read_eq_ok.1 this).1, (Record.read_eq_ok.1 this).2.1, by rintro _ ⟨⟩; exact this⟩⟩)
    fun R g => (any _).bind fun _ _ => (start ..).bind fun _ y => pure ⟨y.1, ⟨fun e => absurd (e ▸ y.2.2.1 : ([] : List (Pending St)).length = 1) nofun,
      by rw [y.2.1]; exact g.1, by rw [y.2.1]; exact y.2.2.2, by rw [y.2.1]; exact g.2.1⟩,
      fun x hx R' e => by cases (g.2.2 x hx).symm.trans e; rfl⟩
end Gives

end Sylvanite.Pw.Web
