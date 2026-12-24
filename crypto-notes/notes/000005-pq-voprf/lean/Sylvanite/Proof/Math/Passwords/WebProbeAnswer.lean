import Sylvanite.Proof.Math.Passwords.WebProbeCheck
/-! The answer to a check of a name in question. -/
namespace Sylvanite.Pw.Probe
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK τ : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)} (shape : Bytes → Option Shape)

def Waiting.under (p : Waiting St) (env : Stretch × Bytes) : Waiting St :=
  { p with record := { p.record with stretch := env.1, envelope := env.2 } }

def Verdict (r : Except Err Opened) : Prop := r = .error .denied ∨ ∃ o, r = .ok o ∧ True

theorem verdicts (hs : Still h) (p : Waiting St) (env resp f t) (m m' : Bool) : Lift (fun o o' => o.2 = o'.2 ∧ o.1.2 = o'.1.2 ∧
      ((o.1.1 = o'.1.1 ∧ ∀ x, o.1.1 ≠ some (.ok x)) ∨ ∃ r r', o.1.1 = some r ∧ o'.1.1 = some r' ∧ Verdict r ∧ Verdict r')) 0
    ((faulty (verified (K := K) (SK := SK) (Waiting.under p env) m resp).run f).run h t)
    ((faulty (verified p m' resp).run f).run h t) := by
  have tail (q : Waiting St) (y) {z} : Takes Verdict 1 ((rw q.record.stretch q.record.kref q.tag q.x y >>= fun k =>
      disclose k [str "harden", q.account] q.record.envelope >>= fun s =>
        pure ⟨s, q.account, q.record.handle, z⟩ : Party K St SK Opened).run) := by
    refine Takes.ebind (m := 0) (.rw ..) fun k _ => ?_
    unfold disclose check
    simp only [bind_assoc]
    split
    swap; · exact .pure (.inl rfl)
    rw [pure_bind]
    refine Takes.ebind (m := 0) (.hash (by decide) ..) fun _ _ => ?_
    split
    · simp only [Pw.mask, bind_assoc]
      exact Takes.ebind (m := 0) (.hashes ..) fun _ _ => .pure (.inr ⟨_, rfl, trivial⟩)
    · exact .pure (.inl rfl)
  have e (q : Waiting St) (m : Bool) : (verified (K := K) (SK := SK) q m resp) = agree q.states resp >>= fun y =>
      rw q.record.stretch q.record.kref q.tag q.x y >>= fun k => disclose k [str "harden", q.account] q.record.envelope >>= fun s =>
        pure ⟨s, q.account, q.record.handle, if m then some q.x else none⟩ := by
    simp only [verified, Waiting.rw, bind_assoc]
  rw [e, e, ExceptT.run_bind, ExceptT.run_bind, faulty_bind, faulty_bind, run_bind, run_bind]
  refine Lift.bind_same _ ?_
  rintro ⟨⟨_ | _ | k, f⟩, t⟩ -
  · exact .pure ⟨rfl, rfl, .inl ⟨rfl, nofun⟩⟩
  · exact .pure ⟨rfl, rfl, .inl ⟨rfl, nofun⟩⟩
  · refine (congrArg₂ _ ((tail _ k).faulty hs ..) ((tail _ k).faulty hs ..)).mpr (Lift.map_iff (.of_forall fun a x b y => ?_))
    have u := (tail _ k).sure hs _ a x; have v := (tail _ k).sure hs _ b y
    refine ⟨u.2.trans v.2.symm, rfl, ?_⟩
    dsimp only
    split_ifs
    exacts [.inl ⟨rfl, nofun⟩, .inr ⟨_, _, rfl, rfl, u.1, v.1⟩]

def heardV : Except Why Bytes → Except Why Bytes
  | .ok a => if a.length < 2 ^ 23 then .ok a else .error none
  | .error (some (.limited s)) => .error (some (.limited s))
  | .error _ => .error none

def ending (rc new : Option Bytes) (mv : Bool) (now : Except Why (Option Bytes)) (r : Except Why Opened) :
    Except Why (Account.Next St) := r >>= fun o => rc.elim (.error (some .denied)) fun old => now >>= fun y =>
  if y ≠ some old then .error (some .conflict) else
  .ok (new.elim (.done o.secret) fun pw => .passed ⟨o.account, pw, if mv then some o.handle else none, o.stale, o.secret, old⟩)

theorem check_form : ∃ (f : Desk → Except Why Unit × Desk) (g : Except Why Opened → Desk → Desk),
    (∀ d r, f { d with records := r } = ((f d).1, { (f d).2 with records := r })) ∧
    (∀ v d r, g v { d with records := r } = { g v d with records := r }) ∧
    (∀ v v' d, (v = .error (some .badServer) ↔ v' = .error (some .badServer)) → g v d = g v' d) ∧
    (∀ d, (f d).2.get = d.get) ∧ (∀ v d, (g v d).get = d.get) ∧
    ∀ (p : Waiting St) rc new mv r d, (Account.resume (K := K) (SK := SK) r (.check p rc new mv)).run d = match heardV r with
      | .error e => pure (.error e, d)
      | .ok resp => match (f d).1 with
        | .error e => pure (.error e, (f d).2)
        | .ok _ => (fun o => (ending rc new mv (found p.account (g o.1 o.2).get (g o.1 o.2).records) o.1, g o.1 o.2)) <$>
          (party (verified p mv resp)).run (f d).2 := by
  classical
  obtain ⟨f, f₁, f₂⟩ : Desky @reserved := Desky.read.bind fun _ => (Desky.charged _).bind fun r => by
    cases r; exacts [(Desky.write _).bind fun _ => .fail _, .write _]
  obtain ⟨g, g₁, g₂⟩ := Desky.back
  have st (r : Except Why Opened) (d) : (settled r : Act K St SK _).run d =
      pure (r, if r = .error (some .badServer) then d else (g d).2) := by
    have e {β} (x : Act K St SK β) (y : Act K St SK Opened) : (discard x >>= fun _ => y) = x >>= fun _ => y := bind_map_left ..
    unfold settled
    rcases r with (_ | (_|_|_|_|_|_|_|_)) | _ <;> first | rfl |
      (simp only [Bool.false_eq_true, if_false, e]; rw [act_bind, act_lift, g₁]; rfl)
  refine ⟨f, fun r d => if r = .error (some .badServer) then d else (g d).2, f₂, fun v d r => ?_,
    fun v v' d e => by simp only [e], fun d => ?_, fun v d => ?_, fun p rc new mv r d => ?_⟩
  · dsimp only; split_ifs; exacts [rfl, by rw [g₂]]
  · have := f₁ Unit Unit Unit d
    generalize f d = o at this
    obtain ⟨rate, now, _ | ⟨_ | x, l⟩, _, _, _, _, _, _⟩ := d
    · cases this; rfl
    · cases this; rfl
    unfold reserved at this
    rw [act_bind] at this
    simp only [Web.read, ExceptT.run, pure_bind, List.head?_cons, Option.join_some, Option.elim] at this
    replace this := (act_bind ..).symm.trans this
    simp only [charged, ExceptT.run, pure_bind] at this
    generalize charge .. = c at this
    rcases l with _ | ⟨_ | _, _⟩ <;> cases c <;> cases this <;> rfl
  · dsimp only
    split_ifs
    · rfl
    have := g₁ Unit Unit Unit d
    generalize g d = o at this
    obtain ⟨rate, now, _ | ⟨_ | x, _ | ⟨_ | _, _⟩⟩, _, _, _, _, _, _⟩ := d <;> cases this <;> rfl
  have : (Account.heard r : Act K St SK _).run d = pure (heardV r, d) := by
    rcases r with (_ | (_|_|_|_|_|_|_|_)) | _ <;> try rfl
    simp only [Account.heard, heardV]; split_ifs <;> rfl
  rw [Account.resume, act_bind, this, pure_bind]
  cases heardV r
  · rfl
  dsimp only
  rw [guarded_split, bind_assoc, act_bind, f₁, pure_bind]
  rcases f d with ⟨e | _, d⟩
  · rfl
  dsimp only
  rw [bind_assoc, act_bind, act_lift, bind_map_left, map_eq_pure_bind]
  refine bind_congr fun o => ?_
  dsimp only
  rw [act_bind, st, pure_bind]
  rcases o with ⟨_ | _, _⟩ <;> cases rc <;> try rfl
  refine (act_bind ..).trans ?_
  have (a) (d : Desk) : (lookup a : Act K St SK _).run d = pure (found a d.get d.records, d) := rfl
  rw [this, pure_bind]
  cases found ..
  · rfl
  · simp only [ending, Bind.bind, Except.bind, Option.elim]; split_ifs <;> rfl

theorem asked_answer (hs : Still h) (p : Waiting St) (env rc new mv r) (d : Desk) (x x' t) :
    Lift (fun o o' => (rc ≠ none ∧ (o.1.1.isOk ∨ o.1.1 = .error (some .conflict) ∨ o.1.1 = .error none ∧ d.get = .fails)) ∨ ∃ e, o.1.1 = .error e ∧ o'.1.1 = .error e ∧ o.2 = o'.2 ∧
        o.1.2.records = x ∧ o'.1.2 = { o.1.2 with records := x' }) 0
      (((Account.resume (K := K) (SK := SK) r (.check (Waiting.under p env) rc new mv)).run { d with records := x }).run h t)
      (((Account.resume r (.check p none none false)).run { d with records := x' }).run h t) := by
  obtain ⟨f, g, f₂, g₂, g₃, f₄, g₄, e⟩ := check_form (K := K) (St := St) (SK := SK)
  rw [e, e, f₂ d x, f₂ d x']
  cases heardV r
  · exact Lift.pure (.inr ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
  rw [← f₄ d]
  rcases f d with ⟨e | _, d⟩
  · exact Lift.pure (.inr ⟨e, rfl, rfl, rfl, rfl, rfl⟩)
  simp only [party, ExceptT.run, Functor.map_map, run_map]
  refine Lift.map_iff ((verdicts hs p env _ d.faults t mv false).mono ?_ le_rfl)
  rintro ⟨⟨r, f⟩, t⟩ ⟨⟨r', _⟩, _⟩ ⟨rfl, rfl, v⟩
  have k (v v') (e : v = .error (some .badServer) ↔ v' = .error (some .badServer)) : (g v { { d with faults := f } with records := x }).records = x ∧
      g v' { { d with faults := f } with records := x' } = { g v { { d with faults := f } with records := x } with records := x' } := by
    rw [g₂ v { d with faults := f }, g₂ v' { d with faults := f }, g₃ v v' _ e]; exact ⟨rfl, rfl⟩
  rcases v with ⟨rfl, v⟩ | ⟨_, _, rfl, rfl, rfl | ⟨o, rfl, v⟩, rfl | ⟨o', rfl, v'⟩⟩
  · rcases r with _ | e | o
    · exact .inr ⟨_, rfl, rfl, rfl, k _ _ .rfl⟩
    · exact .inr ⟨_, rfl, rfl, rfl, k _ _ .rfl⟩
    · exact absurd rfl (v o)
  · exact .inr ⟨_, rfl, rfl, rfl, k _ _ .rfl⟩
  · exact .inr ⟨_, rfl, rfl, rfl, k _ _ ⟨nofun, nofun⟩⟩
  all_goals cases rc <;> first | exact .inr ⟨_, rfl, rfl, rfl, k _ _ ⟨nofun, nofun⟩⟩ | skip
  all_goals
    refine .inl ⟨nofun, ?_⟩
    simp only [ending, Option.elim, Except.mapError, Bind.bind, Except.bind, g₄, found]
    cases d.get <;> simp only [] <;> (try split_ifs) <;> simp [Except.isOk, Except.toBool]

end Sylvanite.Pw.Probe
