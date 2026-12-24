import Sylvanite.Proof.Math.Passwords.Yard.PlaysRun
/-! The last step of a call on a host that may fail, against the same step on one that does not. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ ι : Type} {tenant : Bytes} {shape : Bytes → Option Shape}

/-- All results have `P`, and if `q`, the OPRF is not called. -/
inductive Closes (q : Prop) (P : α → Prop) : Hon K St SK α → Prop
  | pure {a} : P a → Closes q P (.pure a)
  | query (c) {k} : (q → c.silent) → (∀ r, c.fit r → Closes q P (k r)) → Closes q P (.query c k)

theorem Closes.bind {q P Q} {c : Hon K St SK α} {f : α → Hon K St SK β} (h : Closes q P c) (k : ∀ a, P a → Closes q Q (f a)) :
    Closes q Q (c >>= f) := by
  induction h with
  | pure h => exact k _ h
  | query c s _ ih => exact .query c s ih
theorem Closes.sp {q P} {c : Hon K St SK α} (h : Closes q P c) : SP (fun _ => 0) Call.fit P c 0 := by
  induction h with
  | pure h => exact h
  | query c s _ ih => exact ⟨le_rfl, ih⟩
theorem Closes.pad {P} {c : Hon K St SK α} (h : Closes True P c) (x : β) : Pad (fun a b => a = x ∧ P b) (.pure x) c := by
  induction h with
  | pure h => exact .pure ⟨rfl, h⟩
  | query c s _ ih => exact .extra c (s trivial) ih

/-- Errors are in `S`, and if `q` holds the OPRF is not called. -/
structure Errs (q : Prop) (S : Err → Prop) (p : Party K St SK α) : Prop where
  run : Closes q (∀ e, · = .error e → S e) p.run

namespace Errs
variable {q : Prop} {S : Err → Prop}
theorem pure (a : α) : Errs q S (pure a : Party K St SK α) := ⟨.pure nofun⟩
theorem throw {e} (h : S e) : Errs q S (throw e : Party K St SK α) := ⟨.pure (by rintro _ ⟨⟩; exact h)⟩
theorem bind {p : Party K St SK α} {k : α → Party K St SK β} (x : Errs q S p) (y : ∀ a, Errs q S (k a)) : Errs q S (p >>= k) :=
  ⟨x.run.bind fun a h => by cases a; exacts [.pure (by rintro _ ⟨⟩; exact h _ rfl), (y _).run]⟩
theorem call (c : Call K St SK) (h : q → c.silent) : Errs q S (call c) := ⟨.query c h fun _ _ => .pure nofun⟩
theorem need {e} (h : S e) (o : Option α) : Errs q S (need e o : Party K St SK α) := by cases o; exacts [throw h, pure _]
theorem check {e} (h : S e) (b) : Errs q S (check e b : Party K St SK _) := by cases b; exacts [throw h, pure _]
theorem hash (n l f) : Errs q S (hash n l f : Party K St SK _) := ⟨.query _ (fun _ => trivial) fun _ _ => .pure nofun⟩
theorem mapM {k : α → Party K St SK β} (y : ∀ a, Errs q S (k a)) (l : List α) : Errs q S (l.mapM k) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (y a).bind fun _ => ih.bind fun _ => pure _
theorem mask (l f d) : Errs q S (mask l f d : Party K St SK _) := (mapM (fun _ => hash ..) _).bind fun _ => pure _
theorem put8 (h : S .malformed) (b) : ∀ e, put8 b = .error e → S e := by
  unfold Pw.put8; split <;> rintro _ ⟨⟩; exact h
theorem lift {x : Except Err α} (h : ∀ e, x = .error e → S e) : Errs q S (lift x : Party K St SK α) := ⟨.pure h⟩
theorem finalize (ps : List (Pending St)) (b) : Errs False (· = .badServer) (finalize ps b : Party K St SK _) := by
  induction ps generalizing b with
  | nil => exact pure _
  | cons p ps ih =>
    exact bind (check (by rfl) _) fun _ => bind (call _ False.elim) fun _ => bind (need (by rfl) _) fun _ => bind (ih _) fun _ => pure _
theorem agree {ps : List (Pending St)} (h : ps ≠ []) (b) : Errs False (· = .badServer) (agree ps b : Party K St SK _) := by
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [Pw.agree, Pw.finalize, bind_assoc, pure_bind]
  exact bind (check (by rfl) _) fun _ => bind (call _ False.elim) fun _ => bind (need (by rfl) _) fun _ =>
    bind (finalize ..) fun _ => bind (pure _) fun _ => bind (check (by rfl) _) fun _ => pure _
end Errs

theorem calm_finalize (ps : List (Pending St)) (b) : Web.Calm (finalize ps b : Party K St SK _) := by
  induction ps generalizing b with
  | nil => exact .pure _
  | cons p ps ih =>
    exact (Web.Calm.check ..).bind fun _ => (Web.Calm.oprf _).bind fun _ => (Web.Calm.need ..).bind fun _ => (ih _).bind fun _ => .pure _
theorem calm_agree (ps : List (Pending St)) (b) : Web.Calm (agree ps b : Party K St SK _) :=
  (calm_finalize ..).bind fun _ => (Web.Calm.need ..).bind fun _ => (Web.Calm.check ..).bind fun _ => .pure _
theorem calm_mask (l f d) : Web.Calm (mask l f d : Party K St SK _) := (Web.Calm.mapM (fun _ => Web.Calm.hash ..) _).bind fun _ => .pure _

def blames : Except Err α → Bool | .error .badServer => true | _ => false

/-- The result `r` after `n` calls that may fail. -/
def cut : ℕ → List Bool → α → Option α × List Bool
  | 0, f, r => (some r, f)
  | n + 1, f, r => if f.headD false then (none, f.tail) else cut n f.tail r

/-- `p` makes `n` such calls, is silent, and does not blame the server. -/
def Cuts (n : ℕ) (p : Party K St SK α) : Prop := Errs True (· ≠ .badServer) p ∧
  ∀ f, Pad (fun o r => o = cut n f r ∧ r ≠ .error .badServer) (faulty p.run f) p.run

theorem Cuts.calm {p : Party K St SK α} (c : Web.Calm p) (e : Errs True (· ≠ .badServer) p) : Cuts 0 p := ⟨e, fun f => by
  rw [c.run]
  simpa using (Pad.self e.run.sp).map (f := (some ·, f)) (f' := id) (Ψ := fun o r => o = cut 0 f r ∧ r ≠ .error .badServer)
    (by rintro _ _ ⟨rfl, x⟩; exact ⟨rfl, fun y => x _ y rfl⟩)⟩
theorem Cuts.hash {n} {k : Bytes → Party K St SK α} (h : ∀ a, Cuts n (k a)) (m l fs) : Cuts n (hash m l fs >>= k) :=
  ⟨(Errs.hash ..).bind fun a => (h a).1, fun f => .query _ fun r _ => (h _).2 f⟩
theorem Cuts.luck {n} {c : Call K St SK} (hc : c matches .rand _ ∨ c matches .hard ..) {k : _ → Party K St SK α}
    (h : ∀ a, Cuts n (k a)) : Cuts (n + 1) (call c >>= k) := by
  have e : Errs True (· ≠ .badServer) (call c >>= k) :=
    (Errs.call c fun _ => by cases c <;> first | trivial | simp at hc).bind fun a => (h a).1
  refine ⟨e, fun f => ?_⟩
  have x := (e.run.pad (none, f.tail)).mono (Φ' := fun (o : Option (Except Err α) × _) r =>
    o = (none, f.tail) ∧ r ≠ .error .badServer) fun _ _ y => ⟨y.1, fun z => y.2 _ z rfl⟩
  cases c <;> simp at hc
  all_goals
    show Pad _ (faulty (.query _ _) f) _
    simp only [faulty, cut]
    split
    exacts [x, .query _ fun r _ => (h r).2 _]

/-- After `agree`. -/
theorem agree_cuts {n} {ps : List (Pending St)} (hp : ps ≠ []) (b) {k : Bytes → Party K St SK α} (h : ∀ y, Cuts n (k y)) (f) :
    Pad (fun o r => o = if blames r then (some r, f) else cut n f r)
      (faulty (agree ps b >>= k).run f) (agree ps b >>= k).run := by
  rw [ExceptT.run_bind, faulty_bind, (calm_agree ..).run, bind_map_left]
  refine (Pad.self (Errs.agree hp b).run.sp).bind ?_
  rintro (e | y) _ ⟨rfl, x⟩
  · obtain rfl := x _ rfl; exact .pure rfl
  · refine ((h y).2 f).mono fun o r z => ?_
    rcases r with (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | exact z.1 | exact absurd rfl z.2

theorem verified_cuts {p : Waiting St} (hp : p.states ≠ []) (st b f) :
    Pad (fun o r => o = if blames r then (some r, f) else cut 1 f r)
      (faulty (verified (K := K) (SK := SK) p st b).run f) (verified p st b).run := by
  simp only [verified, Waiting.rw, rw, bind_assoc]
  refine agree_cuts hp b (fun _ => ?_) f
  refine Cuts.hash (fun _ => ?_) ..
  refine Cuts.luck (c := .hard _ _ _) (.inr rfl) fun _ => Cuts.calm ?_ ?_
  · exact (Web.Calm.hash ..).bind fun _ => Web.Calm.bind ((Web.Calm.check ..).bind fun _ => (Web.Calm.hash ..).bind fun _ =>
      (Web.Calm.check ..).bind fun _ => calm_mask ..) fun _ => .pure _
  · exact .bind (.hash ..) fun _ => .bind (.bind (.check (by decide) _) fun _ => .bind (.hash ..) fun _ =>
      .bind (.check (by decide) _) fun _ => .mask ..) fun _ => .pure _

theorem enrolled_cuts {p : Waiting St} (hp : p.states ≠ []) (k b f) :
    Pad (fun o r => o = if blames r then (some r, f) else cut 2 f r)
      (faulty (enrolled (K := K) (SK := SK) p k b).run f) (enrolled p k b).run := by
  simp only [enrolled, Waiting.rw, rw, enclose, rand, bind_assoc]
  refine agree_cuts hp b (fun _ => ?_) f
  refine Cuts.hash (fun _ => ?_) ..
  refine Cuts.luck (c := .hard _ _ _) (.inr rfl) fun _ => ?_
  refine Cuts.hash (fun _ => ?_) ..
  refine Cuts.luck (c := .rand 32) (.inl rfl) fun _ => Cuts.calm ?_ ?_
  · exact (calm_mask ..).bind fun _ => (Web.Calm.hash ..).bind fun _ => (Web.Calm.pure _).bind fun _ => .lift _
  refine .bind (.mask ..) fun _ => .bind (.hash ..) fun _ => .bind (.pure _) fun _ => .lift ?_
  intro e h
  simp only [Record.bytes] at h
  cases x : put8 p.record.kref <;> rw [x] at h <;> cases h
  exact Errs.put8 (S := (· ≠ .badServer)) nofun _ _ x

theorem Says.enrolled {p : Waiting St} (h : Fit tenant p) {k : Bytes} (hk : k.length = 32) (b) :
    SpP {} (fun y => ∃ e, Record.read.all y = .ok { p.record with envelope := e }) (enrolled (K := K) (SK := SK) p k b) 0 :=
  (Says.any _).zb fun _ _ => SpP.zb (P := (·.length = num(64 + digestBytes))) ((SpP.rand _).zb fun _ a => (Says.mask _ _ hk).zb fun _ b =>
    (Says.hash (by decide) ..).zb fun _ c => .pure' (by simp [a, b, c])) fun e he =>
    (SpP.lift _).mono fun _ x => ⟨e, Record.read_eq_ok.2 ⟨h.1.2.1, h.1.2.2.2, he, x⟩⟩

/-! ### The ledger around the step -/

def back : Act K St SK Unit := discard (ExceptT.lift (do write ((← read) - (← get).rate.every) : Act K St SK Unit).run)
def tail (P : Act K St SK α) : Act K St SK α := ExceptT.lift P.run >>= fun r =>
  (if r matches .error (some .badServer) then pure () else back) >>= fun _ => ExceptT.mk (pure r)

theorem guarded_eq (p : Party K St SK α) : guarded p = Way.reserve >>= fun _ => tail (party p) := by
  simp only [guarded, Way.reserve, bind_assoc]
  refine bind_congr fun _ => bind_congr ?_
  rintro (e | x)
  · simp only [bind_assoc]; rfl
  · refine bind_congr fun _ => bind_congr fun r => ?_
    rcases r with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl

theorem reserve_run (d : Desk) : ∃ r d', (∀ {K St SK}, (Way.reserve : Act K St SK Unit).run d = pure (r, d')) ∧
    r.isOk = gives d ∧ d'.faults = d.faults := by
  obtain ⟨rate, now, l, _, _, _, _, _, _⟩ := d
  rcases l with _ | ⟨_ | old, l⟩
  · exact ⟨_, _, rfl, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl, rfl⟩
  have k {K St SK g s f r w t} : (Way.reserve : Act K St SK Unit).run ⟨rate, now, some old :: l, g, s, f, r, w, t⟩ =
      (match charge (rate, rate) (old, old) 1 now with
        | .error e => write old >>= fun _ => fail e
        | .ok new => write new.1 : Act K St SK Unit).run ⟨rate, now, l, g, s, f, r, w, t⟩ := rfl
  rcases e : charge (rate, rate) (old, old) 1 now with x | x <;> rcases l with _ | ⟨_ | _, l⟩
  all_goals
    refine ⟨?_, ?_, fun {_ _ _} => ?a, ?b, ?c⟩
    case a => rw [k, e]; rfl
    case b => simp [gives, e, Except.isOk, Except.toBool]
    case c => rfl

/-- `n` calls of `luckA`, with their results dropped. -/
def lucksA (n : ℕ) : Act K St SK Unit := discard ((List.replicate n ()).mapM fun _ => luckA)
def cutA (n : ℕ) (r : Except Err α) : Act K St SK α :=
  (if blames r then pure () else lucksA n) >>= fun _ => ExceptT.mk (pure (r.mapError some))

theorem hoist {p : Party K St SK α} {n} (hn : n = 1 ∨ n = 2) {d : Desk} (hd : gives d)
    (h : Pad (fun o r => o = if blames r then (some r, d.faults) else cut n d.faults r)
      (faulty p.run d.faults) p.run) : ∃ k, (guarded p).run d = faulty p.run d.faults >>= k ∧
      Pad (fun o r => k o = (Way.reserve >>= fun _ => tail (cutA n r) : Act K St SK α).run d) (faulty p.run d.faults) p.run := by
  obtain ⟨r, d', e, e₁, e₂⟩ := reserve_run d
  rcases r with _ | _
  · rw [hd] at e₁; cases e₁
  have a (X : Act K St SK α) : (Way.reserve >>= fun _ => tail X).run d = X.run d' >>= fun o =>
      ((if o.1 matches .error (some .badServer) then pure () else back) >>= fun _ => ExceptT.mk (pure o.1) : Act K St SK α).run o.2 := by
    have l {α β} (p : Act K St SK α) (k : _ → Act K St SK β) (d) :
        (ExceptT.lift p.run >>= k : Act K St SK β).run d = p.run d >>= fun o => (k o.1).run o.2 := by
      simp only [ExceptT.run_bind_lift]; rfl
    rw [J.as_cases, l, e, pure_bind]
    exact l ..
  refine ⟨_, by rw [guarded_eq, a, ← e₂]; exact bind_map_left .., h.mono ?_⟩
  rintro _ r rfl
  rw [a, ← e₂]
  obtain ⟨_, _, _, _, _, f, _, _, _⟩ := d'
  rcases hn with rfl | rfl <;> rcases r with (_ | _ | _ | _ | _ | _ | _ | _) | _ <;>
    rcases f with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl

end Sylvanite.Pw.Yard
