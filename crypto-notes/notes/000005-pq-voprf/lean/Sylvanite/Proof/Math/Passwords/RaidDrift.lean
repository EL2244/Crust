import Sylvanite.Spec.Passwords.HardenRaid
import Sylvanite.Proof.Math.Oracle.Basic
/-! The parties keep the account, data key and handle that they are given. -/
namespace Sylvanite.Pw.Raid
open Final Harden
variable [Channel]

variable {K St SK : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate)

/-- Every result, whatever the answers and coins, has `P`. -/
structure Ends {α} (P : α → Prop) (c : Hon K St SK α) : Prop where
  out : ∀ {β} (f g : α → Hon K St SK β), (∀ a, P a → f a = g a) → c >>= f = c >>= g

namespace Ends
variable {α β : Type} {P P' : α → Prop} {Q : β → Prop}
theorem pure {a} (h : P a) : Ends P (Pure.pure a : Hon K St SK α) := ⟨fun _ _ e => e a h⟩
theorem bind {c : Hon K St SK α} {k : α → Hon K St SK β} (h : Ends P c) (hk : ∀ a, P a → Ends Q (k a)) :
    Ends Q (c >>= k) := ⟨fun f g e => by
  rw [bind_assoc, bind_assoc]; exact h.out _ _ fun a ha => (hk a ha).out f g e⟩
theorem mono {c : Hon K St SK α} (h : Ends P c) (e : ∀ a, P a → P' a) : Ends P' c :=
  ⟨fun f g x => h.out f g fun a ha => x a (e a ha)⟩
theorem of_all (c : Hon K St SK α) (h : ∀ a, P a) : Ends P c := ⟨fun _ _ e => congrArg _ (funext fun a => e a (h a))⟩
end Ends

/-- The same for the results that are no errors. -/
structure EndsOk {α} (P : α → Prop) (c : Party K St SK α) : Prop where
  out : Ends (fun r => ∀ a, r = .ok a → P a) c.run

namespace EndsOk
variable {α β : Type} {P : α → Prop} {Q : β → Prop}
theorem pure {a} (h : P a) : EndsOk P (Pure.pure a : Party K St SK α) := ⟨Ends.pure (by rintro _ ⟨⟩; exact h)⟩
theorem bind {c : Party K St SK α} {k : α → Party K St SK β} (h : EndsOk P c) (hk : ∀ a, P a → EndsOk Q (k a)) :
    EndsOk Q (c >>= k) := ⟨Ends.bind h.out (by
  rintro (e | a) ha
  · exact Ends.pure (by rintro _ ⟨⟩)
  · exact (hk a (ha a rfl)).out)⟩
theorem skip {c : Party K St SK α} {k : α → Party K St SK β} (hk : ∀ a, EndsOk Q (k a)) : EndsOk Q (c >>= k) :=
  bind (P := fun _ => True) ⟨.of_all _ fun _ _ _ => trivial⟩ fun a _ => hk a
theorem map {c : Party K St SK α} {f : α → β} (h : EndsOk P c) (hf : ∀ a, P a → Q (f a)) : EndsOk Q (f <$> c) := by
  rw [map_eq_pure_bind]; exact h.bind fun a ha => pure (hf a ha)
theorem need {e} {o : Option α} : EndsOk (o = some ·) (need e o : Party K St SK α) := by
  cases o
  · exact ⟨Ends.pure (by rintro _ ⟨⟩)⟩
  · exact pure rfl
end EndsOk

theorem start_stays (w : Web K) (a x r n) :
    EndsOk (fun o => o.2.account = a ∧ o.2.record = r) (start shape w a x r n : Party K St SK _) :=
  .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .pure ⟨rfl, rfl⟩
theorem enrol_keeps (w : Web K) (a pw k) :
    EndsOk (fun o => o.2.1.account = a ∧ o.2.2 = k) (enrol shape w a pw (some k) : Party K St SK _) :=
  .bind (P := (· = k)) (.pure rfl) fun _ e => .skip fun _ => .skip fun _ => .skip fun _ =>
    (start_stays ..).bind fun _ x => .pure ⟨x.1, e⟩
theorem rekey_keeps (w : Web K) (o) : EndsOk (fun r => r.2.1.account = o.account ∧ r.2.2 = o.secret ∧
    r.2.1.record.handle = o.handle) (rekey shape w o : Party K St SK _) :=
  .skip fun _ => .skip fun _ => (start_stays ..).bind fun _ x => .pure ⟨x.1, rfl, by rw [x.2]; rfl⟩
theorem verify_stays (w : Web K) (a pw r) : EndsOk (·.2.1.account = a) (verify shape w a pw r : Party K St SK _) :=
  .skip fun _ => .skip fun _ => .skip fun _ => (start_stays ..).bind fun _ x => .pure x.1
theorem verified_stays (p : Waiting St) (st r) :
    EndsOk (fun o => (o.account, o.handle) = (p.account, p.record.handle)) (verified p st r : Party K St SK _) :=
  .skip fun _ => .skip fun _ => .pure rfl

theorem begin_keeps (s : Site K St SK) (c) {first} {P : Waiting St → Kind → Prop}
    (h : ∀ w, EndsOk (fun o => P o.2.1 o.2.2) (first w)) :
    Ends (fun o => ∀ j ∈ o.2.jobs.getLast?.join, P j.p j.kind) (s.begin c first) :=
  Ends.bind (EndsOk.skip h).out (by
    rintro (e | ⟨m, p, kind⟩) ha
    · exact .pure (by simp)
    · exact .pure (by simpa using ha _ rfl))

theorem finish_stays (s : Site K St SK) (j r g) : Ends (fun o => ∀ x ∈ o.2.opened.drop s.opened.length,
    (x.account, x.handle) = (j.p.account, j.p.record.handle)) (s.finish j r g) := by
  unfold Site.finish
  split
  · rw [map_eq_pure_bind]; exact (Ends.of_all (P := fun _ => True) _ fun _ => trivial).bind fun _ _ => .pure (by simp)
  all_goals
    rw [map_eq_pure_bind]
    refine (verified_stays ..).out.bind ?_
    rintro (e | o) h
    · exact .pure (by simp [Except.toOption])
    · exact .pure (by simpa [Except.toOption] using h o rfl)

theorem send_stays (s : Site K St SK) (t m n) : Ends (·.2.opened = s.opened) (s.send shape rates t m n) :=
  (Ends.of_all (P := fun _ => True) _ fun _ => trivial).bind (by rintro ⟨_ | _, _⟩ - <;> exact .pure rfl)

theorem steady (b q) (s : Site K St SK) : Ends (fun o => o.2.drifts b q s = false) (Site.step shape rates b q s) := by
  cases q with
  | enrol c a s₀ s₁ =>
    refine (begin_keeps (P := fun p k => p.account = a ∧ k = .set (if b then s₁ else s₀)) s c fun w => .skip fun _ =>
      .skip fun _ => (enrol_keeps ..).map fun _ e => ⟨e.1, congrArg Kind.set e.2⟩).mono fun o h => ?_
    cases e : o.2.jobs.getLast?.join
    · simp [Site.drifts, e]
    · simp [Site.drifts, Site.given, e, h _ e]
  | verify c a r =>
    refine (begin_keeps (P := fun p _ => p.account = a) s c fun w => .skip fun _ =>
      (verify_stays ..).map fun _ e => e).mono fun o h => ?_
    cases e : o.2.jobs.getLast?.join
    · simp [Site.drifts, e]
    · simp [Site.drifts, Site.given, e, h _ e]
  | rekey c i =>
    rcases g : s.opened[i]? with _ | x
    · exact .of_all _ fun o => by simp [Site.drifts, Site.given, g]
    refine (begin_keeps (P := fun p k => p.account = x.account ∧ k = .set x.secret ∧ p.record.handle = x.handle) s c
      fun w => .bind .need fun _ y => (rekey_keeps ..).map fun _ e => by
        cases g.symm.trans y; exact ⟨e.1, congrArg Kind.set e.2.1, e.2.2⟩).mono fun o h => ?_
    cases e : o.2.jobs.getLast?.join
    · simp [Site.drifts, e]
    · simp [Site.drifts, Site.given, g, e, h _ e]
  | again c i gs =>
    rcases g : s.made[i]? with _ | x
    · exact .of_all _ fun o => by simp [Site.drifts, Site.given, g]
    simp only [Site.step, g, Option.elim_some]
    refine (begin_keeps (P := fun p _ => p.account = x.account) s _ fun w => .skip fun _ =>
      (verify_stays ..).map fun _ e => e).mono fun o h => ?_
    cases e : o.2.jobs.getLast?.join
    · simp [Site.drifts, e]
    · simp [Site.drifts, Site.given, g, e, h _ e]
  | deliver i n =>
    rcases g : s.jobs[i]?.join with _ | j
    · exact .of_all _ fun o => by simp [Site.drifts, Site.given, g]
    simp only [Site.step, g, Option.elim_some]
    refine (send_stays ..).bind ?_
    rintro ⟨e | r, t⟩ h
    · exact .pure (by simp [Site.drifts, Site.given, g, show t.opened = _ from h])
    · dsimp only; rw [map_eq_pure_bind]
      refine (finish_stays ..).bind fun o k => .pure ?_
      rw [show (t.close i).opened = s.opened from h] at k
      simpa [Site.drifts, Site.given, g] using k
  | reply i r =>
    rcases g : s.jobs[i]?.join with _ | j
    · exact .of_all _ fun o => by simp [Site.drifts, Site.given, g]
    simp only [Site.step, g, Option.elim_some]
    split
    · rw [map_eq_pure_bind]
      exact (finish_stays ..).bind fun o k => .pure (by simpa [Site.drifts, Site.given, g, Site.close] using k)
    · exact .pure (by simp [Site.drifts, Site.given, g])
  | _ => exact .of_all _ fun o => rfl

theorem failing_eq : failing shape rates = raid shape rates false fun (_ : Unit) s => s.failed := by
  unfold failing raid
  dsimp only
  congr 1
  funext K St SK q s
  rw [map_eq_pure_bind]
  refine ((steady shape rates false q s).out _ Pure.pure fun o h => by simp [h]).trans (bind_pure _)

end Sylvanite.Pw.Raid
