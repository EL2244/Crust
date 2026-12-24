import Sylvanite.Proof.Math.Passwords.LimitDefs
import Sylvanite.Spec.Passwords.YardStory
import Sylvanite.Proof.Math.Passwords.LiveWorksHarden
import Sylvanite.Proof.Math.Passwords.WebLin
/-! A story that ends well whenever another does; the steps of the machine when nothing fails. -/
open ENNReal
namespace Sylvanite.Pw
open Final Sylvanite.Comp Lock
variable {K St SK α β : Type}

/-- The same calls, until the second can no longer say yes; the first says yes if the second does. -/
inductive Dom {Q : Type} {A : Q → Type} : Comp Q A Bool → Comp Q A Bool → Prop
  | pure {a b} : (b = true → a = true) → Dom (.pure a) (.pure b)
  | query (q) {k k' : A q → Comp Q A Bool} : (∀ r, Dom (k r) (k' r)) → Dom (.query q k) (.query q k')
  | sample {τ : Type} (p : PMF τ) {k k' : τ → Comp Q A Bool} : (∀ r, Dom (k r) (k' r)) → Dom (.sample p k) (.sample p k')
  | lost {c c'} : c'.All (· = false) → Dom c c'

namespace Dom
variable {Q Q' σ : Type} {A : Q → Type} {A' : Q' → Type}
theorem all_run {c : Comp Q A Bool} (h : c.All (· = false)) (k : ∀ q, σ → PMF (A q × σ)) (s) :
    Pr (c.run k s) (·.1 = true) = 0 := by
  induction h generalizing s with
  | pure a h => simp [run_pure, Privacy.Pr_pure, h]
  | query q _ _ ih => simp only [run_query, pr_bind_ex]; exact le_antisymm ((ex_mono _ fun o _ => (ih _ _).le).trans (by simp [Ex])) zero_le
  | sample p _ _ ih => simp only [run_sample, pr_bind_ex]; exact le_antisymm ((ex_mono _ fun o e => (ih _ e _).le).trans (by simp [Ex])) zero_le
theorem run_le {c d : Comp Q A Bool} (h : Dom c d) (k : ∀ q, σ → PMF (A q × σ)) (s) :
    Pr (d.run k s) (·.1 = true) ≤ Pr (c.run k s) (·.1 = true) := by
  induction h generalizing s with
  | pure h => simp only [run_pure, Privacy.Pr_pure]; split_ifs with a b <;> simp_all
  | query q _ ih => simp only [run_query, pr_bind_ex]; exact ex_mono _ fun o _ => ih _ _
  | sample p _ ih => simp only [run_sample, pr_bind_ex]; exact ex_mono _ fun o _ => ih _ _
  | lost h => exact (all_run h k s).trans_le zero_le
theorem of_mim {R : α → β → Prop} {c : Comp Q A α} {c' : Comp Q A β} {f g} (h : Mim R c c')
    (k : ∀ a b, R a b → Dom (f a) (g b)) : Dom (c >>= f) (c' >>= g) := by
  induction h with
  | pure h => exact k _ _ h
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih
end Dom

open Classical in
noncomputable def verdict (p : Party K St SK Prop) : Hon K St SK Bool := (fun r => decide (r = .ok True)) <$> p.run

structure Top (p q : Party K St SK Prop) : Prop where
  out : Dom (verdict p) (verdict q)
structure Doomed (q : Party K St SK Prop) : Prop where
  out : (verdict q).All (· = false)

theorem verdict_bind (c : Party K St SK α) (f : α → Party K St SK Prop) :
    verdict (c >>= f) = c.run >>= fun r => match r with | .ok a => verdict (f a) | .error _ => Pure.pure false := by
  simp only [verdict, ExceptT.run_bind, map_bind]
  refine bind_congr ?_
  rintro (_ | _)
  exacts [congrArg Comp.pure (by simp), rfl]

theorem Doomed.bind {c : Party K St SK α} {f} (h : ∀ a, Doomed (f a)) : Doomed (c >>= f) := ⟨by
  rw [verdict_bind]
  induction c.run with
  | pure r => cases r; exacts [.pure _ rfl, (h _).out]
  | query q k ih => exact .query _ _ ih
  | sample p k ih => exact .sample _ _ fun b _ => ih b⟩
theorem Doomed.pure {x : Prop} (h : ¬ x) : Doomed (pure x : Party K St SK Prop) := ⟨.pure _ (by simp [h])⟩
theorem Doomed.throw {e} {f : α → Party K St SK Prop} : Doomed ((throw e : Party K St SK α) >>= f) := ⟨.pure _ (by simp)⟩
theorem Top.lost {p q : Party K St SK Prop} (h : Doomed q) : Top p q := ⟨.lost h.out⟩
theorem Top.pure {x y : Prop} (h : y → x) : Top (pure x : Party K St SK Prop) (pure y) := ⟨.pure (by simpa using h)⟩
theorem Top.twin {R : α → β → Prop} {c : Party K St SK α} {c' f g} (h : Twin R c c') (k : ∀ a b, R a b → Top (f a) (g b)) :
    Top (c >>= f) (c' >>= g) := ⟨by
  rw [verdict_bind, verdict_bind]
  refine .of_mim h.out ?_
  rintro (_ | a) (_ | b) x
  exacts [.pure id, x.elim, x.elim, (k a b x).out]⟩
theorem Top.step {P : α → Prop} {c : Party K St SK α} {f g} (h : Post P c) (k : ∀ a, P a → Top (f a) (g a)) :
    Top (c >>= f) (c >>= g) := .twin h (by rintro a _ ⟨rfl, x⟩; exact k a x)

theorem Works.top {Leak} {S : Scheme Bytes H Leak} {hard cs ε} {p q : Story} (h : ∀ ks, Top (p (K := S.CK) (St := S.St) (SK := S.SK) ks) (q ks))
    (w : Works S hard cs q ε) : Works S hard cs p ε := by
  refine le_trans ?_ w
  have t : Top (onNew (K := S.CK) (St := S.St) (SK := S.SK) cs p) (onNew cs q) := .step (.any _) fun ks _ => h ks
  have e (x : Story) : (told cs x).play (M := rom Bytes H) S hard (Pure.pure ()) =
      (rom Bytes H).run (Prod.fst <$> Model.hon ((verdict (onNew cs x)).sim (world S hard) [])) := by
    rw [Game.play, map_eq_pure_bind]; rfl
  have f (x : PMF Bool) : x false = 1 - x true := by
    have := x.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at this
    exact ENNReal.eq_sub_of_add_eq (x.apply_ne_top _) (by rw [add_comm]; exact this)
  rw [f, f, e, e]
  refine tsub_le_tsub_left ?_ _
  simp only [Model.run, ← pr_true_eq, pr_bind_ex, Privacy.Pr_map]
  refine ex_mono _ fun u _ => ?_
  simp only [Model.hon, run_map, Privacy.Pr_map, run_subst, run_sim]
  exact t.out.run_le _ _

namespace Yard
open Harden Web Account Limit
variable {r : Rate} {now t₀ t₁ : ℕ} {s : Home}

theorem faulty_none (c : Hon K St SK α) : faulty c [] = (some ·, []) <$> c := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  | query q k ih => rcases q with _ | _ | _ | _ <;> exact congrArg (Comp.query _) (funext ih)

theorem party_calm (p : Party K St SK α) {d : Desk} (h : d.faults = []) :
    (party p).run d = (fun o => (o.mapError some, d)) <$> p.run := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := d
  cases h
  exact (congrArg _ (faulty_none _)).trans (Functor.map_map ..)

variable (r now s) in
/-- The desk of a step when the ledger has a unit. -/
def desk₀ : Desk := ⟨r, now, [some s.ledger, some 0, some (max s.ledger now + r.every), some 0], .works, .works, [], s.records, [], false⟩

variable (W : Window (r, r) t₀ t₁) (h₁ : now ≤ t₁) (f : Holds r s.ledger 1 now)
include W h₁ f

theorem charge_ok : charge (r, r) (s.ledger, s.ledger) 1 now = .ok (max s.ledger now + r.every, max s.ledger now + r.every) :=
  (charge_iff W h₁).2 ⟨f, f, by simp⟩

theorem act_eq (p : Act K St SK (Next St)) : act r now p s = ExceptT.mk ((fun o => (o.1.mapError (·.getD .oprf)).map
    (·, { s with ledger := o.2.written.getLastD s.ledger, records := o.2.records })) <$> p.run (desk₀ r now s)) := by
  simp only [act, holding, charge_ok W h₁ f]
  show (_ <$> p.run _) >>= _ = _ <$> p.run _
  rw [bind_map_left, map_eq_pure_bind]
  refine bind_congr ?_
  rintro ⟨_ | _, _⟩ <;> rfl

variable (r now s) in
def desk₁ : Desk := { desk₀ r now s with ledger := [some (max s.ledger now + r.every), some 0], written := [s.ledger] }

theorem ready_calm (k : Unit → Act K St SK α) : (ready >>= k).run (desk₀ r now s) = (k ()).run (desk₁ r now s) := by
  simp only [ready, bind_assoc, act_bind]
  simp only [Web.read, charged, Web.write, ExceptT.run, desk₀, pure_bind, List.head?_cons, Option.join_some, Option.elim,
    charge_ok W h₁ f]
  rfl

theorem first_eq {p : Act K St SK (Next St)} {c : Party K St SK α} {g : α → Next St}
    (e : p.run (desk₀ r now s) = (g <$> party c).run (desk₁ r now s)) : act r now p s = (fun o => (g o, s)) <$> c := by
  rw [act_eq W h₁ f, e, ← bind_pure_comp g (party c), act_bind, party_calm _ rfl, bind_map_left]
  refine (map_bind ..).trans (bind_congr ?_)
  rintro (_ | _) <;> rfl

theorem guarded_calm (p : Party K St SK α) (k : α → Act K St SK β) : ∃ e : Err → Desk,
    (Web.guarded p >>= k).run (desk₀ r now s) = p.run >>= fun o => match o with
      | .ok a => (k a).run { desk₀ r now s with ledger := [], written := [max s.ledger now + r.every, max s.ledger now + r.every - r.every] }
      | .error x => Pure.pure (.error (some x), e x) := by
  refine ⟨fun x => if x = .badServer then { desk₀ r now s with
      ledger := [some (max s.ledger now + r.every), some 0], written := [max s.ledger now + r.every] }
    else { desk₀ r now s with ledger := [], written := [max s.ledger now + r.every, max s.ledger now + r.every - r.every] }, ?_⟩
  have e : reserved.run (desk₀ r now s) = (Pure.pure (.ok (), { desk₀ r now s with
      ledger := [some (max s.ledger now + r.every), some 0], written := [max s.ledger now + r.every] }) : Hon K St SK _) := by
    simp only [reserved, act_bind]
    simp only [Web.read, charged, Web.write, ExceptT.run, desk₀, pure_bind, List.head?_cons, Option.join_some, Option.elim,
      charge_ok W h₁ f]
    rfl
  rw [guarded_split, bind_assoc, act_bind, e, pure_bind]
  dsimp only
  rw [bind_assoc, act_bind, act_lift, party_calm _ rfl, Functor.map_map, bind_map_left]
  refine bind_congr ?_
  rintro ((_|_|_|_|_|_|_|_) | _) <;> rfl

theorem set_eq {resp old secret} {p : Waiting St} (l : List.length resp < 2 ^ 23) (h : s.records p.account = old) :
    act r now (resume (.ok resp) (.set p secret old)) s = (fun e => (.done secret,
      { s with ledger := max s.ledger now, records := Function.update s.records p.account (some e) })) <$>
        (enrolled p secret resp : Party K St SK _) := by
  obtain ⟨e, g⟩ := guarded_calm W h₁ f (enrolled p secret resp : Party K St SK _)
    (fun x => Web.swap p.account old x >>= fun _ => (Pure.pure (.done secret) : Act K St SK (Next St)))
  rw [act_eq W h₁ f]
  simp only [resume, heard, l, if_true, pure_bind]
  rw [g]
  refine (map_bind ..).trans (bind_congr ?_)
  rintro (_ | _)
  · rfl
  · simp only [act_bind]
    simp [Web.swap, ExceptT.run, desk₀, h, Except.map, Except.mapError]
    rfl

theorem check_eq {resp old new moves} {p : Waiting St} (l : List.length resp < 2 ^ 23) (h : s.records p.account = some old) :
    act r now (resume (.ok resp) (.check p (some old) new moves)) s = (fun o => (new.elim (.done o.secret) fun pw =>
      .passed ⟨o.account, pw, if moves then some o.handle else none, o.stale, o.secret, old⟩,
      { s with ledger := max s.ledger now })) <$> (verified p moves resp : Party K St SK _) := by
  obtain ⟨e, g⟩ := guarded_calm W h₁ f (verified p moves resp : Party K St SK _)
    (fun o => lookup p.account >>= fun x => if x ≠ some old then fail .conflict >>= fun _ : Unit => Pure.pure (new.elim (.done o.secret) fun pw =>
      .passed ⟨o.account, pw, if moves then some o.handle else none, o.stale, o.secret, old⟩) else (Pure.pure (new.elim (.done o.secret) fun pw =>
      .passed ⟨o.account, pw, if moves then some o.handle else none, o.stale, o.secret, old⟩) : Act K St SK (Next St)))
  rw [act_eq W h₁ f]
  simp only [resume, heard, l, if_true, pure_bind]
  rw [g]
  refine (map_bind ..).trans (bind_congr ?_)
  rintro (_ | _)
  · rfl
  · simp only [act_bind]
    simp [lookup, ExceptT.run, desk₀, h, Except.map, Except.mapError]
    rfl

variable {shape : Bytes → Option Shape} {w : Web K} {a pw : Bytes} (ha : a.length < 2 ^ 20) (hp : pw.length < 2 ^ 20)

theorem renew_eq (n) : act r now (renew shape w n) s = (fun o => (.send o.1 (.set o.2.1 o.2.2 (some n.old)), s)) <$>
    (n.handle.elim (enrol shape w n.account n.pw (some n.secret))
      fun x => rekey shape w ⟨n.secret, n.account, x, n.stale⟩ : Party K St SK _) :=
  first_eq W h₁ f ((ready_calm W h₁ f _).trans (by cases n.handle <;> rfl))

include ha hp
theorem enrol_eq (h : s.records a = none) : act r now (begin shape w (.enrol a pw)) s =
    (fun o => (.send o.1 (.set o.2.1 o.2.2 none), s)) <$> (enrol shape w a pw none : Party K St SK _) := by
  refine first_eq W h₁ f ?_
  simp only [begin, List.any_cons, List.any_nil, not_le.2 ha, not_le.2 hp, decide_false, Bool.or_self, Bool.false_eq_true, if_false]
  rw [ready_calm W h₁ f, act_bind]
  simp only [lookup, ExceptT.run, desk₁, desk₀, h, pure_bind]
  rfl

omit W h₁ f ha hp in
theorem test_run {new e x} (h : s.records a = some e) (hx : Record.read.all e = .ok x)
    (hk : ((w.key :: w.older).lookup x.kref).isSome) : (test shape w a pw new : Act K St SK _).run (desk₁ r now s) =
    ((fun o => Next.send o.1 (.check o.2.1 (some e) (new.or (if o.2.2 then some pw else none)) new.isNone)) <$>
      party (verify shape w a pw (some e))).run (desk₁ r now s) := by
  rw [Account.test, act_bind]
  simp only [lookup, ExceptT.run, desk₁, desk₀, h, pure_bind, hx, hk, if_true]

theorem test_eq {new : Option Bytes} {e x} (hn : ∀ y ∈ new, List.length y < 2 ^ 20) (h : s.records a = some e) (hx : Record.read.all e = .ok x)
    (hk : ((w.key :: w.older).lookup x.kref).isSome) :
    act r now (begin shape w (new.elim (.check a pw) (.change a pw))) s =
    (fun o => (.send o.1 (.check o.2.1 (some e) (new.or (if o.2.2 then some pw else none)) new.isNone), s)) <$>
      (verify shape w a pw (some e) : Party K St SK _) := by
  refine first_eq W h₁ f (.trans ?_ (test_run h hx hk))
  cases new with
  | none =>
    simp only [Option.elim, begin, List.any_cons, List.any_nil, not_le.2 ha, not_le.2 hp, decide_false, Bool.or_self, Bool.false_eq_true, if_false]
    exact ready_calm W h₁ f _
  | some y =>
    simp only [Option.elim, begin, List.any_cons, List.any_nil, not_le.2 ha, not_le.2 hp, not_le.2 (hn y rfl), decide_false, Bool.or_self,
      Bool.false_eq_true, if_false]
    exact ready_calm W h₁ f _

end Yard
end Sylvanite.Pw
