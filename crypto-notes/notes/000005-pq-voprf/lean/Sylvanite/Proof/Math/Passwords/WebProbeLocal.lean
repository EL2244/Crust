import Sylvanite.Proof.Math.Passwords.WebProbeDefs
import Sylvanite.Proof.Math.Passwords.WebTieBegin
import Sylvanite.Proof.Math.Passwords.WebTieFault
import Sylvanite.Proof.Math.Passwords.WebLin
import Sylvanite.Proof.Math.Passwords.ToolsRun
/-! Steps that read and write only the record of one name (`Local`), and what their values satisfy (`Yields`, `Ends`). -/
namespace Sylvanite.Pw.Probe
open Final Harden Web Account
open Sylvanite.Comp hiding pure
variable {K St SK τ α β : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)} (shape : Bytes → Option Shape)

/-- `p` reads and writes no record but that of `a`. -/
def Local (a : Bytes) (p : Act K St SK α) : Prop := ∀ d r, r a = d.records a →
  p.run { d with records := r } =
    (fun o => (o.1, { o.2 with records := Function.update r a (o.2.records a) })) <$> p.run d

namespace Local
variable {a : Bytes}
theorem desky {p : ∀ {K St SK}, Act K St SK α} (x : Desky @p) : Local a (p : Act K St SK α) := fun d r e => by
  obtain ⟨f, g, l⟩ := x
  have := congrArg (·.2.records) (l d d.records)
  rw [g, g, l, map_pure]
  dsimp only at this ⊢
  rw [this, ← e, Function.update_eq_self]
theorem bind {p : Act K St SK α} {k : α → Act K St SK β} (x : Local a p) (y : ∀ v, Local a (k v)) : Local a (p >>= k) :=
  fun d r e => by
  rw [act_bind, act_bind, x d r e, bind_map_left, map_bind]
  refine bind_congr ?_
  rintro ⟨_ | v, d'⟩
  · rfl
  · dsimp only; rw [y v d' _ (Function.update_self ..)]; simp only [Function.update_idem]
theorem mk (r : Except Why α) : Local a (ExceptT.mk (pure r) : Act K St SK α) := fun d r e => by
  show (pure _ : Hon K St SK _) = pure _; dsimp only; rw [← e, Function.update_eq_self]
theorem pure' (v : α) : Local a (pure v : Act K St SK α) := mk (.ok v)
theorem throw' (v) : Local a (throw v : Act K St SK α) := mk (.error v)
theorem party (p : Party K St SK α) : Local a (party p) := fun d r e => by
  simp only [Web.party, ExceptT.run, Functor.map_map]; rw [← e, Function.update_eq_self]
theorem map {p : Act K St SK α} {f : α → β} (x : Local a p) : Local a (f <$> p) := by
  rw [map_eq_pure_bind]; exact x.bind fun _ => pure' _
theorem lift {p : Act K St SK α} (x : Local a p) : Local a (ExceptT.lift p.run : Act K St SK _) := fun d r e => by
  rw [act_lift, act_lift, x d r e]; simp only [Functor.map_map]
theorem lookup : Local a (lookup a : Act K St SK _) := fun d r e => by
  show pure _ = pure _; dsimp only; rw [e, ← e, Function.update_eq_self]
theorem swap (o n) : Local a (swap a o n : Act K St SK _) := fun d r e => by
  show (pure _ : Hon K St SK _) = pure _
  congr 1
  simp only [e]
  split_ifs <;> simp [← e]
theorem guarded (p : Party K St SK α) : Local a (guarded p) :=
  (desky .read).bind fun _ => (desky (.charged _)).bind fun r => by
    cases r
    · exact (desky (.write _)).bind fun _ => throw' _
    · refine (desky (.write _)).bind fun _ => (party p).lift.bind fun r => ?_
      dsimp only
      split
      · exact mk _
      · exact (desky .back).lift.map.bind fun _ => mk _
theorem heard (r) : Local a (heard r : Act K St SK _) := by
  unfold Account.heard
  split
  · split_ifs; exacts [pure' _, throw' _]
  all_goals exact throw' _
theorem test (w : Web K) (pw n) : Local a (Account.test (St := St) (SK := SK) shape w a pw n) := lookup.bind fun r => by
  split
  · split
    · split_ifs; exacts [(party _).map, (party _).bind fun _ => (party _).map]
    · exact throw' _
  · exact (party _).map
theorem begin (w : Web K) (v : Web.Ask) (e : a = match v with | .enrol a _ | .check a _ | .change a .. => a) :
    Local a (Account.begin (St := St) (SK := SK) shape w v) := by
  unfold Account.begin
  dsimp only
  split_ifs
  · exact throw' _
  refine (desky .ready).bind fun _ => ?_
  cases v <;> subst e
  · refine lookup.bind fun _ => ?_
    split_ifs; exacts [throw' _, (party _).map]
  all_goals exact test _ _ _ _
theorem renew (w : Web K) (n) : Local a (renew (St := St) (SK := SK) shape w n) := (desky .ready).bind fun _ => by
  cases n.handle; exacts [(party _).map, (party _).map]
end Local

/-- Every value that comes out has `P`. -/
structure Yields {ε} (p : ExceptT ε (Hon K St SK) α) (P : α → Prop) : Prop where
  run : Comp.All (fun r => ∀ a, r = .ok a → P a) p.run
structure Ends (p : Act K St SK α) (P : α → Prop) : Prop where
  run : ∀ d, Comp.All (fun o => ∀ a, o.1 = .ok a → P a) (p.run d)

namespace Yields
theorem any (p : Party K St SK α) : Yields p fun _ => True := ⟨.of_forall _ fun _ _ _ => trivial⟩
theorem pure' {a : α} {P} (x : P a) : Yields (pure a : Party K St SK α) P := ⟨.pure _ (by rintro _ ⟨⟩; exact x)⟩
theorem bind {p : Party K St SK α} {k : α → Party K St SK β} {P Q} (x : Yields p P) (y : ∀ a, P a → Yields (k a) Q) :
    Yields (p >>= k) Q := ⟨by
  rw [ExceptT.run_bind]
  refine x.run.bind ?_
  rintro (_ | a) z
  exacts [.pure _ nofun, (y a (z a rfl)).run]⟩
variable (w : Web K)
theorem start (a x r n) : Yields (start (St := St) (SK := SK) shape w a x r n) fun o => o.2.account = a ∧ o.2.record = r :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ => pure' ⟨rfl, rfl⟩
theorem enrol (a pw k) : Yields (enrol (St := St) (SK := SK) shape w a pw k) (·.2.1.account = a) :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ =>
    (start ..).bind fun _ y => pure' y.1
theorem verify (a pw r) : Yields (verify (St := St) (SK := SK) shape w a pw r) (·.2.1.account = a) :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ => (start ..).bind fun _ y => pure' y.1
theorem rekey (o) : Yields (rekey (St := St) (SK := SK) shape w o) (·.2.1.account = o.account) :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => (start ..).bind fun _ y => pure' y.1
theorem verified (p : Waiting St) (s b) : Yields (verified (K := K) (SK := SK) p s b)
    fun o => o.account = p.account ∧ (s = false → o.stale = none) :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => pure' ⟨rfl, by rintro rfl; rfl⟩
end Yields

theorem all_faulty {c : Hon K St SK α} {P} (x : c.All P) (f) : (faulty c f).All fun o => ∀ a ∈ o.1, P a := by
  induction x generalizing f with
  | pure a x => exact .pure _ (by rintro _ ⟨⟩; exact x)
  | sample p k _ ih => exact .sample _ _ fun b e => ih b e f
  | query q k _ ih =>
    cases q <;> simp only [faulty] <;> try split_ifs
    all_goals first | exact .pure _ nofun | exact .query _ _ fun r => ih r _

namespace Ends
theorem any (p : Act K St SK α) : Ends p fun _ => True := ⟨fun _ => .of_forall _ fun _ _ _ => trivial⟩
theorem pure' {a : α} {P} (x : P a) : Ends (pure a : Act K St SK α) P := ⟨fun _ => .pure _ (by rintro _ ⟨⟩; exact x)⟩
theorem throw' (e) {P} : Ends (throw e : Act K St SK α) P := ⟨fun _ => .pure _ nofun⟩
theorem bind {p : Act K St SK α} {k : α → Act K St SK β} {P Q} (x : Ends p P) (y : ∀ a, P a → Ends (k a) Q) :
    Ends (p >>= k) Q := ⟨fun d => by
  rw [act_bind]
  refine (x.run d).bind ?_
  rintro ⟨_ | a, _⟩ z
  exacts [.pure _ nofun, (y a (z a rfl)).run _]⟩
theorem party {p : Party K St SK α} {P} (x : Yields p P) : Ends (party p) P := ⟨fun d => .map ((all_faulty x.run _).mono (by
  rintro ⟨_ | _ | a, _⟩ z _ ⟨⟩
  exact z _ rfl _ rfl))⟩
theorem map {p : Act K St SK α} {f : α → β} {P} (x : Ends p fun a => P (f a)) : Ends (f <$> p) P := by
  rw [map_eq_pure_bind]; exact x.bind fun _ => pure'
theorem guarded {p : Party K St SK α} {P} (x : Yields p P) : Ends (guarded p) P := by
  rw [guarded_split]
  refine (any _).bind fun _ _ => Ends.bind (P := fun r => ∀ a, r = .ok a → P a)
    ⟨fun d => by rw [act_lift]; exact .map (((party x).run d).mono fun _ z _ e => by cases e; exact z)⟩ fun r z => ?_
  have m : Ends (ExceptT.mk (pure r) : Act K St SK α) P := ⟨fun _ => .pure _ z⟩
  unfold settled
  dsimp only
  split
  exacts [m, (any _).bind fun _ _ => m]
def Under (a : Bytes) : Next St → Prop
  | .send _ j => account j = a
  | .passed n => n.account = a
  | .done _ => True
theorem test (w : Web K) (a pw n) : Ends (Account.test (St := St) (SK := SK) shape w a pw n) (Under a) := (any _).bind fun r _ => by
  split
  · split
    · split_ifs; exacts [map (party (.verify ..)), (any _).bind fun _ _ => map (party (.verify ..))]
    · exact throw' _
  · exact map (party (.verify ..))
theorem begin (w : Web K) (v : Web.Ask) {a} (e : a = match v with | .enrol a _ | .check a _ | .change a .. => a) :
    Ends (Account.begin (St := St) (SK := SK) shape w v) (Under a) := by
  unfold Account.begin
  dsimp only
  split_ifs
  · exact throw' _
  refine (any _).bind fun _ _ => ?_
  cases v <;> subst e
  · refine (any _).bind fun _ _ => ?_
    split_ifs; exacts [throw' _, map (party (.enrol ..))]
  all_goals exact test ..
theorem renew (w : Web K) (n) : Ends (renew (St := St) (SK := SK) shape w n) (Under n.account) :=
  (any _).bind fun _ _ => by
    cases n.handle; exacts [map (party (.enrol ..)), map (party (.rekey ..))]
theorem resume (r) (j : Account.Job St) : Ends (Account.resume (K := K) (SK := SK) r j) (Under (account j)) := by
  cases j
  · refine (any _).bind fun _ _ => (guarded (.verified ..)).bind fun o y => ?_
    rename_i new mv _ _
    split
    · refine (any _).bind fun _ _ => ?_
      dsimp only
      cases mv <;> split_ifs <;> first | exact throw' _ | (cases new; exacts [pure' True.intro, pure' y.1])
    · exact throw' _
  · exact (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ => pure' trivial
end Ends

theorem Local.resume (r) (j : Account.Job St) : Local (account j) (Account.resume (K := K) (SK := SK) r j) := by
  cases j
  · refine (heard _).bind fun _ => (guarded _).bind fun o => ?_
    split
    · refine lookup.bind fun _ => ?_
      dsimp only
      split_ifs <;> first | exact throw' _ | exact pure' _
    · exact throw' _
  · exact (heard _).bind fun _ => (guarded _).bind fun _ => (swap _ _).bind fun _ => pure' _

end Sylvanite.Pw.Probe
