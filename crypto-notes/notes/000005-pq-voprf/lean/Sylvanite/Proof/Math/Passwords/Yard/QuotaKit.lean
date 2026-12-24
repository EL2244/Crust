import Sylvanite.Spec.Passwords.YardQuota
import Sylvanite.Proof.Math.Passwords.RaidMeter
import Sylvanite.Proof.Math.Passwords.HardenRogueWp
import Sylvanite.Proof.Math.Passwords.WebLin
/-! What the steps of the machine do with handles and with the store. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web Account
open Sylvanite.Comp hiding pure
variable {K St SK α β : Type} {f : Bytes → Block} (shape : Bytes → Option Shape)

/-- Every value that comes out has `P`. -/
def Gives (f : Bytes → Block) (p : Party K St SK α) (P : α → Prop) : Prop := Under f (fun r => ∀ a, r = .ok a → P a) p.run

namespace Gives
theorem any (p : Party K St SK α) : Gives f p fun _ => True := (Under.any f _).mono fun _ _ _ _ => trivial
theorem pure' {a : α} {P} (x : P a) : Gives f (pure a : Party K St SK α) P := by rintro _ ⟨⟩; exact x
theorem bind {p : Party K St SK α} {k : α → Party K St SK β} {P Q} (x : Gives f p P) (y : ∀ a, P a → Gives f (k a) Q) :
    Gives f (p >>= k) Q := by
  unfold Gives
  rw [ExceptT.run_bind]
  refine SP.bind x ?_
  rintro (_ | a) z
  exacts [SP.pure' nofun, y a (z a rfl)]
theorem lift (x : Except Err α) : Gives f (lift x : Party K St SK α) (x = .ok ·) := fun _ e => e
theorem rand (n) : Gives f (rand n : Party K St SK _) (·.length = n) := ⟨le_rfl, fun _ e => by rintro _ ⟨⟩; exact e⟩
variable (w : Web K)
theorem start (a x r n) : Gives f (start (St := St) (SK := SK) shape w a x r n) fun o =>
    o.2.account = a ∧ o.2.record = r ∧ tag "harden" w.tenant r.handle = .ok o.2.tag :=
  (any _).bind fun _ _ => (lift _).bind fun _ e => (any _).bind fun _ _ => (any _).bind fun _ _ => pure' ⟨rfl, rfl, e⟩
theorem enrol (a pw k) : Gives f (enrol (St := St) (SK := SK) shape w a pw k) (·.2.1.record.handle.length = 32) :=
  (any _).bind fun _ _ => (rand _).bind fun _ e => (any _).bind fun _ _ => (any _).bind fun _ _ =>
    (start ..).bind fun _ y => pure' (y.2.1 ▸ e)
theorem rekey (o) : Gives f (rekey (St := St) (SK := SK) shape w o) (·.2.1.record.handle = o.handle) :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => (start ..).bind fun _ y => pure' (y.2.1 ▸ rfl)
theorem verify (a pw b) : Gives f (verify (St := St) (SK := SK) shape w a pw (some b)) fun o =>
    Record.read.all b = .ok o.2.1.record ∧ tag "harden" w.tenant o.2.1.record.handle = .ok o.2.1.tag :=
  (any _).bind fun _ _ => (lift _).bind fun _ e => (any _).bind fun _ _ => (start ..).bind fun _ y =>
    pure' (by dsimp only; rw [y.2.1]; exact ⟨e, y.2.2⟩)
theorem verified (p : Waiting St) (s b) : Gives f (verified (K := K) (SK := SK) p s b) (·.handle = p.record.handle) :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => pure' rfl
theorem enrolled (p : Waiting St) (s b) : Gives f (enrolled (K := K) (SK := SK) p s b)
    fun y => ∃ e, Record.bytes { p.record with envelope := e } = .ok y :=
  (any _).bind fun _ _ => (any _).bind fun e _ => fun _ x => ⟨e, x⟩
theorem web (c : Cfg) (keys) : Gives f (c.web keys : Party K St SK _) (·.tenant = c.tenant) :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => pure' rfl
end Gives

theorem under_faulty {c : Hon K St SK α} {P} (x : Under f P c) (l) : Under f (fun o => ∀ a ∈ o.1, P a) (faulty c l) := by
  induction c generalizing l with
  | pure a => rintro _ ⟨⟩; exact x
  | sample p k ih => exact fun b e => ih b (x b e) l
  | query q k ih =>
    cases q <;> simp only [faulty] <;> try split_ifs
    all_goals first | exact SP.pure' nofun | exact ⟨le_rfl, fun r e => ih r (x.2 r e) _⟩

/-- On the records `ρ`, the step writes none, and its value has `P`. -/
def Reads (f : Bytes → Block) (ρ : Bytes → Option Bytes) (p : Act K St SK α) (P : α → Prop) : Prop :=
  ∀ d, d.records = ρ → d.stored = false →
    Under f (fun o => o.2.records = ρ ∧ o.2.stored = false ∧ ∀ a, o.1 = .ok a → P a) (p.run d)

namespace Reads
variable {ρ : Bytes → Option Bytes}
theorem mk {r : Except Why α} {P} (x : ∀ a, r = .ok a → P a) : Reads f ρ (ExceptT.mk (pure r) : Act K St SK α) P :=
  fun _ a b => ⟨a, b, x⟩
theorem pure' {a : α} {P} (x : P a) : Reads f ρ (pure a : Act K St SK α) P := mk (by rintro _ ⟨⟩; exact x)
theorem throw' (e) {P} : Reads f ρ (throw e : Act K St SK α) P := mk nofun
theorem bind {p : Act K St SK α} {k : α → Act K St SK β} {P Q} (x : Reads f ρ p P) (y : ∀ a, P a → Reads f ρ (k a) Q) :
    Reads f ρ (p >>= k) Q := fun d a b => by
  rw [act_bind]
  refine SP.bind (x d a b) ?_
  rintro ⟨_ | v, _⟩ z
  exacts [SP.pure' ⟨z.1, z.2.1, nofun⟩, y v (z.2.2 v rfl) _ z.1 z.2.1]
theorem map {p : Act K St SK α} {g : α → β} {P Q} (x : Reads f ρ p P) (y : ∀ a, P a → Q (g a)) : Reads f ρ (g <$> p) Q := by
  rw [map_eq_pure_bind]; exact x.bind fun a z => pure' (y a z)
theorem lift {p : Act K St SK α} {P} (x : Reads f ρ p P) :
    Reads f ρ (ExceptT.lift p.run : Act K St SK _) fun r => ∀ a, r = .ok a → P a := fun d a b => by
  rw [act_lift]; exact SP.map (x d a b) fun _ z => ⟨z.1, z.2.1, by rintro _ ⟨⟩; exact z.2.2⟩
theorem party {p : Party K St SK α} {P} (x : Gives f p P) : Reads f ρ (party p) P := fun d a b =>
  SP.map (under_faulty x d.faults) (by
    rintro ⟨_ | _ | v, _⟩ z
    exacts [⟨a, b, nofun⟩, ⟨a, b, nofun⟩, ⟨a, b, by rintro _ ⟨⟩; exact z _ rfl _ rfl⟩])
theorem read : Reads f ρ (read : Act K St SK _) fun _ => True := fun _ a b => ⟨a, b, fun _ _ => trivial⟩
theorem write (x) : Reads f ρ (write x : Act K St SK _) fun _ => True := fun _ a b => ⟨a, b, fun _ _ => trivial⟩
theorem charged (x) : Reads f ρ (charged x : Act K St SK _) fun _ => True := fun _ a b => ⟨a, b, fun _ _ => trivial⟩
theorem get' : Reads f ρ (get : Act K St SK _) fun _ => True := fun _ a b => ⟨a, b, fun _ _ => trivial⟩
theorem lookup (x) : Reads f ρ (lookup x : Act K St SK _) fun o => o = ρ x ∨ o = (ρ x).map fun _ => [] := fun d a b =>
  ⟨a, b, by subst a; cases d.get <;> rintro _ ⟨⟩ <;> simp⟩
theorem ready : Reads f ρ (ready : Act K St SK _) fun _ => True :=
  read.bind fun _ _ => (charged _).bind fun r _ => (write _).bind fun _ _ => by cases r; exacts [throw' _, pure' trivial]
theorem guarded {p : Party K St SK α} {P} (x : Gives f p P) : Reads f ρ (guarded p) P :=
  read.bind fun _ _ => (charged _).bind fun r _ => by
    cases r
    · exact (write _).bind fun _ _ => throw' _
    refine (write _).bind fun _ _ => (party x).lift.bind fun r z => ?_
    dsimp only
    split
    · exact mk z
    · exact ((read.bind fun _ _ => get'.bind fun _ _ => write _).lift.map (Q := fun _ => True) fun _ _ => trivial).bind
        fun _ _ => mk z
theorem heard (r) : Reads f ρ (heard r : Act K St SK _) fun _ => True := by
  unfold Account.heard
  split
  · split_ifs; exacts [pure' trivial, throw' _]
  all_goals exact throw' _
end Reads

theorem handle_eq {r r' : Record} {y} (h : r.bytes = .ok y) (l : r.handle.length = 32) (h' : Record.read.all y = .ok r') :
    r'.handle = r.handle := by
  obtain ⟨l', -, -, h'⟩ := Record.read_eq_ok.1 h'
  unfold Record.bytes put8 at h h'
  split_ifs at h h' with a b <;> cases h <;> try cases h'
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq, List.cons_append, List.cons.injEq,
    List.append_assoc, true_and] at h'
  have e : r'.kref.length = r.kref.length := by
    have := congrArg BitVec.toNat h'.1
    simp at this; omega
  exact (List.append_inj (List.append_inj h'.2 e).2 (l'.trans l.symm)).1

end Sylvanite.Pw.Yard
