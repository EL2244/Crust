import Sylvanite.Spec.Passwords.PorterRules
import Sylvanite.Proof.Math.Passwords.WebLin
import Sylvanite.Proof.Math.Passwords.ToolsRun
import Sylvanite.Proof.Math.Passwords.HardenRogueWp
import Sylvanite.Proof.Math.Passwords.Meter
/-! The machine keeps the rules. -/
namespace Sylvanite.Pw.Rules
open Final Final.Model Harden Web Account Probe
open Sylvanite.Comp hiding pure
variable {K St SK α β : Type} (shape : Bytes → Option Shape)

structure Gives (p : Party K St SK α) (P : α → Prop) : Prop where
  run : Comp.All (fun r => ∀ a, r = .ok a → P a) p.run

namespace Gives
theorem any (p : Party K St SK α) : Gives p fun _ => True := ⟨.of_forall _ fun _ _ _ => trivial⟩
theorem pure' {a : α} {P} (x : P a) : Gives (pure a : Party K St SK α) P := ⟨.pure _ (by rintro _ ⟨⟩; exact x)⟩
theorem bind {p : Party K St SK α} {k : α → Party K St SK β} {P Q} (x : Gives p P) (y : ∀ a, P a → Gives (k a) Q) :
    Gives (p >>= k) Q := ⟨by
  rw [ExceptT.run_bind]
  refine x.run.bind ?_
  rintro (_ | a) z
  exacts [.pure _ nofun, (y a (z a rfl)).run]⟩
variable (w : Web K)
theorem start (a x r n) : Gives (start (St := St) (SK := SK) shape w a x r n) fun o =>
    o.2.account = a ∧ o.2.record = r ∧ r.handle <+: o.1 :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ =>
    pure' ⟨rfl, rfl, by rw [List.append_assoc]; exact List.prefix_append ..⟩
theorem enrol (a pw k) : Gives (enrol (St := St) (SK := SK) shape w a pw k) fun o => o.2.1.account = a ∧ ∀ x ∈ k, o.2.2 = x :=
  Gives.bind (P := fun s => ∀ x ∈ k, s = x) (by cases k; exacts [⟨.of_forall _ fun _ _ _ => nofun⟩, pure' (by rintro _ ⟨⟩; rfl)])
    fun _ z => (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ =>
    (start ..).bind fun _ y => pure' ⟨y.1, z⟩
theorem rekey (o) : Gives (rekey (St := St) (SK := SK) shape w o) fun x =>
    x.2.1.account = o.account ∧ x.2.1.record.handle = o.handle ∧ o.handle <+: x.1 ∧ x.2.2 = o.secret :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => (start ..).bind fun _ y => pure' ⟨y.1, by rw [y.2.1]; rfl, y.2.2, rfl⟩
theorem verify (a pw r) : Gives (verify (St := St) (SK := SK) shape w a pw r) fun o =>
    o.2.1.account = a ∧ ∀ b ∈ r, Record.read.all b = .ok o.2.1.record :=
  (any _).bind fun _ _ => Gives.bind (P := fun x => ∀ b ∈ r, Record.read.all b = .ok x)
    (by cases r; exacts [pure' nofun, ⟨.pure _ (by rintro _ e _ ⟨⟩; exact e)⟩])
    fun _ z => (any _).bind fun _ _ => (start ..).bind fun _ y => pure' ⟨y.1, y.2.1 ▸ z⟩
theorem verified (p : Waiting St) (s b) : Gives (verified (K := K) (SK := SK) p s b)
    fun o => o.account = p.account ∧ o.handle = p.record.handle :=
  (any _).bind fun _ _ => (any _).bind fun _ _ => pure' ⟨rfl, rfl⟩
theorem enrolled (p : Waiting St) (s b) : Gives (enrolled (K := K) (SK := SK) p s b) (Made p) :=
  (any _).bind fun _ _ => (any _).bind fun e _ => ⟨.pure _ fun _ x => ⟨e, x⟩⟩
end Gives

theorem all_faulty {c : Hon K St SK α} {P} (x : c.All P) (f) : (faulty c f).All fun o => ∀ a ∈ o.1, P a := by
  induction x generalizing f with
  | pure a x => exact .pure _ (by rintro _ ⟨⟩; exact x)
  | sample p k _ ih => exact .sample _ _ fun b e => ih b e f
  | query q k _ ih =>
    cases q <;> simp only [faulty] <;> try split_ifs
    all_goals first | exact .pure _ nofun | exact .query _ _ fun r => ih r _

/-- On the records `R`, the step writes none and its value has `P`. -/
structure Reads (R : Bytes → Option Bytes) (p : Act K St SK α) (P : α → Prop) : Prop where
  run : ∀ d, d.records = R → Comp.All (fun o => o.2.records = R ∧ ∀ a, o.1 = .ok a → P a) (p.run d)

namespace Reads
variable {R : Bytes → Option Bytes}
theorem mk' {r : Except Why α} {P} (x : ∀ a, r = .ok a → P a) : Reads R (ExceptT.mk (pure r) : Act K St SK α) P :=
  ⟨fun _ e => .pure _ ⟨e, x⟩⟩
theorem pure' {a : α} {P} (x : P a) : Reads R (pure a : Act K St SK α) P := mk' (by rintro _ ⟨⟩; exact x)
theorem mono {p : Act K St SK α} {P Q} (x : Reads R p P) (y : ∀ a, P a → Q a) : Reads R p Q :=
  ⟨fun d e => (x.run d e).mono fun _ z => ⟨z.1, fun a e => y a (z.2 a e)⟩⟩
theorem throw' (e) {P} : Reads R (throw e : Act K St SK α) P := mk' nofun
theorem bind {p : Act K St SK α} {k : α → Act K St SK β} {P Q} (x : Reads R p P) (y : ∀ a, P a → Reads R (k a) Q) :
    Reads R (p >>= k) Q := ⟨fun d e => by
  rw [act_bind]
  refine (x.run d e).bind ?_
  rintro ⟨_ | a, _⟩ z
  exacts [.pure _ ⟨z.1, nofun⟩, (y a (z.2 a rfl)).run _ z.1]⟩
theorem party {p : Party K St SK α} {P} (x : Gives p P) : Reads R (party p) P := ⟨fun d e => .map ((all_faulty x.run _).mono (by
  rintro ⟨_ | _ | a, _⟩ z <;> refine ⟨e, ?_⟩ <;> rintro _ ⟨⟩
  exact z _ rfl _ rfl))⟩
theorem map {p : Act K St SK α} {f : α → β} {P} (x : Reads R p fun a => P (f a)) : Reads R (f <$> p) P := by
  rw [map_eq_pure_bind]; exact x.bind fun _ => pure'
theorem lift {p : Act K St SK α} {P} (x : Reads R p P) :
    Reads R (ExceptT.lift p.run : Act K St SK _) fun r => ∀ a, r = .ok a → P a :=
  ⟨fun d e => by rw [act_lift]; exact .map ((x.run d e).mono fun _ z => ⟨z.1, fun _ e => by cases e; exact z.2⟩)⟩
theorem read : Reads R (read : Act K St SK _) fun _ => True := ⟨fun _ e => .pure _ ⟨e, fun _ _ => trivial⟩⟩
theorem write (x) : Reads R (write x : Act K St SK _) fun _ => True := ⟨fun _ e => .pure _ ⟨e, fun _ _ => trivial⟩⟩
theorem charged (x) : Reads R (charged x : Act K St SK _) fun _ => True := ⟨fun _ e => .pure _ ⟨e, fun _ _ => trivial⟩⟩
theorem get' : Reads R (get : Act K St SK _) fun _ => True := ⟨fun _ e => .pure _ ⟨e, fun _ _ => trivial⟩⟩
theorem ready : Reads R (ready : Act K St SK _) fun _ => True :=
  read.bind fun _ _ => (charged _).bind fun r _ => (write _).bind fun _ _ => by cases r; exacts [throw' _, pure' trivial]
theorem lookup (a) : Reads R (lookup a : Act K St SK _) fun r => r = R a ∨ r = some [] := ⟨fun d e => .pure _ ⟨e, by
  subst e
  cases d.get <;> rintro _ ⟨⟩
  · exact .inl rfl
  · cases d.records a; exacts [.inl rfl, .inr rfl]⟩⟩
theorem guarded {p : Party K St SK α} {P} (x : Gives p P) : Reads R (guarded p) P :=
  read.bind fun _ _ => (charged _).bind fun r _ => by
    cases r
    · exact (write _).bind fun _ _ => throw' _
    · refine (write _).bind fun _ _ => (party x).lift.bind fun r z => ?_
      dsimp only
      split
      · exact mk' z
      · exact Reads.bind (P := fun _ => True)
          (map ((read.bind fun _ _ => get'.bind fun _ _ => write _).lift.mono fun _ _ => trivial)) fun _ _ => mk' z
theorem heard (r) : Reads R (heard r : Act K St SK _) fun _ => r.isOk := by
  unfold Account.heard
  split
  · split_ifs; exacts [pure' rfl, throw' _]
  all_goals exact throw' _
end Reads

/-- What holds of a waiting call and of a renewal with the aim `a`. -/
def JobOk (a : Aim) : Account.Job St → Prop
  | .check p record new moves => ∀ b ∈ record, Record.read.all b = .ok p.record ∧ (a = .check → moves) ∧ ∀ x, a = .change x → new = some x ∧ moves = false
  | .set p _ old => a = .check → ∃ b ∈ old, HandleOf b p.record.handle
def RenewalOk (a : Aim) (n : Renewal) : Prop := a = .check → ∃ h ∈ n.handle, HandleOf n.old h

variable {R : Bytes → Option Bytes} (w : Web K)

def Begun (R : Bytes → Option Bytes) (x : Aim) (a : Bytes) (o : Next St) : Prop :=
  ∃ m j, o = .send m j ∧ account j = a ∧ JobOk x j ∧ Fits (R a) x j

theorem test_reads (a pw n) {x} (h₁ : x = .check → n = none) (h₂ : ∀ y, x = .change y → n = some y) (h₃ : x ≠ .enrol) :
    Reads R (Account.test (St := St) (SK := SK) shape w a pw n) (Begun R x a) := (Reads.lookup _).bind fun r hr => by
  have fits {p : Waiting St} {record new moves} (h : ∀ b ∈ record, R a = some b ∧ Record.read.all b = .ok p.record) :
      Fits (R a) x (.check p record new moves) := by cases x; exacts [absurd rfl h₃, h, h]
  have closed (r) : Reads R ((fun o => Next.send o.1 (.check o.2.1 none none false)) <$>
      party (verify (St := St) (SK := SK) shape w a pw r)) (Begun R x a) :=
    .map ((Reads.party (.verify ..)).mono fun _ z => ⟨_, _, rfl, z.1, nofun, fits nofun⟩)
  split
  · split
    · split_ifs
      · refine .map ((Reads.party (.verify ..)).mono fun _ z => ⟨_, _, rfl, z.1, ?_, fits ?_⟩) <;> rintro _ ⟨⟩
        · exact ⟨z.2 _ rfl, fun e => by rw [h₁ e]; rfl, fun y e => by rw [h₂ y e]; exact ⟨rfl, rfl⟩⟩
        · exact ⟨(hr.resolve_right (by rintro ⟨⟩; cases z.2 _ rfl)).symm, z.2 _ rfl⟩
      · exact (Reads.party (.any _)).bind fun _ _ => closed _
    · exact .throw' _
  · exact closed _

theorem begin_reads (v) : Reads R (Account.begin (St := St) (SK := SK) shape w v) fun o =>
    ∃ a, some a = (Event.visit v).name ∧ Begun R (aim v) a o := by
  unfold Account.begin
  dsimp only
  split_ifs
  · exact .throw' _
  refine Reads.ready.bind fun _ _ => ?_
  cases v
  · refine (Reads.lookup _).bind fun l hl => ?_
    split_ifs with c
    · exact .throw' _
    obtain rfl : l = none := by simpa using c
    exact .map ((Reads.party (.enrol ..)).mono fun _ z => ⟨_, rfl, _, _, rfl, z.1, nofun, (hl.resolve_right nofun).symm, rfl⟩)
  · exact (test_reads shape w _ _ _ (x := .check) (fun _ => rfl) nofun nofun).mono fun _ z => ⟨_, rfl, z⟩
  · exact (test_reads shape w _ _ _ (x := .change _) nofun (by rintro _ ⟨⟩; rfl) nofun).mono fun _ z => ⟨_, rfl, z⟩

theorem renew_reads {x n} (h : RenewalOk x n) : Reads R (Account.renew (St := St) (SK := SK) shape w n) fun o =>
    ∃ m p, o = .send m (.set p n.secret (some n.old)) ∧ p.account = n.account ∧
      (x = .check → HandleOf n.old p.record.handle ∧ HandleOf n.old (m.take 32)) :=
  Reads.ready.bind fun _ _ => by
    rcases e : n.handle with _ | hd
    · refine .map ((Reads.party (.enrol ..)).mono fun o z => ⟨_, _, by rw [z.2 _ rfl], z.1, fun c => ?_⟩)
      obtain ⟨_, y, -⟩ := h c; rw [e] at y; cases y
    · refine .map ((Reads.party (.rekey ..)).mono fun o z => ⟨_, _, by rw [z.2.2.2], z.1, fun c => ?_⟩)
      obtain ⟨_, y, r, hr, u⟩ := h c
      rw [e] at y; cases y
      obtain ⟨t, ht⟩ := z.2.2.1
      exact ⟨⟨r, hr, u.trans z.2.1.symm⟩, r, hr, by
        rw [← ht, List.take_left' (u ▸ (Record.read_eq_ok.1 hr).1)]; exact u⟩

theorem check_reads {x} {p : Waiting St} {record new moves} (h : JobOk x (.check p record new moves)) (r) :
    Reads R (Account.resume (K := K) (SK := SK) r (.check p record new moves)) fun o => r.isOk ∧ record.isSome ∧ R p.account = record ∧
      ((∃ k, o = .done k ∧ new = none) ∨ ∃ n, o = .passed n ∧ RenewalOk x n ∧ n.account = p.account ∧ some n.pw = new ∧
        some n.old = record ∧ (moves = false → n.handle = none) ∧ (x = .check → n.handle = some p.record.handle)) :=
  (Reads.heard _).bind fun _ hr => (Reads.guarded (.verified ..)).bind fun o y => by
    rcases record with _ | b
    · exact .throw' _
    refine (Reads.lookup _).bind fun l z => ?_
    dsimp only
    by_cases c : l ≠ some b
    · rw [if_pos c]; exact .throw' _
    rw [if_neg c]
    obtain rfl : l = some b := not_not.1 c
    obtain ⟨a₁, a₂, -⟩ := h b rfl
    refine .pure' ⟨hr, rfl, (z.resolve_right (by rintro ⟨⟩; cases a₁)).symm, ?_⟩
    cases new
    · exact .inl ⟨_, rfl, rfl⟩
    · exact .inr ⟨_, rfl, fun c => ⟨_, by rw [a₂ c]; rfl, _, a₁, y.2.symm⟩, y.1, rfl, rfl, by rintro rfl; rfl,
        fun c => by rw [a₂ c, ← y.2]; rfl⟩

theorem set_runs (p : Waiting St) (k old r d) : Comp.All (fun o => (∀ a, o.1 = .ok a → a = .done k) ∧
      (o.2.records = d.records ∧ ¬ o.1.isOk ∨ d.records p.account = old ∧ ∃ y, Made p y ∧
        o.2.records = Function.update d.records p.account (some y) ∧ r.isOk ∧ ∀ x, o.1 = .error x → x = none))
    ((Account.resume (K := K) (SK := SK) r (.set p k old)).run d) := by
  have := (((Reads.heard (R := d.records) r).bind fun a h =>
    (Reads.guarded (K := K) (SK := SK) (.enrolled p k a)).mono fun _ z => And.intro z h).run d rfl)
  simp only [Account.resume]
  rw [← bind_assoc, act_bind]
  refine this.bind ?_
  rintro ⟨_ | y, d'⟩ ⟨e, z⟩
  · exact .pure _ ⟨nofun, .inl ⟨e, nofun⟩⟩
  dsimp only at e ⊢
  rw [act_bind]
  refine Comp.All.bind (Φ := (· = _)) (.pure _ rfl) ?_
  rintro _ rfl
  split_ifs with c₁ c₂ c₃
  · exact .pure _ ⟨nofun, .inl ⟨e, nofun⟩⟩
  · exact .pure _ ⟨nofun, .inl ⟨e, nofun⟩⟩
  · exact .pure _ ⟨by rintro _ ⟨⟩; rfl, .inr ⟨e ▸ not_not.1 c₂, y, (z y rfl).1, e ▸ rfl, (z y rfl).2, nofun⟩⟩
  · exact .pure _ ⟨nofun, .inr ⟨e ▸ not_not.1 c₂, y, (z y rfl).1, e ▸ rfl, (z y rfl).2, by rintro _ ⟨⟩; rfl⟩⟩

def Inv (n : Notes) (s : Box K St) : Prop :=
  (∀ j, ∀ x ∈ s.jobs[j]?.join, JobOk (n.jobs j) x) ∧ ∀ i, ∀ x ∈ s.renewals[i]?.join, RenewalOk (n.renewals i) x

theorem kept {γ} {P : Aim → γ → Prop} {f : ℕ → Aim} {l : List (Option γ)} (h : ∀ j, ∀ x ∈ l[j]?.join, P (f j) x) (a) :
    ∀ j, ∀ x ∈ l[j]?.join, P (Function.update f l.length a j) x := fun j x e => by
  have : j < l.length := by
    by_contra c; rw [List.getElem?_eq_none (by omega)] at e; cases e
  rw [Function.update_of_ne this.ne]; exact h j x e
theorem grown {γ} {P : Aim → γ → Prop} {f : ℕ → Aim} {l : List (Option γ)} (h : ∀ j, ∀ x ∈ l[j]?.join, P (f j) x) {a y} (hy : P a y) :
    ∀ j, ∀ x ∈ (l ++ [some y])[j]?.join, P (Function.update f l.length a j) x := fun j x e => by
  rcases lt_trichotomy j l.length with c | rfl | c
  · rw [List.getElem?_append_left c] at e; exact kept h a j x e
  · simp at e; subst e; rwa [Function.update_self]
  · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
theorem unset {γ} {P : ℕ → γ → Prop} {l : List (Option γ)} (h : ∀ j, ∀ x ∈ l[j]?.join, P j x) (i) :
    ∀ j, ∀ x ∈ (l.set i none)[j]?.join, P j x := fun j x e => by
  by_cases c : i = j
  · subst c; rw [List.getElem?_set_self'] at e; cases h : l[i]? <;> simp [h] at e
  · rw [List.getElem?_set_ne c] at e; exact h j x e

theorem run_all (s : Box K St) (c d) {p : Web K → Act K St SK (Next St)} {Φ Ψ} (h₀ : Ψ (none, s))
    (h : ∀ w d, d.records = s.records → Comp.All Φ ((p w).run d)) (h₁ : ∀ o, Φ o → Ψ (s.after o)) : (s.run c d p).All Ψ := by
  refine (Comp.All.triv _).bind ?_
  rintro (_ | w) -
  exacts [.pure _ h₀, .map ((h w _ rfl).mono h₁)]

theorem serve_keeps {n} {s : Box K St} (h : Inv n s) (c d e) :
    (serve (SK := SK) shape shipped c d e s).All fun o => Keeps n s e o.1 o.2 ∧ Inv (n.add s e) o.2 := by
  obtain ⟨hj, hr⟩ := h
  rcases e with v | i | ⟨j, r⟩ | a | ⟨pk, kref⟩
  · refine run_all s c d ⟨⟨rfl, nofun⟩, kept hj _, hr⟩ (fun w d e => (begin_reads shape w v).run d e) ?_
    rintro ⟨_ | o, d'⟩ ⟨e, z⟩
    · exact ⟨⟨e, nofun⟩, kept hj _, hr⟩
    obtain ⟨a, ea, m, j, rfl, rfl, y, f⟩ := z _ rfl
    exact ⟨⟨e, fun _ => ⟨j, rfl, rfl, ea, f⟩⟩, grown hj y, hr⟩
  · simp only [serve, Keeps]
    rcases g : s.renewals[i]?.join with _ | x
    · exact .pure _ ⟨⟨rfl, nofun⟩, kept hj _, hr⟩
    refine run_all _ c d ⟨⟨rfl, nofun⟩, kept hj _, unset hr i⟩
      (fun w d e => (renew_reads shape w (hr i x g)).run d e) ?_
    rintro ⟨_ | o, d'⟩ ⟨e, z⟩
    · exact ⟨⟨e, nofun⟩, kept hj _, unset hr i⟩
    obtain ⟨m, p, rfl, a, b⟩ := z _ rfl
    exact ⟨⟨e, fun _ => ⟨x, rfl, m, p, rfl, rfl, a, fun c => (b c).2⟩⟩, grown hj fun c => ⟨_, rfl, (b c).1⟩, unset hr i⟩
  · simp only [serve, Keeps]
    rcases g : s.jobs[j]?.join with _ | ⟨p, record, new, moves⟩ | ⟨p, k, old⟩
    · exact .pure _ ⟨rfl, hj, kept hr _⟩
    · refine run_all _ c d ⟨⟨rfl, nofun⟩, unset hj j, kept hr _⟩ (fun w d e => (check_reads (hj j _ g) r).run d e) ?_
      rintro ⟨_ | o, d'⟩ ⟨e, z⟩
      · exact ⟨⟨e, nofun⟩, unset hj j, kept hr _⟩
      obtain ⟨t, a, b, ⟨k, rfl, x⟩ | ⟨x, rfl, y, u₁, u₂, u₃, u₄, u₅⟩⟩ := z _ rfl
      · refine ⟨⟨e, fun _ => ⟨t, a, b, .inl ⟨_, rfl, fun new c => ?_⟩⟩⟩, unset hj j, kept hr _⟩
        obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 a
        cases x.symm.trans ((hj j _ g y rfl).2.2 new c).1
      · refine ⟨⟨e, fun _ => ⟨t, a, b, .inr ⟨rfl, x, rfl, u₁, u₃, u₅, fun new c => ?_⟩⟩⟩, unset hj j, grown hr y⟩
        exact ((hj j _ g _ u₃.symm).2.2 new c).imp (fun y => Option.some.inj (u₂.trans y)) u₄
    · refine run_all _ c d ⟨.inl ⟨rfl, nofun⟩, unset hj j, kept hr _⟩
        (Φ := fun o => (∀ a, o.1 = .ok a → a = .done k) ∧ (o.2.records = s.records ∧ ¬ o.1.isOk ∨
          s.records p.account = old ∧ ∃ y, Made p y ∧ o.2.records = Function.update s.records p.account (some y) ∧
            r.isOk ∧ ∀ x, o.1 = .error x → x = none))
        (fun w d e => (show d.records = s.records from e) ▸ set_runs p k old r d) ?_
      rintro ⟨x | o, d'⟩ ⟨z, e⟩
      · refine ⟨e.elim (fun e => .inl ⟨e.1, nofun⟩) fun ⟨a, y, b, c, t, u⟩ => ?_, unset hj j, kept hr _⟩
        cases u _ rfl
        exact .inr ⟨a, y, b, c, nofun, t, .inr rfl, hj j _ g⟩
      cases z _ rfl
      obtain ⟨a, y, b, c, t, -⟩ := e.resolve_left fun e => e.2 rfl
      exact ⟨.inr ⟨a, y, b, c, fun _ => rfl, t, .inl rfl, hj j _ g⟩, unset hj j, kept hr _⟩
  · exact .pure _ ⟨trivial, hj, hr⟩
  · exact .map (.ask fun _ => ⟨rfl, hj, hr⟩)

theorem under {f} {Φ : β → Prop} {c : Hon K St SK β} (h : c.All Φ) : Pw.Under f Φ c := by
  induction h with
  | pure a x => exact x
  | sample p k _ ih => exact ih
  | query q k _ ih => exact ⟨le_rfl, fun r _ => ih r⟩

end Sylvanite.Pw.Rules
