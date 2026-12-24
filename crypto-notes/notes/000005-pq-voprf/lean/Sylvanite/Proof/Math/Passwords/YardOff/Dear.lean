import Sylvanite.Proof.Math.Passwords.YardOff.Argon
import Sylvanite.Proof.Math.Passwords.Yard.QuotaKit
import Sylvanite.Proof.Math.Passwords.ToolsBytes
/-! The web server's machine calls Argon2id at the costs of its settings and records only. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Harden Web Account
open Sylvanite.Comp hiding pure
open Yard (Stored)
variable {K St SK α β : Type} (dear : Stretch → Bool)

def Call.sized : ∀ q : Call K St SK, q.Ans → Prop
  | .rand n, r => r.length = n
  | _, _ => True
def Call.pays : Call K St SK → Prop
  | .hard c .. => dear c
  | _ => True

/-- Argon2id is called at `dear` costs only, and the result has `P`. -/
def Dear (P : α → Prop) : Hon K St SK α → Prop
  | .pure a => P a
  | .query q k => q.pays dear ∧ ∀ r, q.sized r → Dear P (k r)
  | .sample _ k => ∀ b, Dear P (k b)

namespace Dear
variable {dear} {P P' : α → Prop} {Q : β → Prop} {c : Hon K St SK α}
theorem bind {f : α → Hon K St SK β} (h : Dear dear P c) (hf : ∀ a, P a → Dear dear Q (f a)) : Dear dear Q (c >>= f) := by
  induction c with
  | pure a => exact hf a h
  | query q k ih => exact ⟨h.1, fun r e => ih r (h.2 r e)⟩
  | sample p k ih => exact fun b => ih b (h b)
theorem map {f : α → β} (h : Dear dear P c) (hf : ∀ a, P a → Q (f a)) : Dear dear Q (f <$> c) := h.bind fun a x => hf a x
theorem mono (h : Dear dear P c) (hf : ∀ a, P a → P' a) : Dear dear P' c := by simpa using h.map (f := id) hf
theorem ask (q : Call K St SK) (h : q.pays dear := by trivial) : Dear dear (fun _ => True) (Comp.ask (R := Call.Ans) q) :=
  ⟨h, fun _ _ => trivial⟩
theorem logged {c : Hon K St (Key SK) α} (h : Dear dear P c) (l) : Dear dear (fun _ => True) (c.sim logged l) := by
  induction c generalizing l with
  | pure a => trivial
  | sample p k ih => exact fun b => ih b (h b) _
  | query q k ih => rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact ⟨h.1, fun r e => ih _ (h.2 _ e) _⟩
theorem faulty (h : Dear dear P c) (l) : Dear dear (fun o => ∀ a ∈ o.1, P a) (faulty c l) := by
  induction c generalizing l with
  | pure a => rintro _ ⟨⟩; exact h
  | sample p k ih => exact fun b => ih b (h b) l
  | query q k ih =>
    cases q <;> simp only [Web.faulty] <;> try split_ifs
    all_goals first | exact ⟨h.1, fun r e => ih r (h.2 r e) _⟩ | exact nofun

/-- Worlds that differ only at other costs run the program alike. -/
theorem run {ω} {W W' : ∀ q : Call K St SK, ω → PMF (q.Ans × ω)} (e : ∀ q w, q.pays dear → W q w = W' q w)
    (f : ∀ q w, ∀ o ∈ (W' q w).support, q.sized o.1) (h : Dear dear P c) (w) :
    c.run W w = c.run W' w ∧ ∀ o ∈ (c.run W' w).support, P o.1 := by
  induction c generalizing w with
  | pure a => exact ⟨rfl, fun o m => by cases (PMF.mem_support_pure_iff ..).1 m; exact h⟩
  | sample p k ih =>
    refine ⟨congrArg _ (funext fun b => (ih b (h b) w).1), fun o m => ?_⟩
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih b (h b) w).2 o m
  | query q k ih =>
    refine ⟨?_, fun o m => ?_⟩
    · rw [run_query, run_query, e q w h.1]
      exact bind_congr_support _ fun o m => (ih _ (h.2 _ (f q w o m)) _).1
    · obtain ⟨x, y, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact (ih _ (h.2 _ (f q w x y)) _).2 o m
end Dear

/-- The calls `fine` keep an invariant under which the game pays. -/
structure Game.Pays {G RG} (g : Game G RG α) (fine : G → Prop) (K St SK : Type) where
  I : g.σ K St SK → Prop
  init : Dear dear I g.init
  step : ∀ q s, fine q → I s → Dear dear (fun o => I o.2) (g.step q s)
  tick : ∀ n s, I s → I (g.tick n s)

open Classical in
theorem Game.Pays.play {G RG Leak} {M : Model Bytes H} {g : Game G RG α} {fine} {S : Scheme Bytes H Leak} (C : g.Pays dear fine S.CK S.St S.SK)
    {h h' : Stretch → Bytes → Bytes → Bytes} (e : ∀ c, dear c → h c = h' c) {A : Adv M Leak G RG α}
    (a : Calls A (Sum.elim (fun q => if fine q then 0 else 1) fun _ => 0) 0) : g.play S h A = g.play S h' A := by
  rw [play_gen, play_gen]
  refine congrArg _ (funext fun m => ?_)
  have k {β} {P : β → Prop} {c : Hon S.CK S.St S.SK β} (d : Dear dear P c) := d.run
    (W := compose (world S h) fun q => M.step (.inr q)) (W' := compose (world S h') fun q => M.step (.inr q))
    (fun q w p => by cases q <;> first | rfl | simp only [compose, world, e _ p]) (fun q w o m => by
      cases q <;> try trivial
      simp only [compose, world, run_map, run_coin, PMF.map_comp, PMF.mem_support_map_iff] at m
      obtain ⟨_, m, rfl⟩ := m
      exact mem_bytes.1 m)
  unfold gen
  rw [(k C.init _).1]
  refine bind_congr_support _ fun o i => congrArg _ ?_
  replace i := (k C.init _).2 o i
  clear m
  induction A generalizing o with
  | pure => rfl
  | sample p f ih => exact congrArg _ (funext fun b => ih b (a.of_sample b) o i)
  | query q f ih =>
    obtain ⟨x, y⟩ := a.of_query
    rw [run_query, run_query]
    rcases q with q | q | q
    · refine bind_congr_support _ fun z m => ih _ ((y _).mono (Nat.sub_le ..)) _ ?_
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact C.tick _ _ i
    · have := k (C.step q _ (by by_contra c; simp [c] at x) i) o.2
      simp only [genStep, this.1]
      refine bind_congr_support _ fun z m => ih _ ((y _).mono (Nat.sub_le ..)) _ ?_
      obtain ⟨u, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact this.2 u v
    · refine bind_congr_support _ fun z m => ih _ ((y _).mono (Nat.sub_le ..)) _ ?_
      cases (PMF.mem_support_pure_iff ..).1 m
      exact i

/-! ### Parties -/

def DearE (P : α → Prop) (p : Party K St SK α) : Prop := Dear dear (fun o => ∀ a, o = .ok a → P a) p.run
abbrev Free (p : Party K St SK α) : Prop := DearE dear (fun _ => True) p

/-- The costs are dear and can be read back, and the handle has 32 bytes. -/
def Sound (r : Record) : Prop := dear r.stretch ∧ r.stretch.ok ∧ r.handle.length = 32

namespace DearE
variable {dear} {P P' : α → Prop} {Q : β → Prop} {p : Party K St SK α}
theorem pure {a} (h : P a) : DearE dear P (Pure.pure a : Party K St SK α) := by rintro _ ⟨⟩; exact h
theorem throw (e) : DearE dear P (throw e : Party K St SK α) := by rintro _ ⟨⟩
theorem bind {f : α → Party K St SK β} (h : DearE dear P p) (hf : ∀ a, P a → DearE dear Q (f a)) : DearE dear Q (p >>= f) :=
  Dear.bind h fun o x => by cases o; exacts [throw _, hf _ (x _ rfl)]
theorem seq {f : α → Party K St SK β} (h : DearE dear P p) (hf : ∀ a, DearE dear Q (f a)) : DearE dear Q (p >>= f) := h.bind fun a _ => hf a
theorem map {f : α → β} (h : DearE dear P p) (hf : ∀ a, P a → Q (f a)) : DearE dear Q (f <$> p) := by
  rw [← bind_pure_comp]; exact h.bind fun a x => .pure (hf a x)
theorem free (h : DearE dear P p) : Free dear p := Dear.mono h fun _ _ _ _ => trivial
theorem lift (e : Except Err α) : DearE dear (e = .ok ·) (lift e : Party K St SK α) := fun _ h => h
theorem need (e) (o : Option α) : Free dear (need e o : Party K St SK α) := by cases o; exacts [throw _, pure trivial]
theorem check (e b) : DearE dear (fun _ => b = true) (check e b : Party K St SK _) := by cases b; exacts [throw _, pure rfl]
theorem call (q : Call K St SK) (h : q.pays dear := by trivial) : DearE dear q.sized (call q) := ⟨h, fun _ e => by rintro _ ⟨⟩; exact e⟩
theorem hash (n l f) : DearE dear (n ≤ 136 → ·.length = n) (hash n l f : Party K St SK _) := (call _).map fun _ _ h => first_length h _
theorem mapM {ι} {f : ι → Party K St SK α} (l : List ι) (h : ∀ i, Free dear (f i)) : Free dear (l.mapM f) := by
  induction l with
  | nil => exact pure trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).seq fun _ => ih.seq fun _ => pure trivial
theorem mask (l f d) : Free dear (mask l f d : Party K St SK _) := (mapM _ fun _ => (hash ..).free).seq fun _ => pure trivial

theorem answers (seen tag) (ws : List (SK × Bytes × Bytes × ℕ)) : Free dear (answers seen tag ws : Party K St SK _) := by
  induction ws with
  | nil => exact pure trivial
  | cons w ws ih =>
    unfold Pw.answers
    split
    · exact ih.map fun _ _ => trivial
    refine (call _).seq ?_
    rintro (_ | r)
    · exact pure trivial
    dsimp only; split
    exacts [pure trivial, ih.map fun _ _ => trivial]

theorem spend (r n t f k c q) : Free dear (spend r n t f k c q : Party K St SK _) :=
  (hash ..).seq fun _ => (lift _).seq fun _ => (check ..).seq fun _ => pure trivial

theorem serve (shape keys seen rates tenant msg now full q) :
    Free dear (Harden.serve shape keys seen rates tenant msg now full q : Party K St SK _) := by
  refine (lift _).seq fun _ => (lift _).seq fun _ => ?_
  refine (mapM _ fun _ => (need ..).seq fun _ => (need ..).seq fun _ => (check ..).seq fun _ =>
    (hash ..).seq fun _ => pure trivial).seq fun _ => ?_
  dsimp only
  split
  on_goal 1 => refine ((spend ..).map (Q := fun _ => True) fun _ _ => trivial).seq fun _ => ?_
  all_goals
    refine (answers ..).seq fun _ => ?_
    split
    exacts [(pure (P := fun _ => True) trivial).seq fun _ => pure trivial, (spend ..).seq fun _ => pure trivial]

variable (shape : Bytes → Option Shape) (w : Web K)
theorem start (a x r n) : DearE dear (·.2.record = r) (Harden.start shape w a x r n : Party K St SK _) :=
  (need ..).seq fun _ => (lift _).seq fun _ => (lift _).seq fun _ =>
    (mapM _ fun _ => (need ..).seq fun _ => (call _).seq fun _ => (need ..).seq fun _ => (check ..).seq fun _ =>
      pure trivial).seq fun _ => pure rfl
theorem enrolment (k) : Free dear (enrolment shape k : Party K St SK _) := (need ..).seq fun _ => pure trivial

variable {w} (hw : dear w.stretch ∧ w.stretch.ok)
include hw
theorem enrol (a pw k) : DearE dear (Sound dear ·.2.1.record) (enrol shape w a pw k : Party K St SK _) :=
  (show Free dear _ by cases k; exacts [(call _).free, pure trivial]).seq fun _ => (call (.rand 32)).bind fun _ e =>
    (enrolment ..).seq fun _ => (hash ..).seq fun _ => (start ..).bind fun _ y => pure (y ▸ ⟨hw.1, hw.2, e⟩)
theorem rekey (o) (l : o.handle.length = 32) : DearE dear (Sound dear ·.2.1.record) (rekey shape w o : Party K St SK _) :=
  (enrolment ..).seq fun _ => (need ..).seq fun _ => (start ..).bind fun _ y => pure (y ▸ ⟨hw.1, hw.2, l⟩)
theorem verify (a pw b) (s : Stored dear b) : DearE dear (Sound dear ·.2.1.record) (verify shape w a pw b : Party K St SK _) :=
  (hash ..).bind fun _ l => (show DearE dear (Sound dear) _ by
    cases b
    · exact pure ⟨hw.1, hw.2, l (by decide)⟩
    · exact fun r e => have z := Record.read_eq_ok.1 e; ⟨s _ rfl r e, z.2.1, z.1⟩).bind fun _ e =>
    (hash ..).seq fun _ => (start ..).bind fun _ y => pure (y ▸ e)
omit hw

theorem finalize (ps : List (Pending St)) (b) : Free dear (finalize ps b : Party K St SK _) := by
  induction ps generalizing b with
  | nil => exact pure trivial
  | cons p ps ih => exact (check ..).seq fun _ => (call _).seq fun _ => (need ..).seq fun _ => (ih _).seq fun _ => pure trivial
theorem rw (p : Waiting St) (h : dear p.record.stretch) (b) : Free dear (p.rw b : Party K St SK _) :=
  ((finalize ..).seq fun _ => (need ..).seq fun _ => (check ..).seq fun _ => pure (P := fun _ => True) trivial).seq fun _ =>
    (hash ..).seq fun _ => (call (.hard ..) h).seq fun _ => (hash ..).free
theorem verified (p : Waiting St) (h : dear p.record.stretch) (s b) :
    DearE dear (·.handle = p.record.handle) (verified p s b : Party K St SK _) :=
  (rw p h b).seq fun _ => ((check ..).seq fun _ => (hash ..).seq fun _ => (check ..).seq fun _ => mask ..).seq fun _ => pure rfl

theorem stored {r : Record} {y} (s : Sound dear r) (h : r.bytes = .ok y) : Stored dear (some y) := by
  rintro _ ⟨⟩ r' h'
  obtain ⟨l', o', -, h'⟩ := Record.read_eq_ok.1 h'
  unfold Record.bytes put8 at h h'
  split_ifs at h h' with a b <;> cases h <;> try cases h'
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq, List.cons_append, List.cons.injEq,
    List.append_assoc, true_and] at h'
  have e : r'.kref.length = r.kref.length := by
    have := congrArg BitVec.toNat h'.1
    simp at this; omega
  have := (List.append_inj (List.append_inj (List.append_inj h'.2 e).2 (l'.trans s.2.2.symm)).2 rfl).1
  exact Stretch.bytes_inj o' s.2.1 this ▸ s.1

theorem enrolled (p : Waiting St) (h : Sound dear p.record) (s b) :
    DearE dear (Stored dear <| some ·) (enrolled p s b : Party K St SK _) :=
  (rw p h.1 b).seq fun _ => ((call _).seq fun _ => (mask ..).seq fun _ => (hash ..).seq fun _ =>
    pure (P := fun _ => True) trivial).seq fun e _ x => stored (r := { p.record with envelope := e }) h x
theorem web (c : Cfg) (keys) : DearE dear (fun w => w.stretch = c.stretch ∧ w.stretch.ok) (c.web keys : Party K St SK _) :=
  (check ..).bind fun _ e => (need ..).seq fun _ => pure ⟨rfl, (of_decide_eq_true e).1⟩
end DearE

/-! ### Steps of the machine -/

/-- On the records `ρ` the step pays, writes none, and its value has `P`. -/
def Looks (ρ : Bytes → Option Bytes) (p : Web.Act K St SK α) (P : α → Prop) : Prop := ∀ d, d.records = ρ → d.stored = false →
  Dear dear (fun o => o.2.records = ρ ∧ o.2.stored = false ∧ ∀ a, o.1 = .ok a → P a) (p.run d)

namespace Looks
variable {dear} {ρ : Bytes → Option Bytes}
theorem mk {r : Except Why α} {P} (x : ∀ a, r = .ok a → P a) : Looks dear ρ (ExceptT.mk (pure r) : Web.Act K St SK α) P :=
  fun _ a b => ⟨a, b, x⟩
theorem pure' {a : α} {P} (x : P a) : Looks dear ρ (pure a : Web.Act K St SK α) P := mk (by rintro _ ⟨⟩; exact x)
theorem throw' (e) {P} : Looks dear ρ (throw e : Web.Act K St SK α) P := mk nofun
theorem bind {p : Web.Act K St SK α} {k : α → Web.Act K St SK β} {P Q} (x : Looks dear ρ p P) (y : ∀ a, P a → Looks dear ρ (k a) Q) :
    Looks dear ρ (p >>= k) Q := fun d a b => by
  rw [act_bind]
  refine (x d a b).bind ?_
  rintro ⟨_ | v, _⟩ z
  exacts [⟨z.1, z.2.1, nofun⟩, y v (z.2.2 v rfl) _ z.1 z.2.1]
theorem map {p : Web.Act K St SK α} {g : α → β} {P Q} (x : Looks dear ρ p P) (y : ∀ a, P a → Q (g a)) : Looks dear ρ (g <$> p) Q := by
  rw [map_eq_pure_bind]; exact x.bind fun a z => pure' (y a z)
theorem lift {p : Web.Act K St SK α} {P} (x : Looks dear ρ p P) :
    Looks dear ρ (ExceptT.lift p.run : Web.Act K St SK _) fun r => ∀ a, r = .ok a → P a := fun d a b => by
  rw [act_lift]; exact (x d a b).map fun _ z => ⟨z.1, z.2.1, by rintro _ ⟨⟩; exact z.2.2⟩
theorem party {p : Party K St SK α} {P} (x : DearE dear P p) : Looks dear ρ (party p) P := fun d a b =>
  (Dear.faulty x d.faults).map (by
    rintro ⟨_ | _ | v, _⟩ z
    exacts [⟨a, b, nofun⟩, ⟨a, b, nofun⟩, ⟨a, b, by rintro _ ⟨⟩; exact z _ rfl _ rfl⟩])
theorem read : Looks dear ρ (read : Web.Act K St SK _) fun _ => True := fun _ a b => ⟨a, b, fun _ _ => trivial⟩
theorem write (x) : Looks dear ρ (write x : Web.Act K St SK _) fun _ => True := fun _ a b => ⟨a, b, fun _ _ => trivial⟩
theorem charged (x) : Looks dear ρ (charged x : Web.Act K St SK _) fun _ => True := fun _ a b => ⟨a, b, fun _ _ => trivial⟩
theorem get' : Looks dear ρ (get : Web.Act K St SK _) fun _ => True := fun _ a b => ⟨a, b, fun _ _ => trivial⟩
theorem lookup (x) : Looks dear ρ (lookup x : Web.Act K St SK _) fun o => o = ρ x ∨ o = (ρ x).map fun _ => [] := fun d a b =>
  ⟨a, b, by subst a; cases d.get <;> rintro _ ⟨⟩ <;> simp⟩
theorem ready : Looks dear ρ (ready : Web.Act K St SK _) fun _ => True :=
  read.bind fun _ _ => (charged _).bind fun r _ => (write _).bind fun _ _ => by cases r; exacts [throw' _, pure' trivial]
theorem guarded {p : Party K St SK α} {P} (x : DearE dear P p) : Looks dear ρ (guarded p) P :=
  read.bind fun _ _ => (charged _).bind fun r _ => by
    cases r
    · exact (write _).bind fun _ _ => throw' _
    refine (write _).bind fun _ _ => (party x).lift.bind fun r z => ?_
    dsimp only
    split
    · exact mk z
    · exact ((read.bind fun _ _ => get'.bind fun _ _ => write _).lift.map (Q := fun _ => True) fun _ _ => trivial).bind
        fun _ _ => mk z
theorem heard (r) : Looks dear ρ (heard r : Web.Act K St SK _) fun _ => True := by
  unfold Account.heard
  split
  · split_ifs; exacts [pure' trivial, throw' _]
  all_goals exact throw' _
end Looks

namespace Yard
variable (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)

def Left : Next St → Prop
  | .send _ job => Sound dear (waiting job).record
  | .passed n => ∀ h ∈ n.handle, h.length = 32
  | .done _ => True

structure Solid (s : State K St SK) : Prop where
  jobs : ∀ j, some j ∈ s.jobs → Sound dear (waiting j.1).record
  renewals : ∀ n, some n ∈ s.renewals → ∀ h ∈ n.1.handle, h.length = 32
  records : ∀ a, Stored dear (s.records a)
  past : ∀ x ∈ s.past, Stored dear x.2.1

variable {dear} {s : State K St SK} {ρ : Bytes → Option Bytes} {w : Web K} (hw : dear w.stretch ∧ w.stretch.ok)

include hw in
theorem test_looks (h : ∀ a, Stored dear (ρ a)) (a pw new) : Looks dear ρ (test (St := St) (SK := SK) shape w a pw new) (Left dear) := by
  refine (Looks.lookup a).bind ?_
  rintro (_ | b) e
  · exact (Looks.party (.verify shape hw a pw none nofun)).map fun _ => id
  dsimp only
  split
  swap; · exact .throw' _
  rename_i r hr
  split_ifs
  · refine (Looks.party (.verify shape hw a pw _ ?_)).map fun _ => id
    rcases e with e | e
    · exact e ▸ h a
    · rintro _ ⟨⟩ _ x
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e.symm
      cases x
  · exact (Looks.party (.lift _)).bind fun _ e => (Looks.party (.verify shape hw a pw _
      (DearE.stored (r := w.blank r.handle) ⟨hw.1, hw.2, (Record.read_eq_ok.1 hr).1⟩ e))).map fun _ => id

include hw in
theorem begin_looks (h : ∀ a, Stored dear (ρ a)) (v) : Looks dear ρ (Account.begin (St := St) (SK := SK) shape w v) (Left dear) := by
  have k : Looks dear ρ (ready >>= fun _ => match v with
      | .enrol account pw => do if (← lookup account).isSome then fail .conflict else Account.set shape w account pw none none
      | .check account pw => test shape w account pw none
      | .change account pw new => test shape w account pw (some new) : Web.Act K St SK _) (Left dear) := Looks.ready.bind fun _ _ => by
    cases v
    · refine (Looks.lookup _).bind fun _ _ => ?_
      split_ifs
      exacts [.throw' _, (Looks.party (.enrol shape hw ..)).map fun _ => id]
    all_goals exact test_looks shape hw h _ _ _
  unfold Account.begin
  dsimp only
  split_ifs
  exacts [(Looks.throw' _ (P := fun _ => True)).bind fun _ _ => k, k]

include hw in
theorem renew_looks (n : Renewal) (h : ∀ x ∈ n.handle, x.length = 32) :
    Looks dear ρ (Account.renew (St := St) (SK := SK) shape w n) (Left dear) := Looks.ready.bind fun _ _ => by
  rcases e : n.handle with _ | x
  exacts [(Looks.party (.enrol shape hw ..)).map fun _ => id, (Looks.party (.rekey shape hw _ (h x e))).map fun _ => id]

theorem resume_pays (r) (job : Account.Job St) (h : Sound dear (waiting job).record) (d : Desk) (e : d.stored = false) :
    Dear dear (fun o => (∀ a, o.1 = .ok a → Left dear a) ∧ (o.2.stored → ∃ y, Stored dear y ∧
      o.2.records = Function.update d.records (waiting job).account y)) ((resume r job : Web.Act K St SK _).run d) := by
  cases job with
  | check p record new moves =>
    have : Looks dear d.records (resume r (.check p record new moves) : Web.Act K St SK _) (Left dear) := by
        rw [show (resume r (.check p record new moves) : Web.Act K St SK _) = (Account.heard r >>= fun b => guarded (verified p moves b)) >>= _ from
          (bind_assoc ..).symm]
        refine ((Looks.heard r).bind fun b _ => .guarded (.verified p h.1 moves b)).bind fun o x => ?_
        rcases record with _ | old
        · exact .throw' _
        refine (Looks.lookup _).bind fun _ _ => ?_
        have k : Left (St := St) dear (new.elim (.done o.secret) fun pw =>
            .passed ⟨o.account, pw, if moves then some o.handle else none, o.stale, o.secret, old⟩) := by
          cases new
          · trivial
          · cases moves
            · exact nofun
            · rintro _ ⟨⟩; exact x ▸ h.2.2
        dsimp only
        split
        exacts [(Looks.throw' _ (P := fun _ => True)).bind fun _ _ => .pure' k, .pure' k]
    exact (this d rfl e).mono fun _ x => ⟨x.2.2, by simp [x.2.1]⟩
  | set p k old =>
    have := (Looks.heard (K := K) (SK := SK) (ρ := d.records) r).bind (fun b _ => .guarded (.enrolled p h k b)) d rfl e
    rw [show (resume r (.set p k old) : Web.Act K St SK _) = (Account.heard r >>= fun b => guarded (enrolled p k b)) >>= fun y =>
      swap p.account old y >>= fun _ => pure (.done k) by simp only [resume, bind_assoc], act_bind]
    refine this.bind ?_
    rintro ⟨_ | y, d'⟩ ⟨a, b, c⟩
    · exact ⟨nofun, by simp [show d'.stored = false from b]⟩
    dsimp only at a b ⊢
    rw [act_bind]
    simp only [swap, ExceptT.run, pure_bind]
    split_ifs
    · exact ⟨nofun, by simp [b]⟩
    · exact ⟨nofun, by simp [b]⟩
    · exact ⟨by rintro _ ⟨⟩; trivial, fun _ => ⟨_, c y rfl, a ▸ rfl⟩⟩
    · exact ⟨nofun, fun _ => ⟨_, c y rfl, a ▸ rfl⟩⟩

/-- After a step, all but the records is in order. -/
theorem run_pays {d p mark next} {Φ : Desk → Prop} (j : ∀ j, some j ∈ s.jobs → Sound dear (waiting j.1).record)
    (n : ∀ n, some n ∈ s.renewals → ∀ h ∈ n.1.handle, h.length = 32)
    (h : Dear dear (fun o => (∀ a, o.1 = .ok a → Left dear a) ∧ Φ o.2) (p.run { d with records := s.records, written := [], stored := false })) :
    Dear dear (fun o => (∀ j, some j ∈ o.2.jobs → Sound dear (waiting j.1).record) ∧
      (∀ n, some n ∈ o.2.renewals → ∀ h ∈ n.1.handle, h.length = 32) ∧ o.2.past = s.past ∧
      ∃ d', Φ d' ∧ o.2.records = d'.records ∧ o.1.any (·.2.2) = d'.stored) (s.run d p mark next) := by
  refine h.map ?_
  rintro ⟨_ | ⟨m, job⟩ | r | _, d'⟩ ⟨x, y⟩
  · exact ⟨j, n, rfl, d', y, rfl, rfl⟩
  · refine ⟨fun z hz => ?_, n, rfl, d', y, rfl, rfl⟩
    rcases List.mem_append.1 hz with hz | hz
    exacts [j z hz, by cases List.mem_singleton.1 hz; exact x _ rfl]
  · refine ⟨j, fun z hz => ?_, rfl, d', y, rfl, rfl⟩
    rcases List.mem_append.1 hz with hz | hz
    exacts [n z hz, by cases List.mem_singleton.1 hz; exact x _ rfl]
  · exact ⟨j, n, rfl, d', y, rfl, rfl⟩

theorem start_pays (i : Solid dear s) {c : Cfg} {d p mark next} (hc : dear c.stretch)
    (h : ∀ w : Web K, dear w.stretch ∧ w.stretch.ok → Looks dear s.records (p w) (Left dear)) :
    Dear dear (fun o => Solid dear o.2) (s.start tenant c d p mark next) := by
  refine Dear.bind (DearE.web { c with tenant } s.book.keys) ?_
  rintro (_ | w) x
  · exact i
  refine (run_pays (Φ := (·.records = s.records)) i.jobs i.renewals
    ((h w ⟨(x w rfl).1 ▸ hc, (x w rfl).2⟩ _ rfl rfl).mono fun _ z => ⟨z.2.2, z.1⟩)).mono ?_
  rintro _ ⟨a, b, e, _, f, g, -⟩
  exact ⟨a, b, g ▸ f ▸ i.records, e ▸ i.past⟩

theorem some_of_set {γ} {l : List (Option γ)} {i x} (h : some x ∈ l.set i none) : some x ∈ l :=
  (List.mem_or_eq_of_mem_set h).resolve_right nofun
theorem some_of_join {γ} {l : List (Option γ)} {i : ℕ} {x} (h : l[i]?.join = some x) : some x ∈ l :=
  List.mem_of_getElem? (Option.join_eq_some_iff.1 h)

theorem reply_pays (i : Solid dear s) (d j job x r g k) (h : Sound dear (waiting job).record) :
    Dear dear (fun o => Solid dear o.2) (s.reply tenant d j job x r g k) := by
  refine Dear.bind (run_pays (Φ := fun d' => d'.stored → ∃ y, Stored dear y ∧ d'.records = Function.update
    (Function.update s.records (waiting job).account (if k then (record job).elim (some []) fun _ => none else record job)) (waiting job).account y) (fun _ z => i.jobs _ (some_of_set z)) i.renewals (by exact resume_pays r job h ⟨_, _, _, _, _, _, _, _, false⟩ rfl)) ?_
  rintro ⟨o, t⟩ ⟨a, b, -, d', f, e, e'⟩
  dsimp only at a b f e e'
  have z (c : o.any (·.2.2)) (v) : Stored dear (t.records v) := by
    obtain ⟨y, u, f⟩ := f (e' ▸ c)
    rw [e, f, Function.update_idem, Function.update_apply]
    split_ifs; exacts [u, i.records v]
  refine ⟨a, b, fun v => ?_, fun y hy => ?_⟩
  · dsimp only; split_ifs with c; exacts [z c v, i.records v]
  · rcases List.mem_append.1 hy with hy | hy
    · exact i.past y hy
    · split_ifs at hy with c
      · cases List.mem_singleton.1 hy; exact z c.1 _
      · cases hy

variable [Raid.Channel]
theorem send_pays (i : Solid dear s) (t m n) : Dear dear (fun o => Solid dear o.2) (s.raid shape rates (.send t m n)) :=
  (Dear.bind (Q := fun _ => True) (Dear.logged (DearE.serve ..) _) (by rintro ⟨_, _⟩ -; trivial)).map fun _ _ => ⟨i.1, i.2, i.3, i.4⟩

theorem step_pays (q : Op) (hq : q.costly dear) (i : Solid dear s) :
    Dear dear (fun o => Solid dear o.2) (s.step shape rates tenant q) := by
  have book (q) (h : Dear dear (fun _ => True) (Raid.Site.step shape rates false q s.book)) :
      Dear dear (fun o => Solid dear o.2) (s.raid shape rates q) := h.map fun _ _ => ⟨i.1, i.2, i.3, i.4⟩
  cases q <;> simp only [State.step]
  case key =>
    refine book .key ((Dear.ask (.oprf .gen)).bind ?_)
    rintro (_ | ⟨_, _, _⟩) -
    exacts [trivial, (Dear.ask (.oprf (.validate ..))).bind fun _ _ => trivial]
  case load => exact book (.load ..) ((Dear.ask (.oprf (.validate ..))).map fun _ _ => trivial)
  case corrupt k =>
    refine book (.corrupt k) ?_
    simp only [Raid.Site.step]
    cases s.book.secrets[k]?
    exacts [trivial, (Dear.ask (.oprf (.corrupt ..))).map fun _ _ => trivial]
  case draw =>
    split_ifs
    · refine book (.draw _) ?_
      simp only [Raid.Site.step]
      split_ifs
      exacts [trivial, fun _ => trivial]
    · exact i
  case send => exact send_pays shape rates i ..
  case enrol c d a pw | check c d a pw =>
    cases s.word pw
    exacts [i, start_pays tenant i hq fun _ h => begin_looks shape h i.records _]
  case change c d a pw new =>
    cases (s.word pw).bind _
    exacts [i, start_pays tenant i hq fun _ h => begin_looks shape h i.records _]
  case renew c d k =>
    rcases e : s.renewals[k]?.join with _ | n
    exacts [i, start_pays tenant (s := { s with renewals := s.renewals.set k none })
      ⟨i.1, fun _ z => i.2 _ (some_of_set z), i.3, i.4⟩ hq fun _ h => renew_looks shape h _ (i.2 _ (some_of_join e))]
  case answer d j src k =>
    rcases e : s.jobs[j]?.join with _ | ⟨job, x⟩
    · exact i
    have h := i.jobs _ (some_of_join e)
    cases src <;> simp only [Option.elim]
    · exact (send_pays shape rates i ..).bind fun _ z => (reply_pays tenant z _ _ _ _ _ _ _ h).map fun _ => id
    · split_ifs
      exacts [(reply_pays tenant i _ _ _ _ _ _ _ h).map fun _ => id, i]
    · exact (reply_pays tenant i _ _ _ _ _ _ _ h).map fun _ => id
  case steal a =>
    change Solid dear _
    dsimp only
    split <;> exact ⟨i.1, i.2, i.3, i.4⟩
  case plant a y =>
    refine ⟨i.1, i.2, fun v => ?_, i.4⟩
    dsimp only; rw [Function.update_apply]; split_ifs; exacts [hq, i.3 v]
  case restore k =>
    rcases e : s.past[k]? with _ | x
    · exact i
    refine ⟨i.1, i.2, fun v => ?_, i.4⟩
    dsimp only [Option.elim]; rw [Function.update_apply]; split_ifs; exacts [i.4 x (List.mem_of_getElem? e), i.3 v]

noncomputable def yardOff_pays (win : ∀ {K St SK}, α → State K St SK → Prop) (K St SK) :
    (yardOff shape rates tenant win).exposed.Pays dear (fine dear) K St SK where
  I := Solid dear
  init := ⟨nofun, nofun, fun _ => nofun, nofun⟩
  tick _ _ i := i
  step := by
    rintro (q | a) s h i
    · exact step_pays shape rates tenant q h ⟨i.1, i.2, i.3, i.4⟩
    · exact (Dear.ask (.hard ..) h).map fun _ _ => ⟨i.1, i.2, i.3, i.4⟩
end Yard

end Sylvanite.Pw
