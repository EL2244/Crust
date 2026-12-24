import Sylvanite.Proof.Math.Passwords.Sure.Send
import Sylvanite.Proof.Math.Passwords.LiveRaid
import Sylvanite.Proof.Math.Passwords.WebLin
import Sylvanite.Spec.Passwords.YardLive
/-! The parties of hardening in the ideal world, with faults of the host. -/
namespace Sylvanite.Pw.Sure
open Final Final.Uc Sylvanite.Comp
open Harden (Web Waiting Record Opened start enrol rekey verify verified enrolled Waiting.rw)
open Web (faulty)
open Harden.Stray (Tri read_bytes read_handle)
open Raid.Clash (V Frame Keep Apart rstr estr hashL tag_of)
variable [Raid.Channel]
set_option linter.unusedSectionVars false
variable {L : Bytes → Prop} {f : Bytes → Block} {F : Index → Bytes → Bytes → Bytes} {hard : Stretch → Bytes → Bytes → Bytes}
  {ver : Bool} {shape : Bytes → Option Shape} {α β : Type}

/-- `B` holds wherever the host may fail. -/
def Halt (T : ∀ q : Call ℕ ℕ ℕ, V → q.Ans → V → Prop) (B : V → Prop) : Hon ℕ ℕ ℕ α → V → Prop
  | .pure _, _ => True
  | .query q k, s => (Price.of { rand := 1, hard := 1 } q ≠ 0 → B s) ∧ ∀ r t, T q s r t → Halt T B (k r) t
  | .sample p k, s => ∀ b ∈ p.support, Halt T B (k b) s

section
variable {T : ∀ q : Call ℕ ℕ ℕ, V → q.Ans → V → Prop} {B : V → Prop} {c : Hon ℕ ℕ ℕ α} {s : V}
theorem Halt.bind {Φ} {k : α → Hon ℕ ℕ ℕ β} (h : Halt T B c s) (a : Along T Φ c s) (hk : ∀ x t, Φ x t → Halt T B (k x) t) :
    Halt T B (c >>= k) s := by
  induction c generalizing s with
  | pure x => exact hk x s a
  | query q k ih => exact ⟨h.1, fun r t e => ih r (h.2 r t e) (a r t e)⟩
  | sample p k ih => exact fun b e => ih b (h b e) (a b e)

theorem Halt.keeps {a : Price} {P} (h : Sp a P c 0) (fit : ∀ q s r t, T q s r t → q.fit r)
    (pres : ∀ q s r t, a.of q = 0 → T q s r t → B s → B t) (b : B s) : Halt T B c s := by
  induction c generalizing s with
  | pure => trivial
  | query q k ih => exact ⟨fun _ => b, fun r t e => ih r ((h.2 r (fit _ _ _ _ e)).mono fun _ => id)
      (pres _ _ _ _ (Nat.le_zero.1 h.1) e b)⟩
  | sample p k ih => exact fun x e => ih x (h x e) b

theorem Halt.never {P} (h : Sp { rand := 1, hard := 1 } P c 0) (fit : ∀ q s r t, T q s r t → q.fit r) : Halt T B c s := by
  induction c generalizing s with
  | pure => trivial
  | query q k ih => exact ⟨fun n => (n (Nat.le_zero.1 h.1)).elim, fun r t e => ih r ((h.2 r (fit _ _ _ _ e)).mono fun _ => id)⟩
  | sample p k ih => exact fun x e => ih x (h x e)

theorem faulty_along {Φ} (h : Along T Φ c s) (b : Halt T B c s) (l : List Bool) :
    Along T (fun o t => o.1.elim (B t ∧ true ∈ l) (Φ · t)) (faulty c l) s := by
  induction c generalizing s l with
  | pure => exact h
  | sample p k ih => exact fun x e => ih x (h x e) (b x e) l
  | query q k ih =>
    have this (l') (m : l' ⊆ l) : Along T (fun o t => o.1.elim (B t ∧ true ∈ l) (Φ · t)) (.query q fun r => faulty (k r) l') s :=
      fun r t e => (ih r (h r t e) (b.2 r t e) l').mono (by rintro ⟨_ | _, _⟩ _ x; exacts [⟨x.1, m x.2⟩, x])
    have hd : l.headD false = true → true ∈ l := by cases l <;> simp +contextual
    rcases q with _ | _ | _ | _
    case rand => simp only [faulty]; split; exacts [⟨b.1 nofun, hd ‹_›⟩, this _ (List.tail_subset _)]
    case hard => simp only [faulty]; split; exacts [⟨b.1 nofun, hd ‹_›⟩, this _ (List.tail_subset _)]
    all_goals exact this _ (.refl _)
end

theorem tr_fit (q s r t) (h : Tr L f F hard ver q s r t) : q.fit r := by
  rcases q with _ | _ | _ | _ <;> first | trivial | exact h.1

abbrev inp (f : Bytes → Block) (pw : Bytes) : Bytes := hashF f num(digestBytes) "input" [pw]

variable (shape) in
/-- A first step has made its message. -/
def Begun (v : V) (tenant m : Bytes) (p : Waiting ℕ) (t : V) : Prop :=
  (Keep v t ∧ Started shape tenant m p t ∧ ∀ j, Ids p.states j → v.sessions.length ≤ j) ∧ some p.record.kref ∈ v.held

def Mild (e : Err) : Prop := e ≠ .denied ∧ e ≠ .conflict
variable (L f) in
def Asked (pw x : Bytes) : Prop := x = inp f pw ∧ L (frame "input" [pw])

/-- The result of a first step. -/
def First (v : V) (P : α → V → Prop) (r : Except Err α) (t : V) : Prop :=
  match r with | .ok a => P a t | .error e => Keep v t ∧ Mild e

theorem errs_put8 (b) : Errs Mild (lift (put8 b) : Party ℕ ℕ ℕ _) :=
  ⟨.pure fun e x => by unfold put8 at x; split_ifs at x <;> cases x; exact ⟨nofun, nofun⟩⟩
theorem errs_start (w : Web ℕ) (a x r n) : Errs Mild (start shape w a x r n : Party ℕ ℕ ℕ _) := by
  refine (Errs.need ⟨nofun, nofun⟩ _).bind fun _ => Errs.bind ⟨.pure fun e x => ?_⟩ fun _ => (errs_put8 _).bind fun _ =>
    (Errs.mapM (fun _ => (Errs.need ⟨nofun, nofun⟩ _).bind fun _ => (Errs.call _).bind fun _ => (Errs.need ⟨nofun, nofun⟩ _).bind fun _ =>
      (Errs.check ⟨nofun, nofun⟩ _).bind fun _ => .pure _) _).bind fun _ => .pure _
  unfold tag put8 at x
  split_ifs at x <;> cases x <;> exact ⟨nofun, nofun⟩
theorem errs_enrolment (k) : Errs Mild (enrolment shape k : Party ℕ ℕ ℕ _) := (Errs.need ⟨nofun, nofun⟩ _).bind fun _ => .pure _

theorem first_of {p : Party ℕ ℕ ℕ α} {v P} (h : Harden.Stray.Tri (Tr L f F hard ver) p v P (Keep v)) (e : Errs Mild p) :
    Along (Tr L f F hard ver) (First v P) p.run v :=
  (h.run.and (e.run.along v)).mono (by rintro (_ | _) _ x; exacts [⟨x.1, x.2 _ rfl⟩, x.1])

theorem halt_first {p : Party ℕ ℕ ℕ α} {P v} (h : SpP { gen := 1, eval := 1, load := 1, fin := 1 } P p 0) :
    Halt (Tr L f F hard ver) (Keep v) p.run v :=
  .keeps h.run tr_fit (fun q s r t z x b => b.trans <| by
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases z
    exacts [x.1.2 ▸ .rfl' _, x.2 ▸ .rfl' _, x.2 ▸ .rfl' _, by cases x; exact .rfl' _,
      by obtain ⟨_, rfl, -⟩ := x; exact ⟨rfl, rfl, rfl, List.prefix_append ..⟩]) (.rfl' _)

section
variable {v : V} {tenant : Bytes} {w : Web ℕ} (hw : WebOk v tenant w)
include hw
theorem enrolment_tri (k) : Harden.Stray.Tri (Tr L f F hard ver) (enrolment shape k) v (fun n t => (n = 1 ∨ n = 2) ∧ t = v) (Keep v) :=
  (Tri.need _ fun _ => .rfl' _).step fun _ _ => .pure' ⟨by split_ifs <;> simp, rfl⟩

theorem enrol_first (a pw) {keep : Option Bytes} (hk : ∀ k ∈ keep, k.length = 32) :
    Along (Tr L f F hard ver) (First v fun o t => Begun shape v tenant o.1 o.2.1 t ∧ o.2.1.account = a ∧ Asked L f pw o.2.1.x ∧
      o.2.1.record.stretch.ok ∧ o.2.2.length = 32 ∧ ∀ k ∈ keep, k = o.2.2) (enrol shape w a pw keep).run v := by
  have H := tr_local L f F hard ver
  refine first_of (Tri.step (p := fun s => s.length = 32 ∧ ∀ k ∈ keep, k = s) ?_ fun s ls => (H.rand' _).step fun hd lh =>
    (enrolment_tri hw _).step fun n hn => (hashL (fun _ _ _ _ e => e) ..).step fun x ex => (start_tri hw _ _ lh hn).bind fun o t e =>
      .pure' ⟨⟨e.1, e.2.1 ▸ e.2.2.2.2⟩, e.2.2.2.1, e.2.2.1 ▸ ex, e.2.1 ▸ hw.ok, ls⟩) ?_
  · cases keep
    exacts [(H.rand' _).mono fun _ _ e => ⟨⟨e.1, nofun⟩, e.2⟩, .pure' ⟨⟨hk _ rfl, by simp⟩, rfl⟩]
  · refine Errs.bind ?_ fun _ => (Errs.call _).bind fun _ => (errs_enrolment _).bind fun _ => (Errs.hash ..).bind fun _ =>
      (errs_start ..).bind fun _ => .pure _
    cases keep; exacts [.call _, .pure _]

theorem rekey_first (o : Opened) (hh : o.handle.length = 32) :
    Along (Tr L f F hard ver) (First v fun z t => Begun shape v tenant z.1 z.2.1 t ∧ z.2.1.account = o.account ∧
      o.stale = some z.2.1.x ∧ z.2.1.record.stretch.ok ∧ z.2.2 = o.secret) (rekey shape w o).run v :=
  first_of ((enrolment_tri hw _).step fun _ hn => (Tri.need _ fun _ => .rfl' _).step fun _ ex =>
    (start_tri hw _ _ hh hn).bind fun _ _ e => .pure' ⟨⟨e.1, e.2.1 ▸ e.2.2.2.2⟩, e.2.2.2.1, e.2.2.1 ▸ ex, e.2.1 ▸ hw.ok, rfl⟩)
    ((errs_enrolment _).bind fun _ => (Errs.need ⟨nofun, nofun⟩ _).bind fun _ => (errs_start ..).bind fun _ => .pure _)

theorem verify_first (a pw) {record : Option Bytes} (hr : ∀ b ∈ record, ∃ r, Record.read.all b = .ok r) :
    Along (Tr L f F hard ver) (First v fun o t => Begun shape v tenant o.1 o.2.1 t ∧ o.2.1.account = a ∧ Asked L f pw o.2.1.x ∧
      (∀ b ∈ record, Record.read.all b = .ok o.2.1.record) ∧
      o.2.2 = decide (o.2.1.record.kref ≠ w.key.1 ∨ o.2.1.record.stretch ≠ w.stretch)) (verify shape w a pw record).run v := by
  have H := tr_local L f F hard ver
  have k₀ := Keep.rfl' v
  refine first_of ((H.block.hash ..).step fun dh eh =>
    Tri.step (p := fun r => r.handle.length = 32 ∧ ∀ b ∈ record, Record.read.all b = .ok r) (by
      cases record
      · exact .pure' ⟨⟨eh ▸ length_hashF f (by decide) .., by simp⟩, rfl⟩
      · exact (Tri.lift _ fun _ => k₀).mono fun _ _ e => ⟨⟨read_handle e.1, by simpa using e.1⟩, e.2⟩)
    fun r hr => (hashL (fun _ _ _ _ e => e) ..).step fun x ex => (start_tri hw _ _ hr.1 (.inl rfl)).bind fun o t e =>
      .pure' ⟨⟨e.1, e.2.1 ▸ e.2.2.2.2⟩, e.2.2.2.1, e.2.2.1 ▸ ex, e.2.1 ▸ hr.2, by rw [e.2.1]⟩)
    ((Errs.hash ..).bind fun _ => Errs.bind ?_ fun _ => (Errs.hash ..).bind fun _ => (errs_start ..).bind fun _ => .pure _)
  cases record with
  | none => exact .pure _
  | some b => obtain ⟨r, e⟩ := hr b rfl; exact ⟨.pure fun _ x => by rw [e] at x; cases x⟩
end

variable (L f F hard) in
/-- The envelope seals `key` for input `x` and account `a` under the value of the reference's function. -/
def Seals (v : V) (r : Record) (tag x a key : Bytes) : Prop := ∃ n : Bytes, n.length = 32 ∧ key.length = 32 ∧
  let y := F (index v r.kref) tag x
  r.envelope = encloseF f (rwF f hard r.stretch r.kref tag x y) [str "harden", a] key n ∧
  L (rstr f hard r.stretch r.kref tag x y) ∧ L (estr (rwF f hard r.stretch r.kref tag x y) (r.envelope.take 64) [str "harden", a])

variable (L f F hard ver) in
/-- What a check returns. -/
def Checked (v : V) (p : Waiting ℕ) (stale : Bool) (hon : Prop) (r : Except Err Opened) : Prop :=
  (r = .error .badServer → ¬ hon) ∧
  (∀ o, r = .ok o → o.secret.length = 32 ∧ o.account = p.account ∧ o.handle = p.record.handle ∧
    o.stale = if stale then some p.x else none) ∧
  ∀ x a key, Seals L f F hard v p.record p.tag x a key → (∀ o, r = .ok o → x = p.x ∧ a = p.account ∧ o.secret = key) ∧
    (x = p.x → a = p.account → (hon ∨ ver → r ≠ .error .denied) ∧ (hon → r.isOk))

variable (L f F hard ver) in
/-- What an enrolment returns. -/
def Enrolled (v : V) (p : Waiting ℕ) (key : Bytes) (hon : Prop) (r : Except Err Bytes) : Prop :=
  r ≠ .error .denied ∧ (hon → r.isOk) ∧ ∀ y, r = .ok y → hon ∨ ver →
    ∃ e, Record.read.all y = .ok { p.record with envelope := e } ∧ Seals L f F hard v { p.record with envelope := e } p.tag p.x p.account key

theorem tail_check (a : Price) (c k t x y cx e) (g : Bytes → Opened) : SpP a (fun _ => True)
    (rw c k t x y >>= fun z => disclose z cx e >>= fun s => pure (g s) : Party ℕ ℕ ℕ _) (a.block * 4 + a.hard) :=
  (SpP.rw ..).bind fun _ _ => (SpP.disclose ..).bind fun _ _ => .pure' trivial
theorem tail_set (a : Price) (c k t x y cx) {s : Bytes} (h : s.length = 32) (g : Bytes → Except Err Bytes) : SpP a (fun _ => True)
    (rw c k t x y >>= fun z => enclose z cx s >>= fun e => lift (g e) : Party ℕ ℕ ℕ _) (a.block * 4 + a.hard + a.rand) :=
  (SpP.rw ..).bind fun _ _ => (SpP.enclose 1 (by omega)).bind fun _ _ => (SpP.lift _).mono fun _ _ => trivial

section
variable {v : V} {tenant m resp : Bytes} {p : Waiting ℕ} (hp : Started shape tenant m p v) {hon : Prop}
  (ha : hon → Honest shape v tenant m resp)
include hp ha

theorem agree_sure : Harden.Stray.Tri (Tr L f F hard ver) (agree p.states resp) v
    (fun y t => Frame (Ids p.states) v t ∧ (hon ∨ ver → y = F (index v p.record.kref) p.tag p.x))
    fun t => Frame (Ids p.states) v t ∧ ¬ hon := by
  obtain ⟨tg, -, -, sh, reqs, es, ne, rm, rd⟩ := hp
  by_cases c : hon
  · obtain ⟨i, a, b⟩ := ha c _ _ _ _ _ rm tg es
    exact (agree_tri (hon := True) resp ne rd fun _ => ⟨i, a, rfl, b⟩).mono
      (fun _ _ e => ⟨e.1, fun _ => by rw [e.2 trivial, index, a]; rfl⟩) fun _ e => (e.2 trivial).elim
  by_cases hv : ver
  · exact (agree_ver hv resp ne rd).mono (fun _ _ e => ⟨e.1, fun _ => e.2⟩) fun _ e => ⟨e, c⟩
  · exact (agree_tri (hon := False) (y := []) resp ne rd nofun).mono (fun _ _ e => ⟨e.1, fun x => (x.elim c hv).elim⟩)
      fun _ e => ⟨e.1, c⟩

/-- `agree`, then a part that calls only the host. -/
theorem last_along {k : Bytes → Party ℕ ℕ ℕ α} {P : Except Err α → Prop}
    (he : ∀ e, e ≠ .denied → ¬ hon → P (.error e))
    (hk : ∀ y t, (hon ∨ ver → y = F (index v p.record.kref) p.tag p.x) →
      Along (Tr L f F hard ver) (fun r u => P r ∧ u = t) (k y).run t)
    (hc : ∀ y, SpP { gen := 1, eval := 1, load := 1, fin := 1, start := 1 } (fun _ => True) (k y) 0) :
    Along (Tr L f F hard ver) (fun r t => P r ∧ Frame (Ids p.states) v t) (agree p.states resp >>= k).run v ∧
    Halt (Tr L f F hard ver) (Frame (Ids p.states) v) (agree p.states resp >>= k).run v := by
  have g := (agree_sure (L := L) (f := f) (F := F) (hard := hard) (ver := ver) hp ha).run.and
    ((Errs.agree (P := (· ≠ .denied)) nofun nofun p.states resp).run.along v)
  refine ⟨g.bind ?_, Halt.bind (.never ((SpP.agree (a := { rand := 1, hard := 1 }) _ le_rfl).run.mono (fun _ => id) (by simp)) tr_fit) g ?_⟩
  · rintro (e | y) t x
    exacts [⟨he e (x.2 _ rfl) x.1.2, x.1.1⟩, (hk y t x.1.2).mono fun _ _ z => ⟨z.1, z.2 ▸ x.1.1⟩]
  · rintro (e | y) t x
    · trivial
    · refine .keeps (hc y).run tr_fit (fun q s r t z x b => ?_) x.1.1
      rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases z
      exacts [x.1.2 ▸ b, x.2 ▸ b, x.2 ▸ b, by cases x; exact b]

theorem verified_along (A : Apart L f) (stale) :
    Along (Tr L f F hard ver) (fun r t => Checked L f F hard ver v p stale hon r ∧ Frame (Ids p.states) v t) (verified p stale resp).run v ∧
    Halt (Tr L f F hard ver) (Frame (Ids p.states) v) (verified p stale resp).run v := by
  rw [verified, Waiting.rw, bind_assoc]
  refine last_along hp ha (fun e n c => ⟨fun _ => c, nofun, fun _ _ _ _ => ⟨nofun, fun _ _ => ⟨fun _ => by simpa using n, fun x => (c x).elim⟩⟩⟩)
    (fun y t e => ?_) fun y => tail_check ..
  have ok {x a key} (z : Seals L f F hard v p.record p.tag x a key) : discloseF f (rwF f hard p.record.stretch p.record.kref p.tag x
      (F (index v p.record.kref) p.tag x)) [str "harden", a] p.record.envelope = .ok key := by
    obtain ⟨n, a, b, c, -⟩ := z
    rw [c]; exact discloseF_encloseF f _ _ b a
  have a := Tri.step (E := fun u => u = t ∧ ∀ key, hon ∨ ver → ¬ Seals L f F hard v p.record p.tag p.x p.account key)
    (T := fun o u => Checked L f F hard ver v p stale hon (.ok o) ∧ u = t)
    (rwL (L := L) (f := f) (hard := hard) (F := F) (ver := ver) (s := t) p.record.stretch p.record.kref p.tag p.x y)
    (f := fun k => disclose k [str "harden", p.account] p.record.envelope >>= fun z =>
      pure (⟨z, p.account, p.record.handle, if stale then some p.x else none⟩ : Opened)) (by
      rintro _ ⟨rfl, lr⟩
      refine Tri.step (discloseL _ _ _ fun no => ⟨rfl, fun key s z => no key (e s ▸ ok z)⟩) fun z ez =>
        .pure' ⟨⟨nofun, by rintro _ ⟨⟩; exact ⟨length_discloseF f ez.1, rfl, rfl, rfl⟩, fun x a key s =>
          ⟨?_, fun _ _ => ⟨fun _ => nofun, fun _ => rfl⟩⟩⟩, rfl⟩
      rintro _ ⟨⟩
      have k := ok s
      obtain ⟨n, -, -, -, l₁, l₂⟩ := s
      have ek := frame_same.1 (A _ _ ez.2 l₂ ((tag_of ez.1).trans (tag_of k).symm))
      simp only [List.cons.injEq] at ek
      have ex := frame_same.1 (A _ _ lr l₁ ek.1)
      simp only [List.cons.injEq] at ex
      refine ⟨ex.2.2.2.2.1.symm, ek.2.2.2.1.symm, ?_⟩
      have := ez.1; rw [ek.1, ek.2.2.2.1, k] at this; exact (Except.ok.inj this).symm)
  refine (a.run.and (((Errs.rw (P := (· ≠ .badServer)) ..).bind fun _ => (Errs.disclose nofun ..).bind fun _ => .pure _).run.along t)).mono ?_
  rintro (e | o) u x
  · refine ⟨⟨fun z => (x.2 _ z rfl).elim, nofun, fun _ _ key z => ⟨nofun, ?_⟩⟩, x.1.1⟩
    rintro rfl rfl
    exact ⟨fun s => (x.1.2 key s z).elim, fun s => (x.1.2 key (.inl s) z).elim⟩
  · exact x.1

theorem enrolled_along {key : Bytes} (hk : key.length = 32) (hs : p.record.stretch.ok) :
    Along (Tr L f F hard ver) (fun r t => Enrolled L f F hard ver v p key hon r ∧ Frame (Ids p.states) v t) (enrolled p key resp).run v ∧
    Halt (Tr L f F hard ver) (Frame (Ids p.states) v) (enrolled p key resp).run v := by
  have ⟨_, kl, hh, _⟩ := hp
  rw [enrolled, Waiting.rw, bind_assoc]
  refine last_along hp ha (fun e n c => ⟨by simpa using n, fun x => (c x).elim, nofun⟩)
    (fun y t e => ?_) fun y => tail_set _ _ _ _ _ _ _ hk _
  have a := Tri.step (E := fun _ => False) (T := fun o u => Enrolled L f F hard ver v p key hon (.ok o) ∧ u = t)
    (rwL (L := L) (f := f) (hard := hard) (F := F) (ver := ver) (s := t) p.record.stretch p.record.kref p.tag p.x y) (f := fun k =>
      enclose k [str "harden", p.account] key >>= fun e => lift { p.record with envelope := e }.bytes) (by
      rintro _ ⟨rfl, lr⟩
      refine (encloseL _ _ hk).step ?_
      rintro _ ⟨n, l, rfl, le⟩
      exact (Tri.lift _ fun x => (x _ (by rw [Record.bytes, put8_eq_ok.2 ⟨kl, rfl⟩]; rfl)).elim).mono fun a u x =>
        ⟨⟨nofun, fun _ => rfl, by
          rintro _ ⟨⟩ s
          obtain rfl := e s
          exact ⟨_, read_bytes x.1 hh hs (by simp [length_encloseF, l, hk]), n, l, hk, rfl, lr, le⟩⟩, x.2⟩)
  exact a.run.mono (by rintro (_ | _) _ x; exacts [x.elim, x])
end

end Sylvanite.Pw.Sure
