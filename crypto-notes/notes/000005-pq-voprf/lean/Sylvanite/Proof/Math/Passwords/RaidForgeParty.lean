import Sylvanite.Proof.Math.Passwords.RaidForgeLogic
import Sylvanite.Proof.Math.Passwords.HardenRogueWp
/-! What the parties' steps give, and that only a theft reads a tag cell. -/
namespace Sylvanite.Pw.Raid
open Final
open Sylvanite.Comp hiding pure
open Harden Harden.Stray
variable [Channel]
variable {F : ∀ p, RC p} {shape : Bytes → Option Shape} {T : Tags} {α : Type}

/-- The program reads no tag cell, and its result is in `P`. -/
abbrev Qt (F : ∀ p, RC p) (T : Tags) (c : Party ℕ St' ℕ α) (P : α → Prop) : Prop :=
  Tri (Tr F) c T (fun a t => P a ∧ t = T) (· = T)

theorem qt_hash (n l fs) (h : n ≤ 136) : Qt F T (hash n l fs) (·.length = n) :=
  (Tri.call _).map fun _ _ e => ⟨first_length h _, e⟩
theorem qt_need {e} (o : Option α) : Qt F T (need e o) (o = some ·) := Tri.need _ fun _ => rfl
theorem qt_check {e} (p : Bool) : Qt F T (check e p) fun _ => p = true := Tri.check _ fun _ => rfl
theorem qt_lift (x : Except Err α) : Qt F T (lift x) (x = .ok ·) := Tri.lift _ fun _ => rfl
theorem qt_pure {a : α} {P} (h : P a) : Qt F T (pure a) P := Tri.pure' ⟨h, rfl⟩

def Left (l : List (Pending St')) : Prop := ∀ x ∈ l, x.1.isLeft

def Begun (tenant : Bytes) (p : Waiting St') : Prop :=
  Left p.states ∧ tag "harden" tenant p.record.handle = .ok p.tag ∧ p.record.handle.length = 32

theorem qt_ask (k t x) : Qt F T (ask shape k t x) (·.2.1.isLeft) :=
  (qt_need _).step fun _ _ => Tri.step (p := fun r : Option (Bytes × St') => ∀ o ∈ r, o.2.isLeft) (Tri.call _) fun _ hr =>
    (qt_need _).step fun o e => (qt_check _).step fun _ _ => qt_pure (hr o e)

theorem qt_asks (k t x) (l : List Unit) :
    Qt F T (l.mapM fun _ => ask shape k t x) fun o => Left (o.map Prod.snd) := by
  induction l with
  | nil => exact qt_pure (by simp [Left])
  | cons _ l ih =>
    rw [List.mapM_cons]
    exact (qt_ask ..).step fun a h => ih.step fun o ho => qt_pure (List.forall_mem_cons.2 ⟨h, ho⟩)

theorem qt_start (w : Web ℕ) (account x) {r : Record} (hr : r.handle.length = 32) (n) :
    Qt F T (start shape w account x r n) fun o => Begun w.tenant o.2 ∧ o.2.record = r :=
  (qt_need _).step fun _ _ => (qt_lift _).step fun _ et => (qt_lift _).step fun _ _ =>
    (qt_asks ..).step fun _ h => qt_pure ⟨⟨h, et, hr⟩, rfl⟩

theorem qt_enrolment (k) : Qt F T (enrolment shape k) fun _ => True := (qt_need _).step fun _ _ => qt_pure trivial

theorem qt_enrol (w : Web ℕ) (account pw s) : Qt F T (enrol shape w account pw (some s)) fun o => Begun w.tenant o.2.1 :=
  (qt_pure (P := fun _ => True) trivial).step fun _ _ => Tri.step (p := (·.length = 32)) (Tri.call _) fun _ h =>
    (qt_enrolment _).step fun _ _ => (qt_hash _ _ _ (by decide)).step fun _ _ =>
      (qt_start w _ _ h _).step fun _ e => qt_pure e.1

theorem qt_rekey (w : Web ℕ) {o : Opened} (h : o.handle.length = 32) :
    Qt F T (rekey shape w o) fun r => Begun w.tenant r.2.1 :=
  (qt_enrolment _).step fun _ _ => (qt_need _).step fun _ _ => (qt_start w _ _ h _).step fun _ e => qt_pure e.1

theorem qt_verify (w : Web ℕ) (account pw record) : Qt F T (verify shape w account pw record)
    fun o => Begun w.tenant o.2.1 ∧ ∀ x ∈ record, Record.read.all x = .ok o.2.1.record :=
  (qt_hash _ _ _ (by decide)).step fun d hd =>
    Tri.step (p := fun r : Record => r.handle.length = 32 ∧ ∀ x ∈ record, Record.read.all x = .ok r) (by
      cases record with
      | none => exact qt_pure ⟨hd, by simp⟩
      | some x => exact (qt_lift _).mono fun r _ e => ⟨⟨(Record.read_eq_ok.1 e.1).1, by simp [e.1]⟩, e.2⟩)
    fun r hr => (qt_hash _ _ _ (by decide)).step fun _ _ => (qt_start w _ _ hr.1 _).step fun _ e =>
      qt_pure ⟨e.1, e.2 ▸ hr.2⟩

theorem qt_web (c : Cfg) (keys) : Qt F T (c.web keys) (·.tenant = c.tenant) :=
  (qt_check _).step fun _ _ => (qt_need _).step fun _ _ => qt_pure rfl

theorem qt_finalize {ps} (h : Left ps) (r) : Qt F T (finalize ps r) fun _ => True := by
  induction ps generalizing r with
  | nil => exact qt_pure trivial
  | cons p ps ih =>
    obtain ⟨_ | _, n⟩ := p
    · exact (qt_check _).step fun _ _ => Tri.step (p := fun _ => True) ((Tri.call _).mono fun _ _ e => ⟨trivial, e⟩)
        fun _ _ => (qt_need _).step fun _ _ => (ih (fun x hx => h x (.tail _ hx)) _).step fun _ _ => qt_pure trivial
    · cases h _ (.head _)

theorem qt_agree {ps} (h : Left ps) (r) : Qt F T (agree ps r) fun _ => True :=
  (qt_finalize h r).step fun _ _ => (qt_need _).step fun _ _ => (qt_check _).step fun _ _ => qt_pure trivial

theorem qt_nameOf (r : Record) (t) : Qt F T (nameOf r t) fun nm => nm.1 = r.kref ∧ nm.2.1 = t ∧ nm.2.2.1.1 = r.stretch :=
  (qt_hash _ _ _ (by decide)).step fun _ _ => by
    split
    exacts [qt_pure ⟨rfl, rfl, rfl⟩, Tri.throw' rfl]

theorem qt_pad (nm fs) : Qt F T (cell nm (false, fs)) fun _ => True :=
  Tri.step (p := fun _ => True) ((Tri.call _).mono fun _ _ e => ⟨trivial, e⟩) fun _ _ =>
    (qt_need _).mono fun _ _ e => ⟨trivial, e.2⟩

theorem qt_pre (g) {p : Waiting St'} (h : Left p.states) (resp) : Qt F T (preS g p resp)
    fun nm => g = true ∧ nm.1 = p.record.kref ∧ nm.2.1 = p.tag ∧ nm.2.2.1.1 = p.record.stretch :=
  Tri.step (p := fun _ => True) ((qt_agree h _).map fun _ _ e => e) fun _ _ => (qt_check _).step fun _ hg =>
    (qt_nameOf ..).step fun _ e => (qt_check _).step fun _ _ => qt_pure ⟨hg, e⟩

theorem qt_rest (p : Waiting St') (st nm) : Qt F T (restS p st nm) (·.handle = p.record.handle) :=
  (qt_pad ..).step fun _ _ => qt_pure rfl

theorem qt_enrolled {p : Waiting St'} (h : Left p.states) (resp) : Qt F T (enrolledS p resp) (p.record.bytes = .ok ·) :=
  (qt_agree h _).step fun _ _ => (qt_lift _).step fun _ e =>
    Tri.step (p := fun _ => True) ((Tri.call _).map fun _ _ e => ⟨trivial, e⟩) fun _ _ => qt_pure e

theorem qt_own (i hid s) {p : Waiting St'} (h : Left p.states) (st resp) :
    Qt F T (ownS i hid s p st resp) (·.handle = p.record.handle) :=
  (qt_agree h _).step fun _ _ => Tri.step (p := fun _ => True) ((Tri.call _).mono fun _ _ e => ⟨trivial, e⟩) fun _ _ =>
    Tri.step (p := fun _ => True) ((qt_need _).map fun _ _ e => ⟨trivial, e.2⟩) fun _ _ => qt_pure rfl

variable (F) in
/-- The tag cell `x` was read for the record `rec` of this tenant and account. -/
def Shows (x : (ℕ × Nm) × List Bytes) (tenant account rec : Bytes) : Prop :=
  ∃ head handle, x.2 = [head, str "harden", account] ∧ tag "harden" tenant handle = .ok x.1.2.2.1 ∧
    Record.bytes ⟨x.1.2.1, handle, x.1.2.2.2.1.1, head ++ first num(digestBytes) (F (.inl (x.1, true, x.2)))⟩ = .ok rec

def Made.Ok (m : Made) : Prop := ∀ r, Record.read.all m.record = .ok r → Pw.tag "harden" m.tenant r.handle = .ok m.tag

theorem bytes_ok {r : Record} {x} (h : r.bytes = .ok x) (e) : ∃ y, Record.bytes { r with envelope := e } = .ok y := by
  unfold Record.bytes at h ⊢
  cases hk : put8 r.kref <;> rw [hk] at h
  · cases h
  · exact ⟨_, rfl⟩

theorem stolen_tri (i) {m : Made} (h : m.Ok) : Tri (Tr F) (stolenS i m) T
    (fun rec t => ∀ x, t x → Shows F x m.tenant m.account rec ∨ T x) (· = T) :=
  (qt_lift _).step fun r hr => (qt_nameOf ..).step fun nm hn =>
    Tri.step (p := fun _ => True) ((Tri.call _).mono fun _ _ e => ⟨trivial, e⟩) fun _ _ => (qt_need _).step fun nonce _ =>
    (qt_pad ..).step fun pad _ => by
      unfold cell
      rw [bind_assoc]
      refine (Tri.call _).bind fun y t e => ?_
      rcases e with ⟨rfl, rfl⟩ | ⟨j, rfl, e⟩
      · exact Tri.throw' rfl
      · obtain ⟨z, hz⟩ := bytes_ok (Record.read_eq_ok.1 hr).2.2.2 (nonce ++ xor m.secret pad ++
          (first 136 (F (.inl ((j, nm), true, [nonce ++ xor m.secret pad, str "harden", m.account])))).take num(digestBytes))
        change Tri _ (lift (Record.bytes _)) _ _ _
        rw [hz]
        refine Tri.pure' fun x hx => (e x hx).imp_left ?_
        rintro rfl
        refine ⟨_, r.handle, rfl, hn.2.1 ▸ h r hr, ?_⟩
        rw [first_take] at hz
        simpa only [hn.1, hn.2.2] using hz

theorem made_ok {tenant} {p : Waiting St'} (h : Begun tenant p) {rec} (e : p.record.bytes = .ok rec) (s g) :
    Made.Ok ⟨tenant, p.account, p.record.kref, p.tag, rec, s, g⟩ := fun r hr => by
  obtain ⟨l, -, -, e'⟩ := Record.read_eq_ok.1 hr
  suffices r.handle = p.record.handle from this ▸ h.2.1
  unfold Record.bytes at e e'
  cases hk : put8 p.record.kref <;> rw [hk] at e <;> cases e
  cases hk' : put8 r.kref <;> rw [hk'] at e'
  · cases e'
  · have := Except.ok.inj e'
    simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at this
    exact (List.append_inj (put8_inj hk' hk this).2 (l.trans h.2.2.symm)).1

end Sylvanite.Pw.Raid
