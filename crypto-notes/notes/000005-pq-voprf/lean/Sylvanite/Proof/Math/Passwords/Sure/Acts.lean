import Sylvanite.Proof.Math.Passwords.Sure.Party
/-! The steps of the web server's machine in the ideal world. -/
namespace Sylvanite.Pw.Sure
open Final Final.Uc Sylvanite.Comp
open Harden (Web Waiting Record Opened enrol rekey verify verified enrolled)
open Web (Act Desk Why party ready guarded lookup swap faulty act_bind act_lift reserved settled guarded_split)
open Account (Next Job Renewal heard)
open Yard (calm gives)
open Raid.Clash (V Frame Keep Apart)
variable [Raid.Channel]
set_option linter.unusedSectionVars false
variable {L : Bytes → Prop} {f : Bytes → Block} {F : Index → Bytes → Bytes → Bytes} {hard : Stretch → Bytes → Bytes → Bytes}
  {ver : Bool} {shape : Bytes → Option Shape} {α β : Type}

/-- Only the ledger and the list of faults have moved. -/
structure Still (d d' : Desk) : Prop where
  get : d'.get = d.get
  swap : d'.swap = d.swap
  records : d'.records = d.records
  stored : d'.stored = d.stored

theorem ready_run (d : Desk) : ∃ r d', (ready : Act ℕ ℕ ℕ _).run d = pure (r, d') ∧ Still d d' ∧ d'.faults = d.faults ∧
    ∀ e, r = .error e → ¬ gives d ∧ (e = none ∨ ∃ s, e = some (.limited s)) := by
  obtain ⟨rate, now, _ | ⟨_ | x, l⟩, _⟩ := d
  · exact ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, by rintro _ ⟨⟩; simp [gives]⟩
  · exact ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, by rintro _ ⟨⟩; simp [gives]⟩
  unfold ready
  rw [act_bind]; erw [pure_bind]; dsimp only [List.head?, Option.join, Option.bind, Option.elim, id]
  rw [act_bind]; erw [pure_bind]; dsimp only
  rcases e : charge (rate, rate) (x, x) 1 now with z | z <;> rcases l with _ | ⟨_ | y, l⟩
  all_goals
    refine ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    rintro _ ⟨⟩
  all_goals
    refine ⟨by simp [gives, e, Except.isOk, Except.toBool], ?_⟩
    first | exact .inl rfl | (unfold charge at e; dsimp only at e; split_ifs at e <;> cases e; exact .inr ⟨_, rfl⟩)

theorem reserved_run (d : Desk) : ∃ r d', (reserved : Act ℕ ℕ ℕ _).run d = pure (r, d') ∧ Still d d' ∧ d'.faults = d.faults ∧
    ∀ e, r = .error e → ¬ gives d ∧ (e = none ∨ ∃ s, e = some (.limited s)) := by
  obtain ⟨rate, now, _ | ⟨_ | x, l⟩, _⟩ := d
  · exact ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, by rintro _ ⟨⟩; simp [gives]⟩
  · exact ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, by rintro _ ⟨⟩; simp [gives]⟩
  unfold reserved
  rw [act_bind]; erw [pure_bind]; dsimp only [List.head?, Option.join, Option.bind, Option.elim, id]
  rw [act_bind]; erw [pure_bind]; dsimp only
  rcases e : charge (rate, rate) (x, x) 1 now with z | z <;> rcases l with _ | ⟨_ | y, l⟩
  all_goals
    refine ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    rintro _ ⟨⟩
  all_goals
    refine ⟨by simp [gives, e, Except.isOk, Except.toBool], ?_⟩
    first | exact .inl rfl | (unfold charge at e; dsimp only at e; split_ifs at e <;> cases e; exact .inr ⟨_, rfl⟩)

theorem settled_run (r : Except Why α) (d : Desk) : ∃ d', (settled r : Act ℕ ℕ ℕ _).run d = pure (r, d') ∧ Still d d' := by
  obtain ⟨_, _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩, _⟩ := d <;> unfold settled <;>
    rcases r with (_ | (_|_|_|_|_|_|_|_)) | _ <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- A party's result, or a fault. -/
def Ran (d : Desk) (Φ : Except Err α → V → Prop) (B : V → Prop) (r : Except Why α) (t : V) : Prop :=
  (∃ r₀, r = r₀.mapError some ∧ Φ r₀ t) ∨ (r = .error none ∧ B t ∧ true ∈ d.faults)

variable {T : ∀ q : Call ℕ ℕ ℕ, V → q.Ans → V → Prop} {p : Party ℕ ℕ ℕ α} {Φ B} {v : V}
theorem party_along (h : Along T Φ p.run v) (b : Halt T B p.run v) (d : Desk) :
    Along T (fun o t => Still d o.2 ∧ Ran d Φ B o.1 t) ((party p).run d) v :=
  (faulty_along h b d.faults).map (by
    rintro ⟨_ | r, _⟩ t x
    exacts [⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨rfl, x⟩⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, .inl ⟨r, rfl, x⟩⟩])

theorem guarded_along (h : Along T Φ p.run v) (b : Halt T B p.run v) (d : Desk) :
    Along T (fun o t => Still d o.2 ∧ (Ran d Φ B o.1 t ∨
      t = v ∧ ¬ gives d ∧ (o.1 = .error none ∨ ∃ s, o.1 = .error (some (.limited s))))) ((guarded p).run d) v := by
  obtain ⟨r, d', e, s, fl, x⟩ := reserved_run d
  rw [guarded_split, act_bind, e]; erw [pure_bind]
  rcases r with z | _
  · exact ⟨s, .inr ⟨rfl, (x _ rfl).1, (x _ rfl).2.imp (congrArg _) fun ⟨n, y⟩ => ⟨n, congrArg _ y⟩⟩⟩
  dsimp only
  rw [act_bind, act_lift]
  refine ((party_along h b d').map (Ψ := fun o t => ∃ r, o.1 = .ok r ∧ Still d' o.2 ∧ Ran d' Φ B r t) fun _ _ y => ⟨_, rfl, y⟩).bind ?_
  rintro ⟨_, d₁⟩ t ⟨r, rfl, s₁, y⟩
  obtain ⟨d₂, e₂, s₂⟩ := settled_run r d₁
  dsimp only
  rw [e₂]
  exact ⟨⟨s₂.1.trans (s₁.1.trans s.1), s₂.2.trans (s₁.2.trans s.2), s₂.3.trans (s₁.3.trans s.3), s₂.4.trans (s₁.4.trans s.4)⟩,
    .inl (y.imp id fun y => ⟨y.1, y.2.1, fl ▸ y.2.2⟩)⟩

open Yard (Want waiting)

variable (L f) in
/-- The call is what was asked for. -/
def JobOf (job : Job ℕ) (w : Want) : Prop := (waiting job).account = w.account ∧ Asked L f w.pw (waiting job).x ∧
  match job with
  | .set p secret _ => w.sets ∧ p.record.stretch.ok ∧ secret.length = 32 ∧ ∀ k ∈ w.key, k = secret
  | .check p record new moves => w.sets = false ∧ record = w.found ∧ (∀ y ∈ record, Record.read.all y = .ok p.record) ∧
      (record.isSome → new.isSome = w.leaves) ∧ (∀ x ∈ new, x = w.next) ∧ (moves → w.next = w.pw)

variable (L f shape) in
def Opens (tenant : Bytes) (d : Desk) (fits : Prop) (w : Want) (v : V) (o : Except Why (Next ℕ) × Desk) (t : V) : Prop :=
  match o.1 with
  | .ok (.send m job) => Begun shape v tenant m (waiting job) t ∧ JobOf L f job w
  | .ok _ => False
  | .error e => Keep v t ∧ e ≠ some .denied ∧ ¬ (calm d ∧ gives d ∧ fits ∧ (e = none ∨ e = some .conflict))

theorem act_map (g : α → β) (x : Act ℕ ℕ ℕ α) (d) : (g <$> x).run d = (fun o => (o.1.map g, o.2)) <$> x.run d := by
  rw [map_eq_pure_bind, act_bind, map_eq_pure_bind]
  refine congrArg _ (funext ?_); rintro ⟨_ | _, _⟩ <;> rfl

section
variable {tenant : Bytes} {d d' : Desk} {fits : Prop} {w : Want}
/-- A first party whose result is sent. -/
theorem sent_along {p : Party ℕ ℕ ℕ α} {P : α → V → Prop} {g : α → Bytes × Job ℕ} {Q} (fl : d'.faults = d.faults)
    (h : Along (Tr L f F hard ver) (First v P) p.run v) (c : SpP { gen := 1, eval := 1, load := 1, fin := 1 } Q p 0)
    (hg : ∀ a t, P a t → Begun shape v tenant (g a).1 (waiting (g a).2) t ∧ JobOf L f (g a).2 w) :
    Along (Tr L f F hard ver) (Opens L f shape tenant d fits w v)
      (((fun a => Next.send (g a).1 (g a).2) <$> party p).run d') v := by
  rw [act_map]
  refine (party_along h (halt_first c) d').map ?_
  rintro ⟨_, _⟩ t ⟨-, ⟨_ | a, rfl, x⟩ | ⟨rfl, x⟩⟩
  · exact ⟨x.1, fun e => x.2.1 (Option.some.inj e), fun c => c.2.2.2.elim nofun fun e => x.2.2 (Option.some.inj e)⟩
  · exact hg a t x
  · exact ⟨x.1, nofun, fun c => c.1.2.2 (fl ▸ x.2)⟩

theorem ready_then {k : Act ℕ ℕ ℕ (Next ℕ)}
    (h : ∀ d', Still d d' → d'.faults = d.faults → Along (Tr L f F hard ver) (Opens L f shape tenant d fits w v) (k.run d') v) :
    Along (Tr L f F hard ver) (Opens L f shape tenant d fits w v) ((ready >>= fun _ => k).run d) v := by
  obtain ⟨r, d', e, s, fl, x⟩ := ready_run d
  rw [act_bind, e]; erw [pure_bind]
  rcases r with z | _
  · exact ⟨.rfl' _, by rcases (x _ rfl).2 with rfl | ⟨_, rfl⟩ <;> nofun, fun c => (x _ rfl).1 c.2.1⟩
  · exact h d' s fl

variable {u : Web ℕ} (hu : WebOk v tenant u)
include hu
theorem set_along (fl : d'.faults = d.faults) (old) (hs : w.sets) (hk : ∀ k ∈ w.key, k.length = 32) :
    Along (Tr L f F hard ver) (Opens L f shape tenant d fits w v) ((Account.set shape u w.account w.pw w.key old).run d') v := by
  refine sent_along (g := fun o : Bytes × Waiting ℕ × Bytes => (o.1, .set o.2.1 o.2.2 old)) (Q := fun _ => True) fl (enrol_first hu _ _ hk) ?_
    fun o t e => ⟨e.1, e.2.1, e.2.2.1, hs, e.2.2.2⟩
  cases w.key
  · exact (SpP.rand _).bind (fun _ _ => (SpP.rand _).bind (fun _ _ => (SpP.enrolment ..).zb fun _ h =>
      (SpP.input _).bind (fun _ _ => (Harden.start_cost shape 2 _ _ _ _ h).bind (fun _ _ => .pure' trivial) le_rfl) le_rfl) le_rfl) le_rfl
  · exact (Harden.enrol_cost shape ..).mono (fun _ _ => trivial) le_rfl

theorem test_along (s : Still d d') (fl : d'.faults = d.faults) {new : Option Bytes} (hs : w.sets = false)
    (hf : fits → ∀ y ∈ d.records w.account, (Record.read.all y).isOk)
    (found : w.found = (d.records w.account).filter fun y => d.get = .works ∧
      (Record.read.all y).toOption.any (·.kref ∈ (u.key :: u.older).map Prod.fst))
    (leaves : w.leaves = (new.isSome ∨ ((d.records w.account).bind (Record.read.all · |>.toOption)).any fun r =>
      r.kref ≠ u.key.1 ∨ r.stretch ≠ u.stretch : Bool))
    (next : w.next = new.getD w.pw) :
    Along (Tr L f F hard ver) (Opens L f shape tenant d fits w v) ((Account.test shape u w.account w.pw new).run d') v := by
  have closed {y : Option Bytes} (hy : ∀ b ∈ y, ∃ r, Record.read.all b = .ok r) (n : w.found = none) :=
    sent_along (L := L) (f := f) (F := F) (hard := hard) (ver := ver) (tenant := tenant) (fits := fits) (w := w)
      (g := fun o : Bytes × Waiting ℕ × Bool => (o.1, .check o.2.1 none none false)) fl (verify_first (shape := shape) hu w.account w.pw hy)
      (Harden.verify_cost shape ..) fun o t e => ⟨e.1, e.2.1, e.2.2.1, hs, n.symm, nofun, nofun, nofun, nofun⟩
  unfold Account.test
  rw [act_bind, show (lookup w.account : Act ℕ ℕ ℕ _).run d' = Pure.pure (_, d') from rfl, s.get, s.records]
  erw [pure_bind]
  have e₀ : Record.read.all [] = .error .malformed := rfl
  rcases g : d.get <;> rcases r : d.records w.account with _ | b <;> simp only [g, r, Option.map] at found leaves hf ⊢
  · exact closed nofun found
  rotate_left
  · exact ⟨.rfl' _, nofun, fun c => by simp [calm, g] at c⟩
  · exact ⟨.rfl' _, nofun, fun c => by simp [calm, g] at c⟩
  · exact closed nofun found
  · exact ⟨.rfl' _, nofun, fun c => by simp [calm, g] at c⟩
  rcases p : Record.read.all b with z | rec <;> dsimp only
  · exact ⟨.rfl' _, nofun, fun c => by simpa [p, Except.isOk, Except.toBool] using hf c.2.2.1 b rfl⟩
  split_ifs with c
  · have m : rec.kref ∈ (u.key :: u.older).map Prod.fst := by
      obtain ⟨k, c⟩ := Option.isSome_iff_exists.1 c
      exact List.mem_map.2 ⟨_, Harden.Stray.mem_of_lookup c, rfl⟩
    refine sent_along (g := fun o : Bytes × Waiting ℕ × Bool => (o.1, .check o.2.1 (some b)
      (new.or (if o.2.2 then some w.pw else none)) new.isNone)) fl (verify_first hu _ _ (by rintro _ ⟨⟩; exact ⟨_, p⟩))
      (Harden.verify_cost shape ..) fun o t e => ⟨e.1, e.2.1, e.2.2.1, hs, ?_, e.2.2.2.1, fun _ => ?_, ?_, ?_⟩
    · rw [found]; simp only [Option.filter, p, Except.toOption, Option.any_some, m, and_self, decide_true, if_true]
    · obtain rfl : rec = o.2.1.record := Except.ok.inj (p.symm.trans (e.2.2.2.1 b rfl))
      rw [leaves, e.2.2.2.2]
      cases new
      · by_cases z : o.2.1.record.kref ≠ u.key.1 ∨ o.2.1.record.stretch ≠ u.stretch <;> simp [p, Except.toOption, z]
      · simp
    · rw [next]; cases new <;> simp
    · rw [next]; cases new <;> simp
  · have n : w.found = none := by
      rw [found]; simp only [Option.filter, p, Except.toOption, Option.any_some, true_and, decide_eq_true_eq]
      refine if_neg fun m => c ?_
      obtain ⟨k, m, e⟩ := List.mem_map.1 m
      exact List.lookup_isSome_iff.2 ⟨k, m, by simp [e]⟩
    rw [act_bind]
    rcases y : (u.blank rec.handle).bytes with z | y'
    · refine ⟨.rfl' _, fun x => ?_, fun c => c.2.2.2.elim nofun fun x => ?_⟩ <;>
        (unfold Record.bytes put8 at y; split_ifs at y <;> cases y; cases x)
    · exact closed (by rintro _ ⟨⟩; exact ⟨_, Harden.Stray.read_bytes y (Harden.Stray.read_handle (r := rec) p) hu.ok (by simp [Web.blank])⟩) n

/-- A renewal holds the account, password and secret that the check left. If it has a handle, that has 32 bytes
and the stale input is the password's; a renewal without a handle does not use that input. -/
def Left (L : Bytes → Prop) (f : Bytes → Block) (n : Renewal) (x : Bytes × Bytes × Bytes) : Prop := n.account = x.1 ∧ n.pw = x.2.1 ∧ n.secret = x.2.2 ∧
  n.secret.length = 32 ∧ ∀ h ∈ n.handle, h.length = 32 ∧ ∀ y ∈ n.stale, Asked L f x.2.1 y

theorem renew_along {n x} (h : Left L f n x) :
    Along (Tr L f F hard ver) (Opens L f shape tenant d fits { account := x.1, pw := x.2.1, next := [], sets := true, key := x.2.2 } v)
      ((Account.renew shape u n).run d) v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ready_then fun d' _ fl => ?_
  rcases e : n.handle with _ | hd
  · have := set_along (L := L) (f := f) (F := F) (hard := hard) (ver := ver) (shape := shape) (fits := fits)
      (w := { account := x.1, pw := x.2.1, next := [], sets := true, key := x.2.2 }) hu fl (some n.old) rfl (by rintro _ ⟨⟩; exact h₃ ▸ h₄)
    rw [← h₁, ← h₂, ← h₃] at this ⊢; exact this
  · exact sent_along (g := fun o : Bytes × Waiting ℕ × Bytes => (o.1, .set o.2.1 o.2.2 (some n.old))) fl
      (rekey_first hu _ (h₅ hd e).1) (Harden.rekey_cost shape ..) fun o t z =>
      ⟨z.1, z.2.1.trans h₁, (h₅ hd e).2 _ z.2.2.1, rfl, z.2.2.2.1, z.2.2.2.2 ▸ h₄, by rintro _ ⟨⟩; exact (z.2.2.2.2.trans h₃).symm⟩
end

open Yard (denied Made)
variable (L f F hard) in
/-- A record in the notes seals its key. -/
def MadeOk (tenant : Bytes) (v : V) (m : Made) : Prop := ∃ r t, Record.read.all m.record = .ok r ∧
  tag "harden" tenant r.handle = .ok t ∧ some r.kref ∈ v.held ∧ L (frame "input" [m.pw]) ∧
  Seals L f F hard v r t (inp f m.pw) m.account m.key

variable (L f F hard ver) in
/-- What a last step returns, given whether the service's reply is honest (`hon`) and whether success is due (`due`). -/
def Closes (tenant : Bytes) (v : V) (w : Want) (hon due : Prop) (o : Except Why (Next ℕ) × Desk) : Prop :=
  let r := o.1.map Yard.seen
  (r = .error (some .badServer) → ¬ hon) ∧ (∀ m j, o.1 ≠ .ok (.send m j)) ∧
  if w.sets then ¬ denied r ∧ (∀ n, o.1 ≠ .ok (.passed n)) ∧ (∀ k ∈ w.key, ∀ k' ∈ Yard.shown r, k' = k) ∧ (r.isOk → o.2.stored) ∧ (due → r.isOk) ∧
    (o.2.stored → hon ∨ ver → ∀ y ∈ o.2.records w.account, ∀ k ∈ w.key.or (Yard.shown r), MadeOk L f F hard tenant v ⟨w.account, y, w.pw, k⟩)
  else (∀ n, o.1 = .ok (.passed n) → Left L f n (w.account, w.next, n.secret)) ∧
    (r.isOk → w.found ≠ none ∧ (r matches .ok (.passed _)) = w.leaves) ∧
    ∀ m, MadeOk L f F hard tenant v m → some m.record = w.found → (r.isOk → (m.account, m.pw) = (w.account, w.pw) ∧ Yard.shown r = some m.key) ∧
      ((m.account, m.pw) = (w.account, w.pw) → (hon ∨ ver → ¬ denied r) ∧ (due → r.isOk))

theorem resume_along (A : Apart L f) {tenant m job w} {d : Desk} {ans : Except Why Bytes} {hon due : Prop}
    (hp : Started shape tenant m (waiting job) v) (hh : some (waiting job).record.kref ∈ v.held) (hj : JobOf L f job w)
    (ha : hon → ∀ y, ans = .ok y → Honest shape v tenant m y) (st : d.stored = false)
    (hd : due → hon ∧ (∃ y, ans = .ok y ∧ y.length < 2 ^ 23) ∧ gives d ∧ calm d ∧ d.records w.account = Yard.record job) :
    Along (Tr L f F hard ver) (fun o t => Frame (Ids (waiting job).states) v t ∧
      Closes L f F hard ver tenant v w hon due o) ((Account.resume ans job).run d) v := by
  have stop {e d'} (s : Still d d') (he : e = none ∨ ∃ s, e = some (.limited s)) (nd : ¬ due) :
      Closes L f F hard ver tenant v w hon due (.error e, d') := by
    have : d'.stored = false := s.stored.trans st
    rcases he with rfl | ⟨_, rfl⟩ <;> refine ⟨nofun, nofun, ?_⟩ <;> split_ifs <;>
      simp [denied, Except.map, Yard.shown, nd, this, Except.isOk, Except.toBool]
  have s₀ : Still d d := ⟨rfl, rfl, rfl, rfl⟩
  have hear {k : Bytes → Act ℕ ℕ ℕ (Next ℕ)} (h : ∀ y, ans = .ok y → Along (Tr L f F hard ver) (fun o t =>
      Frame (Ids (waiting job).states) v t ∧ Closes L f F hard ver tenant v w hon due o) ((k y).run d) v) :
      Along (Tr L f F hard ver) (fun o t => Frame (Ids (waiting job).states) v t ∧
        Closes L f F hard ver tenant v w hon due o) ((heard ans >>= k).run d) v := by
    rw [act_bind]
    rcases ans with (_ | e) | y
    · exact ⟨.rfl' .., stop s₀ (.inl rfl) fun c => by simpa using (hd c).2.1⟩
    · cases e <;> first
        | exact ⟨.rfl' .., stop s₀ (.inl rfl) fun c => by simpa using (hd c).2.1⟩
        | exact ⟨.rfl' .., stop s₀ (.inr ⟨_, rfl⟩) fun c => by simpa using (hd c).2.1⟩
    · unfold heard; dsimp only; split_ifs with c
      · exact h y rfl
      · exact ⟨.rfl' .., stop s₀ (.inl rfl) fun x => c (by simpa using (hd x).2.1)⟩
  have tg := hp.1
  obtain ⟨j₁, j₂, j₃⟩ := hj
  rcases job with ⟨p, record, new, moves⟩ | ⟨p, secret, old⟩ <;> dsimp only [waiting] at * <;> refine hear fun y ey => ?_
  · obtain ⟨a, b⟩ := verified_along (F := F) (hard := hard) (ver := ver) hp (fun c => ha c y ey) A moves
    obtain ⟨k₁, rfl, k₃, k₄, k₅, k₆⟩ := j₃
    rw [act_bind]
    refine (guarded_along a b d).bind ?_
    rintro ⟨_, d'⟩ t ⟨s, (⟨r, rfl, c, fr⟩ | ⟨rfl, fr, x⟩) | ⟨rfl, x, z⟩⟩
    rotate_left
    · exact ⟨fr, stop s (.inl rfl) fun c => (hd c).2.2.2.1.2.2 x⟩
    · rcases z with rfl | ⟨_, rfl⟩
      exacts [⟨.rfl' .., stop s (.inl rfl) fun c => x (hd c).2.2.1⟩, ⟨.rfl' .., stop s (.inr ⟨_, rfl⟩) fun c => x (hd c).2.2.1⟩]
    have mk : ∀ m, MadeOk L f F hard tenant v m → some m.record = w.found →
        (∀ o, r = .ok o → (m.account, m.pw) = (w.account, w.pw) ∧ o.secret = m.key) ∧
        ((m.account, m.pw) = (w.account, w.pw) → (hon ∨ ver → r ≠ .error .denied) ∧ (hon → r.isOk)) := by
      rintro m ⟨r', t', m₁, m₂, -, m₄, m₅⟩ e
      obtain rfl : r' = p.record := Except.ok.inj (m₁.symm.trans (k₃ _ e.symm))
      obtain rfl : t' = p.tag := Except.ok.inj (m₂.symm.trans tg)
      obtain ⟨u₁, u₂⟩ := c.2.2 _ _ _ m₅
      refine ⟨fun o eo => ⟨Prod.ext ((u₁ o eo).2.1.trans j₁) ?_, (u₁ o eo).2.2⟩, fun e => ?_⟩
      · exact (List.cons.inj (frame_same.1 (A _ _ m₄ j₂.2 ((u₁ o eo).1.trans j₂.1)))).1
      · cases Prod.mk.inj e with | intro e₁ e₂ => exact u₂ (e₂ ▸ j₂.1.symm) (e₁.trans j₁.symm)
    rcases r with e | o
    · refine ⟨fr, fun x => c.1 (by cases x; rfl), nofun, ?_⟩
      rw [if_neg (by simp [k₁])]
      refine ⟨nofun, nofun, fun m hm em => ⟨nofun, fun z => ⟨fun h n => ((mk m hm em).2 z).1 h ?_, fun u => ((mk m hm em).2 z).2 (hd u).1⟩⟩⟩
      cases e <;> first | rfl | cases n
    obtain ⟨o₁, o₂, o₃, o₄⟩ := c.2.1 o rfl
    dsimp only [Except.mapError]
    rcases fd : w.found with _ | old
    · refine ⟨fr, nofun, nofun, ?_⟩
      rw [if_neg (by simp [k₁])]
      exact ⟨nofun, nofun, fun m _ em => by simp [fd] at em⟩
    dsimp only
    rw [act_bind, show (lookup p.account : Act ℕ ℕ ℕ _).run d' = Pure.pure (_, d') from rfl, s.get, s.records]
    erw [pure_bind]
    have bad {e} (he : e = none ∨ e = some .conflict) (nd : ¬ due) : Closes L f F hard ver tenant v w hon due (.error e, d') := by
      rcases he with rfl | rfl <;> refine ⟨nofun, nofun, ?_⟩ <;>
        simp [k₁, denied, Except.map, nd, Except.isOk, Except.toBool]
    have fine {z : Option Bytes} (hz : due → z = some old) : Along (Tr L f F hard ver) (fun o t => Frame (Ids p.states) v t ∧
        Closes L f F hard ver tenant v w hon due o) ((if z ≠ some old then Web.fail .conflict else
          pure (new.elim (.done o.secret) fun pw => .passed ⟨o.account, pw, if moves then some o.handle else none, o.stale,
            o.secret, old⟩) : Act ℕ ℕ ℕ (Next ℕ)).run d') t := by
      by_cases x : z ≠ some old
      · rw [if_pos x]; exact ⟨fr, bad (.inr rfl) fun c => x (hz c)⟩
      rw [if_neg x]
      refine ⟨fr, by cases new <;> nofun, by cases new <;> nofun, ?_⟩
      rw [if_neg (by simp [k₁])]
      refine ⟨?_, fun _ => ⟨by simp [fd], ?_⟩, fun m hm em => ⟨fun _ => ⟨((mk m hm em).1 o rfl).1, ?_⟩,
        fun _ => ⟨fun _ => by cases new <;> nofun, fun _ => rfl⟩⟩⟩
      · cases new with
        | none => nofun
        | some pw =>
          rintro _ ⟨⟩
          refine ⟨o₂.trans j₁, k₅ _ rfl, rfl, o₁, fun h e => ?_⟩
          cases moves <;> cases e
          exact ⟨o₃ ▸ hp.2.2.1, fun y e => by
            obtain rfl : p.x = y := Option.some.inj (o₄.symm.trans e)
            exact k₆ rfl ▸ j₂⟩
      · rw [← k₄ (by simp [fd])]; cases new <;> rfl
      · rw [← ((mk m hm em).1 o rfl).2]; cases new <;> rfl
    rcases g : d.get <;> dsimp only
    · exact fine fun c => by rw [j₁, (hd c).2.2.2.2, Yard.record, fd]
    · exact ⟨fr, bad (.inl rfl) fun c => by simpa [g] using (hd c).2.2.2.1.1⟩
    · exact fine fun c => by simpa [g] using (hd c).2.2.2.1.1
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := j₃
    obtain ⟨a, b⟩ := enrolled_along (L := L) (f := f) (F := F) (hard := hard) (ver := ver) hp (fun c => ha c y ey) k₃ k₂
    rw [act_bind]
    refine (guarded_along a b d).bind ?_
    rintro ⟨_, d'⟩ t ⟨s, (⟨r, rfl, c, fr⟩ | ⟨rfl, fr, x⟩) | ⟨rfl, x, z⟩⟩
    rotate_left
    · exact ⟨fr, stop s (.inl rfl) fun c => (hd c).2.2.2.1.2.2 x⟩
    · rcases z with rfl | ⟨_, rfl⟩
      exacts [⟨.rfl' .., stop s (.inl rfl) fun c => x (hd c).2.2.1⟩, ⟨.rfl' .., stop s (.inr ⟨_, rfl⟩) fun c => x (hd c).2.2.1⟩]
    have sf : d'.stored = false := s.stored.trans st
    rcases r with e | rec
    · refine ⟨fr, fun _ h => (by simpa [Except.isOk, Except.toBool] using c.2.1 h), nofun, ?_⟩
      rw [if_pos k₁]
      refine ⟨fun n => c.1 ?_, nofun, fun _ _ => nofun, nofun, fun u => c.2.1 (hd u).1, by simp [sf]⟩
      cases e <;> first | rfl | cases n
    have mk (h : hon ∨ ver) : MadeOk L f F hard tenant v ⟨w.account, rec, w.pw, secret⟩ :=
      let ⟨e, x, z⟩ := c.2.2 rec rfl h; ⟨_, _, x, tg, hh, j₂.2, j₂.1 ▸ j₁ ▸ z⟩
    dsimp only [Except.mapError]
    rw [act_bind, show (swap p.account old rec : Act ℕ ℕ ℕ _).run d' = Pure.pure _ from rfl]
    erw [pure_bind]
    split_ifs with x₁ x₂ x₃ <;> refine ⟨fr, nofun, nofun, ?_⟩ <;> rw [if_pos k₁]
    · exact ⟨nofun, nofun, fun _ _ => nofun, nofun, fun u => (nomatch (s.swap.trans (hd u).2.2.2.1.2.1).symm.trans x₁), by simp [sf]⟩
    · exact ⟨nofun, nofun, fun _ _ => nofun, nofun, fun u => (x₂ (by rw [s.records, j₁, (hd u).2.2.2.2]; rfl)).elim, by simp [sf]⟩
    · refine ⟨nofun, nofun, fun k e => by rintro _ ⟨⟩; exact (k₄ k e).symm, fun _ => rfl, fun _ => rfl, fun _ h y ey k ek => ?_⟩
      obtain rfl : rec = y := by simpa [j₁] using ey
      obtain rfl : secret = k := by
        rcases q : w.key with _ | k' <;> rw [q] at ek <;> cases ek
        exacts [rfl, (k₄ _ q).symm]
      exact mk h
    · refine ⟨nofun, nofun, fun _ _ => nofun, nofun, fun u => (x₃ (s.swap.trans (hd u).2.2.2.1.2.1)).elim, fun _ h y ey k ek => ?_⟩
      obtain rfl : rec = y := by simpa [j₁] using ey
      obtain rfl : secret = k := by
        rcases q : w.key with _ | k' <;> rw [q] at ek <;> cases ek
        exact (k₄ _ q).symm
      exact mk h

end Sylvanite.Pw.Sure
