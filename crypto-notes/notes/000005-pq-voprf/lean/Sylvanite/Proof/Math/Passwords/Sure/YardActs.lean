import Sylvanite.Proof.Math.Passwords.LiveRaid
import Sylvanite.Proof.Math.Passwords.WebLin
import Sylvanite.Spec.Passwords.YardLive
/-! What the steps of the machine do to a ledger that holds a number. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web Limit
variable {K St SK α β : Type}

theorem faulty_bind (c : Hon K St SK α) (k : α → Hon K St SK β) (f) :
    faulty (c >>= k) f = faulty c f >>= fun o => o.1.elim (.pure (none, o.2)) fun a => faulty (k a) o.2 := by
  induction c generalizing f with
  | pure a => rfl
  | sample p c ih => exact congrArg (Comp.sample p) (funext fun x => ih x f)
  | query q c ih =>
    have this (f) : Comp.query q (fun r => faulty (c r >>= k) f) = (Comp.query q fun r => faulty (c r) f) >>=
        fun o => o.1.elim (.pure (none, o.2)) fun a => faulty (k a) o.2 := congrArg (Comp.query q) (funext fun r => ih r f)
    rcases q with _ | _ | _ | _
    case rand | hard =>
      change faulty (.query _ fun r => c r >>= k) f = _
      simp only [faulty]; split; exacts [rfl, this _]
    all_goals exact this _

theorem deaf_faulty {P : α → Prop} {c : Hon K St SK α} (h : Deaf P c) (f) :
    Deaf (fun o => ∀ a, o.1 = some a → P a) (faulty c f) := by
  induction c generalizing f with
  | pure a => rintro _ ⟨⟩; exact h
  | sample p c ih => exact fun x => ih x (h x) f
  | query q c ih =>
    have this (f) : Deaf (fun o => ∀ a, o.1 = some a → P a) (.query q fun r => faulty (c r) f) :=
      ⟨h.1, fun r => ih r (h.2 r) f⟩
    rcases q with _ | _ | _ | _
    case rand | hard => simp only [faulty]; split; exacts [nofun, this _]
    all_goals exact this _

theorem surely_faulty {P : α → Prop} {c : Hon K St SK α} (h : Surely P c) (f) :
    Surely (fun o => ∀ a, o.1 = some a → P a) (faulty c f) := by
  induction c generalizing f with
  | pure a => exact .pure (by rintro _ ⟨⟩; exact h.out 0)
  | sample p c ih => exact ⟨fun m x => (ih x ⟨fun m => h.out m x⟩ f).out m⟩
  | query q c ih =>
    have this (f) : Surely (fun o => ∀ a, o.1 = some a → P a) (.query q fun r => faulty (c r) f) :=
      ⟨fun m r => ⟨Nat.zero_le _, (ih r ⟨fun m => (h.out m r).2⟩ f).out _⟩⟩
    rcases q with _ | _ | _ | _
    case rand | hard => simp only [faulty]; split; exacts [.pure nofun, this _]
    all_goals exact this _

theorem deaf_and {P Q : α → Prop} {c : Hon K St SK α} (h : Deaf P c) (h' : Surely Q c) : Deaf (fun a => P a ∧ Q a) c := by
  induction c with
  | pure a => exact ⟨h, h'.out 0⟩
  | sample p c ih => exact fun x => ih x (h x) ⟨fun m => h'.out m x⟩
  | query q c ih => exact ⟨h.1, fun r => ih r (h.2 r) ⟨fun m => (h'.out m r).2⟩⟩

theorem spends_free {Q} {R : Q → Type} {w : ∀ q, R q → ℕ} {P : α → Prop} {c : Comp Q R α} {n}
    (h : c.Spends w (fun a _ => P a) n) : Surely P c := ⟨fun m => by
  induction c generalizing n m with
  | pure a => exact h
  | sample p c ih => exact fun x => ih x (h x) m
  | query q c ih => exact fun r => ⟨Nat.zero_le _, ih r (h r).2 _⟩⟩

/-- `Once`, whichever calls of the host fail. -/
def OnceF (p : Party K St SK α) : Prop :=
  ∀ f m, (faulty p.run f).Spends missed (fun o m' => m + 1 ≤ m' + (o.1.any bad).toNat) (m + 1)

theorem OnceF.deaf {P} {p : Party K St SK α} (h : DeafE P p) : OnceF p :=
  fun f _ => ((deaf_faulty h.run f).spends _).mono fun _ _ e => by omega
theorem OnceF.bind {p : Party K St SK α} {k : α → Party K St SK β} (h : OnceF p) (hk : ∀ a, OnceF (k a)) : OnceF (p >>= k) :=
  fun f m => by
  rw [ExceptT.run_bind, faulty_bind]
  refine (h f m).bind ?_
  rintro ⟨_ | e | a, f'⟩ m' x
  · exact x
  · cases e <;> exact x
  · obtain ⟨n, rfl⟩ : ∃ n, m' = n + 1 := ⟨m' - 1, by simp [bad] at x; omega⟩
    exact (hk a f' n).mono fun o _ y => by simp [bad] at x; omega

theorem oncef_finalize (ps : List (Pending St)) (b) : OnceF (finalize ps b : Party K St SK _) := by
  induction ps generalizing b with
  | nil => exact .deaf (.pure (P := fun _ => True) trivial)
  | cons p ps ih =>
    refine OnceF.bind (.deaf (.check _ _)) fun _ f m => ?_
    rintro (_ | y)
    · exact ⟨by simp [missed], by
        change m + 1 ≤ m + 1 - 1 + 1; omega⟩
    · exact ⟨Nat.zero_le _, OnceF.bind (ih _) (fun _ => .deaf (.pure (P := fun _ => True) trivial)) f m⟩

theorem oncef_rw (p : Waiting St) (b) : OnceF (p.rw b : Party K St SK _) :=
  OnceF.bind (OnceF.bind (oncef_finalize _ _) fun _ => .deaf ((DeafE.need ..).mute.seq fun _ => (DeafE.check ..).seq fun _ =>
    .pure (P := fun _ => True) trivial)) fun _ => .deaf ((DeafE.hash ..).seq fun _ => (DeafE.call _).seq fun _ => DeafE.hash ..)
theorem oncef_enrolled (p : Waiting St) (x b) : OnceF (enrolled p x b : Party K St SK _) :=
  OnceF.bind (oncef_rw _ _) fun _ => .deaf (DeafE.seq ((DeafE.call (.rand 32)).seq fun _ => (DeafE.mask ..).seq fun _ =>
    (DeafE.hash ..).seq fun _ => .pure trivial) fun _ => (DeafE.lift _).mute)
theorem oncef_verified (p : Waiting St) (x b) : OnceF (verified p x b : Party K St SK _) :=
  OnceF.bind (oncef_rw _ _) fun _ => .deaf (DeafE.seq ((DeafE.check ..).seq fun _ => (DeafE.hash ..).seq fun _ =>
    (DeafE.check ..).seq fun _ => DeafE.mask ..) fun _ => .pure (P := fun _ => True) trivial)

def waiting' : Err → Bool := (· matches .limited _)
/-- Neither a refusal nor a wait. -/
def Mild (e : Err) : Prop := e ≠ .badServer ∧ waiting' e = false

theorem errs_lift {P} {x : Except Err α} (h : ∀ e, x = .error e → P e) : Errs P (lift x : Party K St SK _) := ⟨.pure h⟩
theorem put8_mild (b e) (h : put8 b = .error e) : Mild e := by
  unfold put8 at h; split_ifs at h <;> cases h; exact ⟨nofun, rfl⟩
theorem tag_mild (a b c e) (h : tag a b c = .error e) : Mild e := by
  unfold tag at h
  rcases x : put8 (str a) with e₁ | _ <;> rcases y : put8 b with e₂ | _ <;> rcases z : put8 c with e₃ | _ <;>
    simp only [x, y, z] at h <;> cases h <;> first | exact put8_mild _ _ x | exact put8_mild _ _ y | exact put8_mild _ _ z

variable (shape : Bytes → Option Shape) (w : Web K)
theorem mild_start (a x r n) : Errs Mild (start shape w a x r n : Party K St SK _) :=
  (Errs.need ⟨nofun, rfl⟩ _).bind fun _ => (errs_lift (tag_mild _ _ _)).bind fun _ => (errs_lift (put8_mild _)).bind fun _ =>
    (Errs.mapM (fun _ => (Errs.need ⟨nofun, rfl⟩ _).bind fun _ => (Errs.call _).bind fun _ =>
      (Errs.need ⟨nofun, rfl⟩ _).bind fun _ => (Errs.check ⟨nofun, rfl⟩ _).bind fun _ => .pure _) _).bind fun _ => .pure _
theorem mild_enrolment (k) : Errs Mild (enrolment shape k : Party K St SK _) := (Errs.need ⟨nofun, rfl⟩ _).bind fun _ => .pure _
theorem mild_enrol (a pw k) : Errs Mild (enrol shape w a pw k : Party K St SK _) :=
  Errs.bind (by cases k; exacts [.call _, .pure _]) fun _ => (Errs.call _).bind fun _ => (mild_enrolment ..).bind fun _ =>
    (Errs.hash ..).bind fun _ => (mild_start ..).bind fun _ => .pure _
theorem mild_rekey (o) : Errs Mild (rekey shape w o : Party K St SK _) :=
  (mild_enrolment ..).bind fun _ => (Errs.need ⟨nofun, rfl⟩ _).bind fun _ => (mild_start ..).bind fun _ => .pure _
omit shape w in
theorem read_mild (b e) (h : Record.read.all b = .error e) : Mild e := by
  have m : Mild .malformed := ⟨nofun, rfl⟩
  let K {γ} (p : Parser γ) : Prop := ∀ b e, p b = .error e → Mild e
  have bd {γ δ} {p : Parser γ} {f : γ → Parser δ} (a : K p) (c : ∀ x, K (f x)) : K (p >>= f) := fun b e x => by
    change (p b >>= fun o => f o.1 o.2) = _ at x
    rcases y : p b with e' | o <;> rw [y] at x
    · cases x; exact a _ _ y
    · exact c _ _ _ x
  have pu {γ} (a : γ) : K (pure a : Parser γ) := nofun
  have th {γ} : K (throw .malformed : Parser γ) := by rintro _ _ ⟨⟩; exact m
  have tk (n) : K (take n) := fun b e x => by unfold take at x; split_ifs at x <;> cases x; exact m
  have nm (n) : K (num n) := by unfold num; rw [map_eq_pure_bind]; exact bd (tk n) fun _ => pu _
  have st : K Stretch.read := bd (nm _) fun _ => bd (nm _) fun _ => bd (nm _) fun _ => by
    dsimp only; split_ifs; exacts [pu _, th]
  have rest : K (do pure (⟨← field8, ← take 32, ← Stretch.read, ← take num(64 + digestBytes)⟩ : Record)) :=
    bd (bd (nm _) tk) fun _ => bd (tk _) fun _ => bd st fun _ => bd (tk _) fun _ => pu _
  have rd : K Record.read := bd (nm _) fun _ => by
    dsimp only; split_ifs; exacts [bd th fun _ => rest, rest]
  unfold Parser.all at h
  rcases y : Record.read b with e' | o <;> rw [y] at h
  · cases h; exact rd _ _ y
  · change (if _ then _ else _) = _ at h
    split_ifs at h <;> cases h; exact m
theorem mild_verify (a pw) (b : Option Bytes) :
    Errs Mild (verify shape w a pw b : Party K St SK _) :=
  (Errs.hash ..).bind fun _ => Errs.bind (by
    cases b; exacts [.pure _, errs_lift (read_mild _)]) fun _ =>
    (Errs.hash ..).bind fun _ => (mild_start ..).bind fun _ => .pure _
theorem deaf_enrol (a pw k) : Mute (enrol shape w a pw k : Party K St SK _) :=
  DeafE.seq (by cases k; exacts [.call _, .pure trivial]) fun _ => (DeafE.call _).seq fun _ =>
    (DeafE.enrolment ..).seq fun _ => (DeafE.hash ..).seq fun _ => (DeafE.start ..).mute.seq fun _ => .pure trivial

/-- No response is read, nothing is written to the ledger, and an error is mild. -/
def Hush (p : Act K St SK α) : Prop :=
  ∀ d, Deaf (fun o => o.2.written = d.written ∧ ∀ e, o.1 = .error (some e) → Mild e) (p.run d)

namespace Hush
omit shape w
variable {p : Act K St SK α}
theorem bind {f : α → Act K St SK β} (h : Hush p) (hf : ∀ a, Hush (f a)) : Hush (p >>= f) := fun d => by
  rw [act_bind]
  refine (h d).bind ?_
  rintro ⟨e | a, d'⟩ x
  · exact ⟨x.1, fun _ y => x.2 _ (by cases y; rfl)⟩
  · exact (hf a d').mono fun _ y => ⟨y.1.trans x.1, y.2⟩
theorem pure (a : α) : Hush (Pure.pure a : Act K St SK α) := fun _ => ⟨rfl, nofun⟩
theorem map {f : α → β} (h : Hush p) : Hush (f <$> p) := by rw [map_eq_pure_bind]; exact h.bind fun _ => pure _
theorem none : Hush (throw none : Act K St SK α) := fun _ => ⟨rfl, nofun⟩
theorem fail {e} (h : Mild e := by exact ⟨nofun, rfl⟩) : Hush (fail e : Act K St SK α) :=
  fun _ => ⟨rfl, by rintro _ ⟨⟩; exact h⟩
theorem ite {c : Prop} [Decidable c] {q : Act K St SK α} (h : Hush p) (h' : Hush q) : Hush (if c then p else q) := by
  split_ifs; exacts [h, h']
theorem lookup (a) : Hush (lookup a : Act K St SK _) := fun d => ⟨rfl, by cases d.get <;> nofun⟩
theorem swap (a o n) : Hush (swap a o n : Act K St SK _) := fun d => by
  change Deaf _ (Comp.pure (if _ then _ else _))
  split_ifs
  · exact ⟨rfl, nofun⟩
  · exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨nofun, rfl⟩⟩
  all_goals exact ⟨rfl, nofun⟩
theorem party {c : Party K St SK α} (h : Mute c) (h' : Errs Mild c) : Hush (party c) := fun d =>
  (deaf_faulty (deaf_and h.run h'.run) d.faults).map (by
    rintro ⟨_ | e | _, _⟩ x
    exacts [⟨rfl, nofun⟩, ⟨rfl, by rintro _ ⟨⟩; exact (x _ rfl).2 _ rfl⟩, ⟨rfl, nofun⟩])
end Hush

theorem hush_set (a pw k o) : Hush (Account.set shape w a pw k o : Act K St SK _) :=
  (Hush.party (deaf_enrol ..) (mild_enrol ..)).map
theorem hush_test (a pw n) : Hush (Account.test shape w a pw n : Act K St SK _) := by
  have v (b) : Hush (party (verify shape w a pw b) : Act K St SK _) := .party (DeafE.verify ..).mute (mild_verify ..)
  unfold Account.test
  refine (Hush.lookup a).bind ?_
  rintro (_ | b)
  · exact (v _).map
  dsimp only
  cases Record.read.all b
  · exact .none
  exact .ite (v _).map ((Hush.party (DeafE.lift _).mute (.bytes ⟨nofun, rfl⟩ _)).bind fun _ => (v _).map)

def errIs (e : Err → Bool) : Except Why α → Bool | .error (some x) => e x | _ => false
abbrev badW : Except Why α → Bool := errIs (· matches .badServer)
abbrev waitW : Except Why α → Bool := errIs waiting'

variable (r : Rate) (now x : ℕ)
abbrev fee := charge (r, r) (x, x) 1 now

/-- The desk's ledger is that of `holding`, and nothing is written yet. -/
structure Holding (d : Desk) : Prop where
  rate : d.rate = r
  clock : d.now = now
  ledger : d.ledger = [some x, some 0] ++ (fee r now x).toOption.elim [] fun n => [some n.1, some 0]
  written : d.written = []

/-- The ledger keeps its number, the answer is not refused, and a wait is that of the ledger or `other`. -/
def Unspent (other : Prop) (o : Except Why α) (ws : List ℕ) : Prop :=
  ws.getLastD x = x ∧ badW o = false ∧ (waitW o → other ∨ ∃ e, fee r now x = .error e)
/-- A unit was taken, and came back unless the answer was refused. -/
def Ran (o : Except Why α) (ws : List ℕ) : Prop :=
  ∃ n, fee r now x = .ok n ∧ ws.getLastD x = (if badW o then n.1 else n.1 - r.every) ∧ waitW o = false

variable {r now x}
omit shape w in
theorem mild_idle {o : Except Why α} (h : ∀ e, o = .error (some e) → Mild e) : badW o = false ∧ waitW o = false := by
  rcases o with (_ | e) | _
  any_goals exact ⟨rfl, rfl⟩
  have := h e rfl
  exact ⟨by cases e <;> first | rfl | exact (this.1 rfl).elim, this.2⟩
omit shape w in
theorem fee_err {e} (h : fee r now x = .error e) : ∃ s, e = .limited s := by
  unfold fee charge at h; dsimp only at h; split_ifs at h <;> cases h; exact ⟨_, rfl⟩

omit shape w

theorem ready_run {d} (h : Holding r now x d) : (ready : Act K St SK _).run d =
    pure (((fee r now x).map fun _ => ()).mapError some, { d with ledger := d.ledger.drop 2, written := [x] }) := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := d
  obtain ⟨a, b, c, e⟩ := h
  dsimp only at a b c e
  subst a b c e
  unfold ready
  rw [act_bind]; erw [pure_bind]; dsimp only [List.cons_append, List.head?, Option.join, Option.bind, id, Option.elim]
  rw [act_bind]; erw [pure_bind]; dsimp only
  rw [act_bind]; erw [pure_bind]
  dsimp only [fee]
  cases charge _ _ _ _ <;> rfl

theorem guarded_run {d} (h : Holding r now x d) (p : Party K St SK α) : (Web.guarded p).run d = match fee r now x with
    | .error e => pure (.error (some e), { d with ledger := [], written := [x] })
    | .ok n => (fun o => (o.1, if badW o.1 then o.2 else { o.2 with ledger := [], written := [n.1, n.1 - r.every] })) <$>
      (party p).run { d with ledger := [some n.1, some 0], written := [n.1] } := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := d
  obtain ⟨a, b, c, e⟩ := h
  dsimp only at a b c e
  subst a b c e
  rw [guarded_split, act_bind]
  unfold reserved
  rw [act_bind]; erw [pure_bind]; dsimp only [List.cons_append, List.head?, Option.join, Option.bind, id, Option.elim]
  rw [act_bind]; erw [pure_bind]
  dsimp only [fee]
  cases charge _ _ _ _
  · rfl
  erw [pure_bind]
  dsimp only
  rw [act_bind, act_lift, bind_map_left, map_eq_pure_bind]
  simp only [party, ExceptT.run, bind_map_left]
  refine bind_congr ?_
  rintro ⟨_ | (_|_|_|_|_|_|_|_) | _, _⟩ <;> rfl

theorem ready_then {d} (h : Holding r now x d) {k : Act K St SK α} (hk : Hush k) :
    Deaf (fun o => Unspent r now x False o.1 o.2.written) ((ready >>= fun _ => k).run d) := by
  rw [act_bind, ready_run h, pure_bind]
  rcases e : fee r now x with c | n
  · obtain ⟨s, rfl⟩ := fee_err e
    exact ⟨rfl, rfl, fun _ => .inr ⟨_, e⟩⟩
  · exact (hk _).mono fun o y => ⟨by rw [y.1]; rfl, (mild_idle y.2).1, fun z => by rw [(mild_idle y.2).2] at z; cases z⟩

theorem begin_idle (shape) (w : Web K) (a) {d} (h : Holding r now x d) :
    Deaf (fun o => Unspent r now x False o.1 o.2.written) ((Account.begin shape w a : Act K St SK _).run d) := by
  have z : Deaf (fun o => Unspent r now x False o.1 o.2.written) ((fail .malformed : Act K St SK (Account.Next St)).run d) :=
    ⟨by rw [h.written]; rfl, rfl, nofun⟩
  unfold Account.begin
  cases a <;> dsimp only <;> split_ifs
  any_goals exact z
  · exact ready_then h ((Hush.lookup _).bind fun _ => .ite .fail (hush_set _ _ _ _ _ _))
  all_goals exact ready_then h (hush_test _ _ _ _ _)

theorem renew_idle (shape) (w : Web K) (n) {d} (h : Holding r now x d) :
    Deaf (fun o => Unspent r now x False o.1 o.2.written) ((Account.renew shape w n : Act K St SK _).run d) :=
  ready_then h (by
    cases n.handle
    exacts [hush_set _ _ _ _ _ _, (Hush.party (DeafE.rekey ..).mute (mild_rekey ..)).map])

/-- A guarded step and a quiet rest. -/
theorem guarded_then {d} (h : Holding r now x d) {p : Party K St SK α} (hp : OnceF p) (hp' : Errs (waiting' · = false) p)
    {k : α → Act K St SK β} (hk : ∀ a, Hush (k a)) (m) (hm : ∀ n, fee r now x = .ok n → 1 ≤ m) :
    ((Web.guarded p >>= k).run d).Spends missed (fun o m' => (Unspent r now x False o.1 o.2.written ∨ Ran r now x o.1 o.2.written) ∧
      m ≤ m' + (badW o.1).toNat) m := by
  rw [act_bind, guarded_run h]
  rcases e : fee r now x with c | n
  · obtain ⟨s, rfl⟩ := fee_err e
    exact ⟨.inl ⟨rfl, rfl, fun _ => .inr ⟨_, e⟩⟩, Nat.le_add_right ..⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hm n e; omega⟩
  simp only [party, ExceptT.run, bind_map_left]
  refine ((hp d.faults m).and_all ((surely_faulty hp'.run d.faults).out 0)).bind ?_
  rintro ⟨_ | c | a, _⟩ m' ⟨y, z⟩
  · exact ⟨.inr ⟨n, e, rfl, rfl⟩, y⟩
  · have := z _ rfl _ rfl
    cases c <;> first | exact ⟨.inr ⟨n, e, rfl, this⟩, y⟩
  · refine ((hk a _).spends m').mono ?_
    rintro o _ ⟨rfl, u, v⟩
    have := mild_idle v
    exact ⟨.inr ⟨n, e, by rw [u, this.1]; rfl, this.2⟩, by simp [bad] at y; omega⟩

theorem resume_fate (a : Except Why Bytes) (j : Account.Job St) {d} (h : Holding r now x d) (m)
    (hm : ∀ n, fee r now x = .ok n → 1 ≤ m) :
    ((Account.resume a j : Act K St SK _).run d).Spends missed (fun o m' =>
      (Unspent r now x (¬ a.isOk) o.1 o.2.written ∨ a.isOk ∧ Ran r now x o.1 o.2.written) ∧ m ≤ m' + (badW o.1).toNat) m := by
  have nl (p : Waiting St) (y) : Errs (waiting' · = false) (p.rw y : Party K St SK _) :=
    (Errs.agree (P := (waiting' · = false)) rfl rfl ..).bind fun _ => .rw ..
  have key {k : Bytes → Act K St SK (Account.Next St)} (hk : ∀ y, ((k y).run d).Spends missed (fun o m' =>
      (Unspent r now x False o.1 o.2.written ∨ Ran r now x o.1 o.2.written) ∧ m ≤ m' + (badW o.1).toNat) m) :
      ((Account.heard a >>= k).run d).Spends missed (fun o m' =>
      (Unspent r now x (¬ a.isOk) o.1 o.2.written ∨ a.isOk ∧ Ran r now x o.1 o.2.written) ∧ m ≤ m' + (badW o.1).toNat) m := by
    have i : d.written.getLastD x = x := by rw [h.written]; rfl
    rw [act_bind]
    rcases a with (_ | c) | y
    · exact ⟨.inl ⟨i, rfl, nofun⟩, Nat.le_add_right ..⟩
    · cases c <;> exact ⟨.inl ⟨i, rfl, fun _ => .inl nofun⟩, Nat.le_add_right ..⟩
    · unfold Account.heard; dsimp only; split_ifs
      · exact (hk y).mono fun _ _ e => ⟨e.1.imp (fun e => ⟨e.1, e.2.1, fun z => (e.2.2 z).imp_left False.elim⟩) (⟨rfl, ·⟩), e.2⟩
      · exact ⟨.inl ⟨i, rfl, nofun⟩, Nat.le_add_right ..⟩
  cases j with
  | check p rec new moves =>
    refine key fun y => guarded_then h (oncef_verified _ _ _) ((nl ..).bind fun _ => (Errs.disclose (P := (waiting' · = false)) rfl ..).bind fun _ => .pure _)
      (fun o => ?_) m hm
    cases rec
    · exact .fail
    · exact (Hush.lookup _).bind fun _ => .ite (Hush.bind .fail fun _ => .pure _) (.pure _)
  | set p s old =>
    exact key fun y => guarded_then h (oncef_enrolled _ _ _) ((nl ..).bind fun _ => (Errs.enclose ..).bind fun _ => Errs.bytes (P := (waiting' · = false)) rfl _)
      (fun o => (Hush.swap _ _ _).bind fun _ => .pure _) m hm

theorem faulty_nil (c : Hon K St SK α) : faulty c [] = (fun a => (some a, [])) <$> c := by
  induction c with
  | pure a => rfl
  | sample p c ih => exact congrArg (Comp.sample p) (funext ih)
  | query q c ih => rcases q with _ | _ | _ | _ <;> exact congrArg (Comp.query _) (funext ih)

/-- On the desk of `holding`, `ready` and `guarded` act as on the ledger of Spec/Passwords/Limit with the entry `x`. -/
theorem ledger_cell [Raid.Channel] (r now x) (d : Desk) (p : Party K St SK α) :
    let d := { holding r now x d with written := [], faults := [] }
    (fun o => (o.1, o.2.written.getLastD x)) <$> (ready : Act K St SK _).run d =
      pure (((reserve r now (fun _ => x) 0).map fun _ => ()).mapError some, x) ∧
    (fun o => (o.1, o.2.written.getLastD x)) <$> (Web.guarded p).run d =
      (fun o => ((o.1.bind id).mapError some, o.2 0)) <$> Limit.guarded r now (fun _ => x) 0 p := by
  intro d
  have h : Holding r now x d := ⟨rfl, rfl, rfl, rfl⟩
  rw [ready_run h, guarded_run h, Limit.guarded, reserve]
  dsimp only [fee]
  cases charge (r, r) (x, x) 1 now
  · exact ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  simp only [party, ExceptT.run, Functor.map_map]
  erw [faulty_nil, Functor.map_map, Functor.map_map]
  congr 1; funext o
  rcases o with (_|_|_|_|_|_|_|_) | _ <;> simp [settle, bad, errIs, Except.mapError, Except.bind]

end Sylvanite.Pw.Yard
