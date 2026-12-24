import Sylvanite.Proof.Math.Passwords.Yard.QuotaKit
/-! Moves bring no new tag, so the quota holds over them. -/
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web Account
open Sylvanite.Comp hiding pure
variable [Raid.Channel] {K St SK α : Type} {f : Bytes → Block} (shape : Bytes → Option Shape) (rates : Rate × Rate)
  (tenant : Bytes)

def Has (T : List Bytes) (h : Bytes) : Prop := ∀ t, tag "harden" tenant h = .ok t → t ∈ T
def HasRec (T : List Bytes) (y : Option Bytes) : Prop := ∀ b ∈ y, ∀ r, Record.read.all b = .ok r → Has tenant T r.handle
def JobOk (T : List Bytes) : Account.Job St × Slip → Prop
  | (.check p _ _ moves, x) => x.next → moves → p.record.handle.length = 32 ∧ Has tenant T p.record.handle
  | (.set p .., x) => x.mark = .sets → p.record.handle.length = 32 ∧ Has tenant T p.record.handle
def RenOk (T : List Bytes) (n : Renewal × Bool) : Prop := n.2 → ∀ h ∈ n.1.handle, h.length = 32 ∧ Has tenant T h
/-- Changes to the hidden password that have no handle yet. -/
def due : Option (Account.Job St × Slip) → Bool
  | some (.check _ _ new moves, x) => x.next && !moves && new.isSome
  | _ => false
def dueR : Option (Renewal × Bool) → Bool
  | some n => n.2 && n.1.handle.isNone
  | none => false

structure Inv (f : Bytes → Block) (T : List Bytes) (n : ℕ) (s : State K St SK) : Prop where
  kept : s.book.Kept rates f
  exposed : ∀ e ∈ s.book.exposed, e.2 ∈ T
  past : ∀ y ∈ s.past.map (·.2.1), HasRec tenant T y
  jobs : ∀ j, some j ∈ s.jobs → JobOk tenant T j
  renewals : ∀ r, some r ∈ s.renewals → RenOk tenant T r
  count : T.length + s.jobs.countP due + s.renewals.countP dueR ≤ n

variable {rates tenant} {T T' : List Bytes} {n : ℕ} {s : State K St SK}

omit [Raid.Channel] in
theorem Has.mono {h} (x : Has tenant T h) (e : T ⊆ T') : Has tenant T' h := fun t y => e (x t y)
omit [Raid.Channel] in
theorem JobOk.mono {j : Account.Job St × Slip} (x : JobOk tenant T j) (e : T ⊆ T') : JobOk tenant T' j := by
  obtain ⟨_ | _, _⟩ := j
  exacts [fun a b => (x a b).imp_right (·.mono e), fun a => (x a).imp_right (·.mono e)]
/-- The list with the tag of `h`. -/
def plus (tenant h : Bytes) (T : List Bytes) : List Bytes := (tag "harden" tenant h).toOption.toList ++ T
omit [Raid.Channel] in
theorem plus_has (h) : Has tenant (plus tenant h T) h := fun t e => by simp [plus, e, Except.toOption]
omit [Raid.Channel] in
theorem plus_sub (h) : T ⊆ plus tenant h T := List.subset_append_right ..
omit [Raid.Channel] in
theorem plus_len (h) : (plus tenant h T).length ≤ T.length + 1 := by
  unfold plus; cases (tag "harden" tenant h).toOption <;> simp

omit [Raid.Channel] in
theorem Inv.grow (i : Inv rates tenant f T n s) (e : T ⊆ T') {m} (l : T'.length + n ≤ T.length + m) : Inv rates tenant f T' m s :=
  { i with
    exposed := fun x y => e (i.exposed x y)
    past := fun y a b c r d => (i.past y a b c r d).mono e
    jobs := fun j a => (i.jobs j a).mono e
    renewals := fun r a b h c => (i.renewals r a b h c).imp_right (·.mono e)
    count := by have := i.count; omega }

/-- What a first step may send, if `k` more handles are allowed. -/
def Fine (tenant : Bytes) (T : List Bytes) (k : ℕ) (mark : Account.Job St → Mark) (next : Bool) : Next St → Prop
  | .send _ job => ∃ T', T ⊆ T' ∧ (∀ m, JobOk tenant T' (job, ⟨m, mark job, next⟩)) ∧
      (mark job = .named → (waiting job).tag ∈ T') ∧ ∀ m, T'.length + (due (some (job, ⟨m, mark job, next⟩))).toNat ≤ T.length + k
  | .passed r => RenOk tenant T (r, next) ∧ (dueR (some (r, next))).toNat ≤ k
  | .done _ => True

omit [Raid.Channel] in
theorem run_inv (i : Inv rates tenant f T n s) {d p mark next k} (h : Reads f s.records p (Fine tenant T k mark next)) :
    Under f (fun o => (∃ T, Inv rates tenant f T (n + k) o.2) ∧ o.2.records = s.records ∧ o.2.held = s.held ∧
      o.2.past = s.past ∧ ¬ o.1.any (·.2.2)) (s.run d p mark next) := by
  refine SP.map (h _ rfl rfl) ?_
  rintro ⟨r, d'⟩ ⟨e, e', z⟩
  dsimp only at e e' z ⊢
  rw [e, e']
  have c := i.count
  rcases r with _ | ⟨m, job⟩ | r | _
  · exact ⟨⟨T, i.grow (List.Subset.refl _) (by omega)⟩, rfl, rfl, rfl, by simp⟩
  · obtain ⟨T', a, b, g, l⟩ := z _ rfl
    have j := i.grow a (m := T'.length + n) (by omega)
    refine ⟨⟨T', { j with exposed := ?_, jobs := ?_, count := ?_ }⟩, rfl, rfl, rfl, by simp⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · split_ifs at hx with w
        · cases List.mem_singleton.1 hx; exact g w
        · cases hx
      · exact j.exposed x hx
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      exacts [j.jobs x hx, by cases List.mem_singleton.1 hx; exact b m]
    · have := l m
      simp only [List.countP_append, List.countP_singleton]
      generalize due _ = u at this ⊢
      cases u <;> simp at this ⊢ <;> omega
  · obtain ⟨a, l⟩ := z _ rfl
    refine ⟨⟨T, { i with renewals := ?_, count := ?_ }⟩, rfl, rfl, rfl, by simp⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      exacts [i.renewals x hx, by cases List.mem_singleton.1 hx; exact a]
    · simp only [List.countP_append, List.countP_singleton]
      generalize dueR _ = u at l ⊢
      cases u <;> simp at l ⊢ <;> omega
  · exact ⟨⟨T, i.grow (List.Subset.refl _) (by omega)⟩, rfl, rfl, rfl, by simp⟩

/-- Records that are held were stored. -/
def Held (s : State K St SK) : Prop := ∀ a, (s.held a).isSome → s.records a ∈ s.past.map (·.2.1)
def Good (rates : Rate × Rate) (tenant : Bytes) (f : Bytes → Block) (n : ℕ) (s : State K St SK) : Prop :=
  (∃ T, Inv rates tenant f T n s) ∧ Held s

omit [Raid.Channel] in
theorem start_inv (i : Inv rates tenant f T n s) (hh : Held s) {c d p mark next k}
    (h : ∀ w : Web K, w.tenant = tenant → Reads f s.records (p w) (Fine tenant T k mark next)) :
    Under f (fun o => Good rates tenant f (n + k) o.2) (s.start tenant c d p mark next) := by
  refine SP.bind (Gives.web { c with tenant } s.book.keys) ?_
  rintro (_ | w) z
  · exact ⟨⟨T, i.grow (List.Subset.refl _) (by omega)⟩, hh⟩
  · exact (run_inv i (h w (z w rfl))).mono fun _ x => ⟨x.1, fun a => by rw [x.2.1, x.2.2.1, x.2.2.2.1]; exact hh a⟩

omit [Raid.Channel] in
theorem set_fine {ρ} (w : Web K) (a pw keep old) {mark next k} (h : ∀ j, mark j = .sets ∧ 1 ≤ k ∨ mark j = .other) :
    Reads f ρ (Account.set (St := St) (SK := SK) shape w a pw keep old) (Fine tenant T k mark next) :=
  (Reads.party (.enrol ..)).map fun o e => by
    rcases h (.set o.2.1 o.2.2 old) with ⟨x, y⟩ | x
    · exact ⟨plus tenant o.2.1.record.handle T, plus_sub _, fun _ _ => ⟨e, plus_has _⟩, by simp [x],
        fun _ => by have := plus_len (tenant := tenant) (T := T) o.2.1.record.handle; simp [due]; omega⟩
    · exact ⟨T, .refl _, fun _ y => by simp [x] at y, by simp [x], fun _ => by simp [due]⟩

omit [Raid.Channel] in
theorem test_fine (i : Inv rates tenant f T n s) (w : Web K) (hw : w.tenant = tenant) (a x pw new) {next : Bool}
    (hn : next → new = none → pw = none ∨ (s.held a).isSome) (hh : Held s) :
    Reads f s.records (Account.test (St := St) (SK := SK) shape w a x new)
      (Fine tenant T ((next && new.isSome).toNat + (pw.isNone && s.foreign a).toNat) (s.tries a pw) next) := by
  refine (Reads.lookup a).bind fun o ho => ?_
  rcases o with _ | b
  · have e : s.records a = none := by rcases ho with h | h <;> simpa using h.symm
    exact (Reads.party (.any _)).map fun o _ => ⟨T, .refl _, fun _ _ => nofun, by
      simp only [State.tries, record, e]; split_ifs <;> simp_all, fun _ => by simp [due]⟩
  dsimp only
  rcases hr : Record.read.all b with _ | r
  · exact .throw' _
  have e : s.records a = some b := by
    rcases ho with h | h
    · exact h.symm
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h.symm; cases hr
  obtain ⟨T', t₁, t₂, t₃⟩ : ∃ T', T ⊆ T' ∧ (pw = none ∨ (s.held a).isSome → Has tenant T' r.handle) ∧
      T'.length ≤ T.length + (pw.isNone && s.foreign a).toNat := by
    by_cases g : pw = none ∧ s.foreign a
    · exact ⟨_, plus_sub r.handle, fun _ => plus_has _, by simpa [g.1, g.2] using plus_len _⟩
    · refine ⟨T, .refl _, fun z => i.past (some b) ?_ b rfl r hr, by omega⟩
      refine z.elim (fun z => ?_) fun z => e ▸ hh a z
      by_contra c
      exact g ⟨z, by simp only [State.foreign, e, Option.isSome_some, Bool.true_and]; exact decide_eq_true c⟩
  have nm (j : Account.Job St) (z : s.tries a pw j = .named) : pw = none := by
    simp only [State.tries] at z; split_ifs at z <;> simp_all
  dsimp only
  split_ifs
  · refine (Reads.party (.verify ..)).map fun o ⟨z, z'⟩ => ?_
    cases hr.symm.trans z
    refine ⟨T', t₁, fun _ x y => ⟨(Record.read_eq_ok.1 hr).1, t₂ (hn x (by simpa using y))⟩,
      fun y => t₂ (.inl (nm _ y)) _ (hw ▸ z'), fun _ => ?_⟩
    cases next <;> cases new <;> simp [due] <;> omega
  · refine (Reads.party (.lift _)).bind fun y hy => (Reads.party (.verify ..)).map fun o ⟨z, z'⟩ => ?_
    have := handle_eq hy (Record.read_eq_ok.1 hr).1 z
    exact ⟨T', t₁, fun _ _ => nofun, fun y => t₂ (.inl (nm _ y)) _ (by rw [this, hw] at z'; exact z'), fun _ => by simp [due]; omega⟩

omit [Raid.Channel] in
theorem begin_reads {ρ} (w : Web K) (v) {P} (h : match v with
    | .enrol a x => Reads f ρ (Account.set (St := St) (SK := SK) shape w a x none none) P
    | .check a x => Reads f ρ (Account.test (St := St) (SK := SK) shape w a x none) P
    | .change a x y => Reads f ρ (Account.test (St := St) (SK := SK) shape w a x (some y)) P) :
    Reads f ρ (Account.begin (St := St) (SK := SK) shape w v) P := by
  unfold Account.begin
  dsimp only
  split_ifs
  · exact .throw' _
  refine Reads.ready.bind fun _ _ => ?_
  cases v
  · refine (Reads.lookup _).bind fun _ _ => ?_
    split_ifs; exacts [.throw' _, h]
  all_goals exact h

omit [Raid.Channel] in
theorem count_set {β} {p : Option β → Bool} (hp : p none = false) {l : List (Option β)} {j x} (e : l[j]?.join = some x) :
    (l.set j none).countP p + (p (some x)).toNat = l.countP p := by
  replace e := Option.join_eq_some_iff.1 e
  induction l generalizing j with
  | nil => cases e
  | cons y l ih =>
    cases j with
    | zero => cases e; simp only [List.set_cons_zero, List.countP_cons, hp]; cases p (some x) <;> simp
    | succ j => have := ih e; simp only [List.set_cons_succ, List.countP_cons]; omega
omit [Raid.Channel] in
theorem mem_set {β} {l : List (Option β)} {j x} (h : some x ∈ l.set j none) : some x ∈ l :=
  (List.mem_or_eq_of_mem_set h).resolve_right nofun
omit [Raid.Channel] in
theorem mem_join {β} {l : List (Option β)} {j : ℕ} {x} (e : l[j]?.join = some x) : some x ∈ l :=
  List.mem_of_getElem? (Option.join_eq_some_iff.1 e)

omit [Raid.Channel] in
theorem set_stores (p : Waiting St) (secret old r) (d : Desk) (h : d.stored = false) :
    Under f (fun o => (∀ a, o.1 = .ok a → a = .done secret) ∧ (o.2.stored → ∃ e y,
      Record.bytes { p.record with envelope := e } = .ok y ∧ o.2.records = Function.update d.records p.account (some y)))
      ((resume (K := K) (SK := SK) r (.set p secret old)).run d) := by
  have := ((Reads.heard r).bind fun a _ => Reads.guarded (Gives.enrolled (f := f) (K := K) (SK := SK) p secret a)) d rfl h
  rw [resume, ← bind_assoc, act_bind]
  refine SP.bind this ?_
  rintro ⟨_ | y, d'⟩ ⟨a, b, c⟩
  · exact SP.pure' ⟨nofun, by simp_all⟩
  obtain ⟨e, c⟩ := c y rfl
  dsimp only at a b ⊢
  rw [act_bind]
  refine SP.bind (m := 0) (P := fun o => o.2.stored → o.2.records = Function.update d.records p.account (some y)) ?_ ?_
  · refine SP.pure' ?_
    split_ifs <;> simp_all
  · rintro ⟨_ | _, _⟩ z
    exacts [SP.pure' ⟨nofun, fun u => ⟨e, y, c, z u⟩⟩, SP.pure' ⟨by rintro _ ⟨⟩; rfl, fun u => ⟨e, y, c, z u⟩⟩]

omit [Raid.Channel] in
theorem reply_inv (i : Inv rates tenant f T n s) (hh : Held s) {d j job x} (e : s.jobs[j]?.join = some (job, x)) (r g k) :
    Under f (fun o => Good rates tenant f n o.2) (s.reply tenant d j job x r g k) := by
  have c := count_set (p := due) rfl e
  have ok := i.jobs _ (mem_join e)
  have c' := i.count
  obtain ⟨m, rfl⟩ : ∃ m, n = m + (due (some (job, x))).toNat := ⟨n - (due (some (job, x))).toNat, by omega⟩
  have i' (ρ) : Inv rates tenant f T m { s with records := ρ, jobs := s.jobs.set j none } :=
    { i with jobs := fun _ h => i.jobs _ (mem_set h), count := by dsimp only; omega }
  rcases job with ⟨p, old, new, moves⟩ | ⟨p, secret, old⟩
  · refine SP.bind (run_inv (i' _) (k := (due (some (.check p old new moves, x))).toNat) ?_) ?_
    · refine (Reads.heard _).bind fun _ _ => (Reads.guarded (.verified ..)).bind fun o ho => ?_
      cases old
      · exact .throw' _
      refine (Reads.lookup _).bind fun _ _ => ?_
      dsimp only
      generalize (Function.update s.records _ _) = ρ
      split
      · exact .throw' _
      refine .pure' ?_
      cases new
      · trivial
      cases moves
      · exact ⟨fun _ _ => nofun, by simp [due, dueR]⟩
      · exact ⟨fun a h b => by cases b; exact ho ▸ ok a rfl, by simp [due, dueR]⟩
    rintro ⟨o, t⟩ ⟨⟨T', z⟩, -, -, pa, st⟩
    refine SP.pure' ?_
    dsimp only at st ⊢
    simp only [st, Bool.false_eq_true, if_false, false_and, List.append_nil]
    exact ⟨⟨T', { z with past := by simpa only [show t.past = s.past from pa] using z.past }⟩, hh⟩
  · refine SP.bind (m := 0) (SP.map (m := 0) (T := fun o : Out × State K St SK => o.2.book = s.book ∧ o.2.jobs = s.jobs.set j none ∧
      o.2.renewals = s.renewals ∧ (o.1.any (·.2.2) → ∃ e y, Record.bytes { p.record with envelope := e } = .ok y ∧
        ∃ u, o.2.records = Function.update (Function.update s.records p.account u) p.account (some y)))
      (set_stores p secret old r _ rfl) ?_) ?_
    · rintro ⟨_ | a, d'⟩ ⟨u, v⟩
      swap; cases u a rfl
      all_goals exact ⟨rfl, rfl, rfl, fun w => let ⟨e, y, a, b⟩ := v w; ⟨e, y, a, _, b⟩⟩
    rintro ⟨o, ⟨_, ρ, _, _, _, _, _⟩⟩ ⟨rfl, rfl, rfl, st⟩
    refine SP.pure' ?_
    dsimp only at st ⊢
    have i₀ := i' ρ
    simp only [due, Bool.toNat_false, Nat.add_zero]
    by_cases w : o.any (·.2.2)
    swap
    · simp only [w, Bool.false_eq_true, if_false, false_and, List.append_nil]
      exact ⟨⟨T, { i₀ with }⟩, hh⟩
    obtain ⟨en, y, hy, u, rfl⟩ := st w
    simp only [w, if_true, true_and, Function.update_idem, waiting, Function.update_self]
    refine ⟨⟨T, { i₀ with past := fun z hz => ?_ }⟩, fun a ha => ?_⟩
    · rw [List.map_append, List.mem_append] at hz
      refine hz.elim (i.past z) fun hz => ?_
      split_ifs at hz with v
      · cases List.mem_singleton.1 hz
        rintro _ ⟨⟩ r hr
        rw [handle_eq hy (ok v).1 hr]; exact (ok v).2
      · cases hz
    · dsimp only at ha ⊢
      rw [List.map_append, List.mem_append]
      by_cases v : a = p.account
      · subst v
        rw [Function.update_self] at ha ⊢
        split_ifs at ha ⊢
        exacts [.inr (.head _), nomatch ha]
      · rw [Function.update_of_ne v] at ha ⊢
        exact .inl (hh a ha)

theorem step_inv (h : Good rates tenant f n s) (q : Op) :
    Under f (fun o => Good rates tenant f (n + q.brings s.foreign) o.2) (State.step shape rates tenant q s) := by
  obtain ⟨⟨T, i⟩, hh⟩ := h
  have same : Good rates tenant f n s := ⟨⟨T, i⟩, hh⟩
  have more (k) : Good rates tenant f (n + k) s := ⟨⟨T, i.grow (List.Subset.refl _) (by omega)⟩, hh⟩
  have raid (q : Raid.Op) (e : Under f (fun o => o.2.exposed = s.book.exposed) (Raid.Site.step shape rates false q s.book)) :
      Under f (fun o => Good rates tenant f n o.2 ∧ o.2.jobs = s.jobs) (s.raid shape rates q) :=
    SP.map ((Raid.step_kept shape i.kept false q).and e) fun o z =>
      ⟨⟨⟨T, { i with kept := z.1, exposed := fun x hx => i.exposed x (z.2 ▸ hx) }⟩, hh⟩, rfl⟩
  have send (t m x) := raid (.send t m x) (SP.bind (Under.any f _) (by rintro ⟨_ | _, _⟩ - <;> exact SP.pure' rfl))
  cases q <;> simp only [State.step]
  case key =>
    refine (raid .key (SP.bind (Under.any f _) ?_)).mono fun _ z => z.1
    rintro (_ | ⟨_, _, _⟩) -
    exacts [SP.pure' rfl, SP.bind (Under.any f _) fun _ _ => SP.pure' rfl]
  case load => exact (raid (.load _ _) (by exact SP.map (Under.any f _) fun _ _ => rfl)).mono fun _ z => z.1
  case corrupt j =>
    refine (raid (.corrupt j) ?_).mono fun _ z => z.1
    simp only [Raid.Site.step]
    cases s.book.secrets[j]?
    exacts [SP.pure' rfl, SP.map (Under.any f _) fun _ _ => rfl]
  case draw D =>
    split_ifs
    · refine (raid (.draw D) ?_).mono fun _ z => z.1
      simp only [Raid.Site.step]
      exact SP.ite (fun _ => rfl) fun _ => SP.map (Under.any f _) fun _ _ => rfl
    · exact same
  case send => exact (send ..).mono fun _ z => z.1
  case enrol c d a pw =>
    cases s.word pw
    · exact more _
    exact start_inv i hh fun w _ => begin_reads shape w _ (set_fine shape w _ _ _ _ fun _ => by cases pw <;> simp [Op.brings])
  case check c d a pw =>
    cases s.word pw
    · exact more _
    have e : (Op.check c d a pw).brings s.foreign =
        (decide (pw = none ∨ (s.held a).isSome) && (none : Option Bytes).isSome).toNat + (pw.isNone && s.foreign a).toNat := by
      cases pw <;> simp [Op.brings]
    exact e ▸ start_inv i hh fun w hw => begin_reads shape w _ (test_fine shape i w hw _ _ _ _ (fun z _ => of_decide_eq_true z) hh)
  case change c d a pw new =>
    rcases (s.word pw).bind fun x => (x, ·) <$> s.word new with _ | x
    · exact more _
    have e : (Op.change c d a pw new).brings s.foreign =
        (decide (new = none) && (some x.2).isSome).toNat + (pw.isNone && s.foreign a).toNat := by
      cases new <;> simp [Op.brings]
    exact e ▸ start_inv i hh fun w hw => begin_reads shape w _ (test_fine shape i w hw _ _ _ _ (fun _ => nofun) hh)
  case renew c d j =>
    rcases e : s.renewals[j]?.join with _ | r
    · exact same
    have c := count_set (p := dueR) rfl e
    have ok := i.renewals _ (mem_join e)
    have c' := i.count
    obtain ⟨m, rfl⟩ : ∃ m, n = m + (dueR (some r)).toNat := ⟨n - (dueR (some r)).toNat, by omega⟩
    refine start_inv (s := { s with renewals := s.renewals.set j none }) (T := T) (n := m) (k := (dueR (some r)).toNat)
      { i with renewals := fun _ h => i.renewals _ (mem_set h), count := by dsimp only; omega } hh fun w _ =>
        Reads.ready.bind fun _ _ => ?_
    obtain ⟨r, b⟩ := r
    rcases g : r.handle with _ | y
    · exact set_fine shape w _ _ _ _ fun _ => by cases b <;> simp [dueR, g]
    · exact (Reads.party (.rekey ..)).map fun o z => ⟨T, .refl _, fun _ u => z ▸ ok (by cases b <;> simp_all) y g,
        by cases b <;> simp, fun _ => by simp [due]⟩
  case answer d j src k =>
    rcases e : s.jobs[j]?.join with _ | ⟨job, x⟩
    · exact same
    cases src
    · exact SP.bind (send ..) fun ⟨r, t⟩ ⟨⟨⟨_, z⟩, z'⟩, u⟩ => SP.map (reply_inv z z' (u ▸ e) ..) fun _ y => y
    · exact .ite (fun _ => SP.map (reply_inv i hh e ..) fun _ y => y) fun _ => same
    · exact SP.map (reply_inv i hh e ..) fun _ y => y
  case steal a =>
    refine SP.pure' ?_
    dsimp only
    split
    · rename_i b y u v
      refine ⟨⟨T, { i with exposed := fun x hx => ?_ }⟩, hh⟩
      rcases List.mem_append.1 hx with hx | hx
      swap; · exact i.exposed x hx
      obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hx)
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hx
      refine i.past _ (hh a (by simp [u])) y v r ?_ t ?_
      · cases z : Record.read.all y <;> simp_all [Except.toOption]
      · cases z : tag "harden" tenant r.handle <;> simp_all [Except.toOption]
    · exact same
  case plant a y =>
    refine ⟨⟨T, { i with }⟩, fun b hb => ?_⟩
    by_cases e : b = a
    · simp [e] at hb
    · simp only [Function.update_of_ne e] at hb ⊢; exact hh b hb
  case restore j =>
    refine SP.pure' ?_
    rcases e : s.past[j]? with _ | x
    · exact same
    refine ⟨⟨T, { i with }⟩, fun b hb => ?_⟩
    by_cases g : b = x.1
    · subst g; simp only [Option.elim, Function.update_self]; exact List.mem_map_of_mem (List.mem_of_getElem? e)
    · simp only [Option.elim, Function.update_of_ne g] at hb ⊢; exact hh b hb

theorem Inv.within (i : Inv rates tenant f T n s) : ¬ Overdrawn rates n s.book := by
  have tags : (s.book.exposed.map (·.2)).dedup.length ≤ n :=
    ((List.nodup_dedup _).subperm fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ht); exact i.exposed e he).length_le.trans
      (by have := i.count; omega)
  have win t₀ t₁ (w : Window rates t₀ t₁) : s.book.calls.countP (fun c => c.1.2.1 ∈ s.book.exposed.map (·.2) ∧ t₀ ≤ c.2 ∧ c.2 ≤ t₁) ≤
      n * allowance rates t₀ t₁ := by
    have := countP_tags_le (l := (s.book.calls.filter fun c => t₀ ≤ c.2 ∧ c.2 ≤ t₁).map (·.1)) (c := allowance rates t₀ t₁)
      (fun t => by
        rw [List.countP_map, List.countP_filter]
        exact le_of_eq_of_le (List.countP_congr fun _ _ => by simp) (i.kept.metered.2 t₀ t₁ w t)) (s.book.exposed.map (·.2)).dedup
    rw [List.countP_map, List.countP_filter] at this
    exact (le_of_eq_of_le (List.countP_congr fun _ _ => by simp) this).trans (Nat.mul_le_mul_right _ tags)
  rintro (h | ⟨t₀, t₁, w, h | ⟨a, h⟩⟩)
  · omega
  · exact h.not_ge (win t₀ t₁ w)
  refine h.not_ge (le_trans ?_ (win t₀ t₁ w))
  rw [Raid.Site.online, ← List.countP_eq_length_filter]
  refine (List.Sublist.countP_le (List.dedup_sublist _)).trans ?_
  rw [← i.kept.1, List.countP_map]
  refine List.countP_mono_left fun c hc z => ?_
  simp only [Function.comp, decide_eq_true_eq] at z ⊢
  exact ⟨List.mem_map.2 ⟨_, z.2, rfl⟩, a c hc z.1 z.2⟩

variable (rates tenant)
/-- **The quota holds over moves**, for every hash function. -/
theorem never_overdrawn {Leak} (S : Scheme Bytes H Leak) (hard) {M : Model Bytes H} {good} (hM : M.Pointwise good)
    (A : Adv M Leak Op Op.Ans Unit) : (overdrawing shape rates tenant).play S hard A true = 0 := by
  refine Game.never S hard hM (g := overdrawing ..) (fun _ => True) (fun f s => Good rates tenant f s.2 s.1) (fun f => ?_)
    (fun f q s _ h => SP.map (step_inv shape h q) fun _ z => z) (fun _ _ _ h => h)
    (fun f _ s ⟨⟨_, h⟩, _⟩ => @decide_eq_false _ (Classical.propDecidable _) h.within)
    ((Cost.zero A).mono_weight (by rintro (_ | _ | _) <;> simp))
  exact ⟨⟨[], ⟨rfl, fun t₀ t₁ w id => by have := w.le; simp [Raid.Gave, Raid.cnt]; omega⟩, nofun, nofun, nofun, nofun, le_rfl⟩, nofun⟩

end Sylvanite.Pw.Yard
