import Sylvanite.Proof.Math.Passwords.Yard.PlaysBook
/-! Answers to calls that the layer runs itself. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ ι : Type} {tenant : Bytes} {shape : Bytes → Option Shape}

variable (tenant) in
/-- Within the answer, before the store is written. -/
structure Base (s : State K St SK) (w : Ways K St) (t : Hall K St SK) (job : Account.Job St) (e : Errand St) (clash : Bool)
    (z : Trio K St SK) : Prop where
  desk : z.desk
  core : Core tenant z.l.2 z.t.site
  same : (z.l.2.jobs = w.jobs ∧ z.l.2.renewals = w.renewals) ∧ z.l.2.records = w.records ∧ z.l.2.past = w.past
  later : Later e.number t.site z.t.site
  share : t.site.share z.t.site = z.t.site ∧ z.t.site.pw = t.site.pw ∧ z.t.site.stolen = t.site.stolen
  store : z.d.stored = false ∧ z.d.records = found s job clash
  idle : Idle t.site z.t.site

variable {s : State K St SK} {w : Ways K St} {t : Hall K St SK} {job : Account.Job St} {x : Slip} {e : Errand St} {clash : Bool}
  {z z' : Trio K St SK}

theorem Base.calm (b : Base tenant s w t job e clash z) (k : z.Calm z') : Base tenant s w t job e clash z' :=
  ⟨k.desk, (k.kept b.core).core, k.w ▸ b.same, k.t ▸ b.later, k.t ▸ b.share, by rw [k.d]; exact b.store, k.t ▸ b.idle⟩

theorem Base.ended (b : Base tenant s w t job e clash z) {ran rogue : Bool} {out : Except Why Seen}
    (tr : z.t.site.tried = t.site.tried + if ran ∧ x.mark = .guess ∧ out ≠ .error (some .badServer) then 1 else 0)
    (lo : z.t.site.lost = (t.site.lost || (ran && rogue && x.mark = .named)))
    (ha : Halts t (x.mark = .named && out.isOk && (record job).all fun y => (tenant, (waiting job).account, y) ∉ t.site.stolen) z.t) :
    Ended tenant s w t job x e ran rogue clash out z :=
  ⟨b.desk, b.core, b.same.1, b.later, b.share, tr, lo, .inl ⟨b.store.1, b.same.2⟩, ha⟩

/-- `tried`, `lost` and `stop` are those of `t`, and a slip of `t` remains. -/
def Even (t t' : Hall K St SK) : Prop :=
  t'.site.tried = t.site.tried ∧ t'.site.lost = t.site.lost ∧ t'.stop = t.stop ∧ (t.slipped → t'.slipped)

theorem Base.even (b : Base tenant s w t job e clash z) (v : Even t z.t) {ran rogue : Bool} {out : Except Why Seen}
    (h : x.mark ≠ .named ∧ x.mark ≠ .guess ∨ ¬ out.isOk ∧ ran = false) :
    Ended tenant s w t job x e ran rogue clash out z :=
  by
  refine b.ended (by rcases h with h | h <;> simp [h, v.1]) (by rcases h with h | h <;> simp [h, v.2.1])
    (.inr ⟨v.2.2.2, ?_, ?_⟩)
  · rcases h with h | h <;> simp [h, v.2.2.1]
  · rcases h with h | h <;> simp [h]

variable [Raid.Channel] {rates : Rate × Rate} {win : ∀ {K St SK}, ι → Hall K St SK → Prop}

theorem swap_V (b : Base tenant s w t job e clash z) (v : Even t z.t) (hx : x.mark ≠ .named ∧ x.mark ≠ .guess) {ran rogue y y'}
    (H : Holds z.t.site.made (waiting job).account (some y) (if x.mark = .sets then some rogue else none) (some y')) :
    let P z' := z'.t = z.t ∧ ∀ out, Ended tenant s w t job x e ran rogue clash out z'
    V shape rates @win z (swap (waiting job).account (record job) y) (Way.swap (waiting job).account clash y')
      (fun _ _ => P) fun _ => P := by
  intro P
  have no : P z := ⟨rfl, fun _ => b.even v (.inl hx)⟩
  have yes : P ⟨{ z.d with records := Function.update z.d.records (waiting job).account (some y), stored := true },
      ({ z.l.1 with stored := true }, { z.l.2 with
        records := Function.update z.l.2.records (waiting job).account (some y')
        past := z.l.2.past ++ y'.getRight?.toList.map ((waiting job).account, ·) }), z.t⟩ := ⟨rfl, fun out =>
    { no.2 out with
      desk := by have := b.desk; unfold Trio.desk at this ⊢; dsimp only; rw [this]
      core := { b.core with }
      store := .inr ⟨rfl, y, y', by rw [← b.store.2], by rw [← b.same.2.1], by rw [← b.same.2.2], H⟩ }⟩
  have c : (z.d.records (waiting job).account ≠ (record job)) ↔ clash := by
    rw [b.store.2, found, Function.update_self]; cases clash <;> cases (record job) <;> simp
  have hd := b.desk
  obtain ⟨d, ⟨d', l⟩, u⟩ := z
  obtain ⟨r', rfl⟩ : ∃ r, d' = { d with records := r } := ⟨_, hd⟩
  unfold V swap
  simp only [ExceptT.run, c]
  obtain ⟨_, _, _, _, _ | _ | _, _, _, _, _⟩ := d <;> cases clash <;>
    first | exact Over.pure yes | exact Over.pure ⟨rfl, no⟩ | exact Over.pure ⟨rfl, yes⟩

theorem store_V (b : Base tenant s w t job e clash z) (v : Even t z.t) (hx : x.mark ≠ .named ∧ x.mark ≠ .guess) {ran rogue y y' k}
    (H : Holds z.t.site.made (waiting job).account (some y) (if x.mark = .sets then some rogue else none) (some y')) :
    V shape rates @win z (swap (waiting job).account (record job) y >>= fun _ => pure (.done k))
      (Way.swap (waiting job).account clash y' >>= fun _ => pure (.done k))
      (Won tenant s w t job x e ran rogue clash) (Lost tenant s w t job x e ran rogue clash) :=
  ((swap_V b v hx H).mono (fun _ _ _ y => y) fun _ _ c => ⟨c.2 _, c.1 ▸ b.idle⟩).bind fun _ _ _ c =>
    .pure ⟨c.2 _, rfl, c.1 ▸ b.idle⟩

omit [Raid.Channel] in
theorem emits_opened {u u' : Raid.Site K St SK} {new new' nx old mv rd st v} {o : Opened} {mark : Account.Job St → Mark}
    (nw : Plans (u'.pw.map Prod.snd) new new' nx mv rd st) (hk : o.secret.length = 32) (hh : o.handle.length = 32) (i : Idle u u')
    (hv : mv = true → st = true → Sum.elim (fun y => y = o ∧ rd = false)
      (fun i => u'.opened[i]? = some o ∧ rd = true ∧ u'.pw.isSome) v) :
    Emits tenant u mark nx (new.elim (.done o.secret) fun pw =>
        .passed ⟨o.account, pw, if mv then some o.handle else none, o.stale, o.secret, old⟩)
      (Way.opened o.account new' o.secret (if mv then some v else none)) u' := by
  cases mv
  swap
  · obtain ⟨e₁, e₂⟩ := nw
    rcases new with _ | _ <;> rcases new' with _ | _ <;> cases e₁
    · exact ⟨rfl, i⟩
    · obtain ⟨rfl, e₃⟩ := e₂ rfl
      exact ⟨⟨rfl, rfl, hk, _, rfl, hh, hv rfl e₃⟩, i⟩
  obtain ⟨rfl, e₂, e₃⟩ := nw
  rcases new' with _ | _ | q
  · exact ⟨rfl, i⟩
  · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (e₃ rfl)
    rw [e]; exact ⟨⟨rfl, rfl, hk, rfl, e₂ _ rfl, e⟩, i⟩
  · exact ⟨⟨rfl, rfl, hk, rfl, e₂ _ rfl, rfl⟩, i⟩

theorem still_V (b : Base tenant s w t job e clash z) {old old'} (r : record job = some old) (ho : old = [] ↔ old' = .inl [])
    {k : Act K St SK α} {k' : Way K St SK β} {Q E} (v : V shape rates @win z k k' Q E)
    (no : ∀ y, y ≠ some .badServer → E y z) :
    V shape rates @win z (lookup (waiting job).account >>= fun y => if y ≠ some old then fail .conflict >>= fun (_ : PUnit) => k else k)
      (Way.still clash old' >>= fun _ => k') Q E := by
  have hg : z.l.1.get = z.d.get := by rw [b.desk]
  have c : z.d.records (waiting job).account = if clash then none else some old := by
    rw [b.store.2, found, Function.update_self, r]; rfl
  simp only [Way.still, bind_assoc]
  refine V.lookup (fun f => V.get ?_) (fun f => V.get ?_) fun f => V.get ?_ <;> rw [hg, f]
  · rw [c]; cases clash <;> simp
    exacts [v, .throw (no _ nofun)]
  · exact .throw (no _ nofun)
  · rw [c]; cases clash <;> by_cases q : old = [] <;> simp [← ho, q, eq_comm (a := [])]
    exacts [v, .throw (no _ nofun), .throw (no _ nofun), .throw (no _ nofun)]

theorem own_V (p : Pends tenant t.site job x e) (n : e.number = none)
    (b : Base tenant s w t job e clash z) (zt : z.t = t) (r) {ran rogue} :
    V shape rates @win z (Account.resume r job) (Way.resumeOwn e r clash)
      (Won tenant s w t job x e ran rogue clash) (Lost tenant s w t job x e ran rogue clash) := by
  subst zt
  have ev {z'} (k : z.Calm z') : Even z.t z'.t := by rw [k.t]; exact ⟨rfl, rfl, rfl, id⟩
  cases p with
  | named | again | sets => cases n
  | @other p k old m hh f =>
    rw [Account.resume, ← bind_assoc]
    refine ((((Frames.heard r).bind fun _ _ => Frames.guarded (Says.any _)).own b.desk).mono (fun _ _ _ y => y)
      fun _ _ k => ⟨(b.calm k).even (ev k) (.inl (by simp)), (b.calm k).idle⟩).bind ?_
    rintro _ _ _ ⟨rfl, -, y⟩
    exact store_V (b.calm y) (ev y) (by simp) ⟨rfl, rfl⟩
  | @mine p rc new new' m nx mv st f nw =>
    have en {z' out} (k : z.Calm z') : Ended tenant s w z.t _ ⟨m, .other, nx⟩ _ ran rogue clash out z' :=
      (b.calm k).even (ev k) (.inl (by simp))
    rw [Account.resume, ← bind_assoc]
    refine ((((Frames.heard r).bind fun a _ => Frames.guarded (Says.verified f mv a)).own b.desk).mono (fun _ _ _ y => y)
      fun _ _ k => ⟨en k, (b.calm k).idle⟩).bind ?_
    rintro o _ z₁ ⟨rfl, ⟨o₁, o₂, o₃, -⟩, k⟩
    rcases rc with _ | rc
    · exact .throw ⟨en k, (b.calm k).idle⟩
    · exact still_V (b.calm k) rfl (by simp) (.pure ⟨en k, o₂ ▸ emits_opened (k.t ▸ nw) o₁ (o₃ ▸ f.1.2.1) (b.calm k).idle
        fun _ _ => ⟨rfl, rfl⟩⟩) fun _ _ => ⟨en k, (b.calm k).idle⟩

theorem V.and {p : Act K St SK α} {x : Way K St SK β} {Q E} {P : Except Why α → Prop} (h : V shape rates @win z p x Q E)
    (s : SP (fun _ => 0) Call.fit (fun o => P o.1) (p.run z.d) 0) :
    V shape rates @win z p x (fun a a' z => Q a a' z ∧ P (.ok a)) fun y z => E y z ∧ P (.error y) :=
  (Echo.and h s).mono (by
    rintro ⟨_ | _, _⟩ ⟨⟨_ | _, _⟩, _⟩ ⟨y, p⟩
    exacts [⟨y.1, y.2, p⟩, y, y, ⟨y, p⟩])

/-- The answer is heard and the ledger gives a unit. -/
def gate (r : Except Why Bytes) : Act K St SK Unit := discard (Account.heard r) >>= fun _ => Way.reserve

theorem gate_V (hd : z.desk) (r : Except Why Bytes) : let ran := r.toOption.any (·.length < 2 ^ 23) && gives z.d
    V shape rates @win z (gate r) (Way.own (gate r)) (fun _ _ z' => ran ∧ z.Calm z') fun _ z' => ¬ ran ∧ z.Calm z' := by
  intro ran
  have f : Frames (fun _ => True) (gate r : Act K St SK Unit) := by
    simp only [gate, discard, map_const, Function.comp, bind_map_left]
    exact (Frames.heard r).bind fun _ _ => .reserve
  refine ((f.own hd).and (P := fun x => x.isOk = ran) ?_).mono (fun _ _ _ y => ⟨y.2.symm, y.1.2.2⟩)
    fun _ _ y => ⟨by rw [← y.2]; nofun, y.1⟩
  obtain ⟨x, d', e, e₁, -⟩ := reserve_run z.d
  rcases r with (_ | _ | _ | _ | _ | _ | _ | _ | _) | a
  any_goals exact rfl
  by_cases c : a.length < 2 ^ 23 <;> simp only [gate, Account.heard, c, if_true, if_false, ran, Except.toOption, Option.any_some]
  · show SP _ _ _ ((Way.reserve : Act K St SK Unit).run z.d) 0
    rw [e]; exact e₁.trans (by simp)
  · exact rfl

/-- `resume` after the gate, with the last steps `C` and `S`. -/
def after (C : Act K St SK Opened) (S : Act K St SK Bytes) : Account.Job St → Act K St SK (Account.Next St)
  | .check p record new mv => tail C >>= fun o => record.elim (fail .denied) fun old =>
      let k := pure (new.elim (.done o.secret) fun pw =>
        .passed ⟨o.account, pw, if mv then some o.handle else none, o.stale, o.secret, old⟩)
      lookup p.account >>= fun y => if y ≠ some old then fail .conflict >>= fun (_ : PUnit) => k else k
  | .set p k old => tail S >>= fun y => swap p.account old y >>= fun _ => pure (.done k)

omit [Raid.Channel] in
theorem resume_eq (r) (job : Account.Job St) : ∃ k, (Account.resume r job : Act K St SK _) = gate r >>= k := by
  have h {β} (f : Bytes → Act K St SK β) : ∃ k, (Account.heard r >>= fun a => Way.reserve >>= fun _ => f a) = gate r >>= k := by
    rcases r with (_ | _ | _ | _ | _ | _ | _ | _ | _) | a
    any_goals exact ⟨fun _ => throw none, rfl⟩
    refine ⟨fun _ => f a, ?_⟩
    simp only [gate, Account.heard]; split <;> rfl
  cases job <;> simp only [Account.resume, guarded_eq, bind_assoc] <;> exact h _

/-- The last step does not run. -/
theorem skip_V (b : Base tenant s w t job e clash z) (zt : z.t = t) {r}
    (hr : ¬ (r.toOption.any (·.length < 2 ^ 23) && gives z.d)) (v) {rogue} :
    V shape rates @win z (Account.resume r job) (Way.resumeRaid e r v clash)
      (Won tenant s w t job x e false rogue clash) (Lost tenant s w t job x e false rogue clash) := by
  subst zt
  obtain ⟨k, ek⟩ := resume_eq (K := K) (SK := SK) r job
  rw [ek]
  exact ((gate_V b.desk r).mono (fun _ _ _ y => y) fun _ _ y => ⟨(b.calm y.2).even (by rw [y.2.t]; exact ⟨rfl, rfl, rfl, id⟩)
    (.inr ⟨nofun, rfl⟩), (b.calm y.2).idle⟩).bind fun _ _ _ y => absurd y.1 hr

end Sylvanite.Pw.Yard
