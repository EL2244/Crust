import Sylvanite.Proof.Math.Passwords.RaidFreeTri
/-! Steps of the raid on cells from states that differ in the password and the data keys. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Harden (Par Nm Z Cfg Net Waiting Opened Web Record enrol verify rekey start serve_cost web_cost)
variable [Channel]

abbrev PW := Option (PMF Bytes × Bytes)

def OR' (o o' : Opened) : Prop := o.account = o'.account ∧ o.handle = o'.handle ∧ o.secret.length = 32 ∧
  o'.secret.length = 32 ∧ Option.Rel (fun x x' : Bytes => x.length = num(digestBytes) ∧ x'.length = num(digestBytes)) o.stale o'.stale
def MR (m m' : Made) : Prop := m' = { m with secret := m'.secret } ∧ m.secret.length = 32 ∧ m'.secret.length = 32

structure WR (p p' : Waiting St') : Prop where
  eq : p' = { p with x := p'.x }
  len : p.x.length = num(digestBytes) ∧ p'.x.length = num(digestBytes)
  left : ∀ q ∈ p.states, q.1.isLeft

inductive KR (n : ℕ) (x x' : Bytes) : Kind → Kind → Prop
  | set {k k'} : k.length = 32 → k'.length = 32 → KR n x x' (.set k) (.set k')
  | named {r st} : KR n x x' (.named r st) (.named r st)
  | own {i h st} : (h = false → x = x') → i < n → KR n x x' (.own i h st) (.own i h st)

structure JR (n : ℕ) (j j' : Job St') : Prop where
  tenant : j'.tenant = j.tenant
  msg : j'.msg = j.msg
  p : WR j.p j'.p
  kind : KR n j.p.x j'.p.x j.kind j'.kind

structure SR (d d' : PW) (s s' : Site ℕ St' ℕ) : Prop where
  eq : s' = { s with pw := d', opened := s'.opened, made := s'.made, jobs := s'.jobs }
  pw : s.pw = d
  law : d.map Prod.fst = d'.map Prod.fst
  opened : List.Forall₂ (fun o o' => OR' o o' ∧ d.isSome) s.opened s'.opened
  made : List.Forall₂ (fun m m' => MR m m' ∧ d.isSome) s.made s'.made
  jobs : List.Forall₂ (Option.Rel fun j j' => JR s.made.length j j' ∧ d.isSome) s.jobs s'.jobs

theorem JR.mono {n n' j j'} (h : JR n j j') (e : n ≤ n') : JR n' j j' :=
  ⟨h.tenant, h.msg, h.p, by have := h.kind; generalize j.kind = a, j'.kind = b at this; cases this; exacts [.set ‹_› ‹_›, .named, .own ‹_› (by omega)]⟩

def ksOf (s s' : Site ℕ St' ℕ) : List Bytes := List.zipWith (fun m m' : Made => xor m.secret m'.secret) s.made s'.made

theorem forall₂_get {α β} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') (i : ℕ) : Option.Rel R l[i]? l'[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons h _ ih => cases i; exacts [.some h, ih _]

theorem forall₂_set {α β} {R : α → β → Prop} {l l' a b} (h : List.Forall₂ R l l') (e : R a b) (i : ℕ) :
    List.Forall₂ R (l.set i a) (l'.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h t ih => cases i; exacts [.cons e t, .cons h (ih _)]

theorem rel_join {α β} {R : α → β → Prop} {o o'} (h : Option.Rel (Option.Rel R) o o') : Option.Rel R o.join o'.join := by
  cases h; exacts [‹_›, .none]

theorem ER.list {α β} {R : α → β → Prop} {r r'} (h : ER R r r') :
    List.Forall₂ R r.toOption.toList r'.toOption.toList ∧ (r.map fun _ => ()) = (r'.map fun _ => ()) ∧ r.isOk = r'.isOk := by
  rcases r with _ | _ <;> rcases r' with _ | _
  exacts [by cases h; exact ⟨.nil, rfl, rfl⟩, h.elim, h.elim, ⟨.cons h .nil, rfl, rfl⟩]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par} {F : Fr} {C : Ctx ef blank}
  {shape : Bytes → Option Shape} {rates : Rate × Rate} {d d' : PW} {s s' : Site ℕ St' ℕ} {ε : ℝ≥0∞} {k : ℕ}

/-- The records, the guesses and the jobs are as before. -/
def Keeps (s u : Site ℕ St' ℕ) : Prop := u.made = s.made ∧ u.tried = s.tried ∧ u.jobs = s.jobs

theorem send_tri (h : SR d d' s s') (tenant msg n) : Tri hard S X ver π F C 0 0 (s.send shape rates tenant msg n) (s'.send shape rates tenant msg n)
    fun o o' => o.1 = o'.1 ∧ SR d d' o.2 o'.2 ∧ Keeps s o.2 ∧ Keeps s' o'.2 := by
  obtain ⟨e, h⟩ := h
  rw [e]
  refine (Tri.same (logged_cost (serve_cost shape ..).run _)).zb ?_
  rintro ⟨_ | ⟨_, _, _⟩, _⟩ _ ⟨rfl, -⟩ <;>
    exact .pure' ⟨rfl, ⟨rfl, h, ‹_›, ‹_›, ‹_›, ‹_›⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Equal answers, related sites, the same records and guesses. -/
def Plain (d d' : PW) (s s' : Site ℕ St' ℕ) {α} (o o' : α × Site ℕ St' ℕ) : Prop :=
  o.1 = o'.1 ∧ SR d d' o.2 o'.2 ∧ o.2.made = s.made ∧ o'.2.made = s'.made ∧ o.2.tried = s.tried

theorem begin_tri (h : SR d d' s s') (c) {f f'}
    (hf : ∀ w, PTri hard S X ver π F C 0 0 (f w) (f' w) fun r r' => r.1 = r'.1 ∧ WR r.2.1 r'.2.1 ∧
      KR s.made.length r.2.1.x r'.2.1.x r.2.2 r'.2.2 ∧ d.isSome) :
    Tri hard S X ver π F C 0 0 (s.begin c f) (s'.begin c f') (Plain d d' s s') := by
  have hk : s'.keys = s.keys := by rw [h.eq]
  unfold Site.begin
  rw [hk]
  refine ((PTri.same (web_cost ..)).zb (Ψ := fun r r' => r.1 = r'.1 ∧ WR r.2.1 r'.2.1 ∧
      KR s.made.length r.2.1.x r'.2.1.x r.2.2 r'.2.2 ∧ d.isSome) fun w _ e => by rw [← e.1]; exact hf w).run.zb ?_
  rintro (_ | ⟨m, p, b⟩) (_ | ⟨_, p', b'⟩) e <;> simp only [ER] at e
  · cases e
    exact .pure' ⟨rfl, ⟨by rw [h.eq], h.pw, h.law, h.opened, h.made, List.rel_append h.jobs (.cons .none .nil)⟩, rfl, rfl, rfl⟩
  obtain ⟨rfl, hp, hb, hd⟩ := e
  refine .pure' ⟨rfl, ⟨?_, h.pw, h.law, h.opened, h.made,
    List.rel_append h.jobs (.cons (.some ⟨⟨rfl, rfl, hp, hb⟩, hd⟩) .nil)⟩, rfl, rfl, rfl⟩
  dsimp only
  rw [hp.eq, h.eq]; cases hb <;> rfl

theorem start_tri (w a r n) {x x' : Bytes} (hx : x.length = num(digestBytes) ∧ x'.length = num(digestBytes)) :
    PTri hard S X ver π F C 0 0 (start shape w a x r n) (start shape w a x' r n) fun o o' => o.1 = o'.1 ∧ WR o.2 o'.2 ∧
      o.2.x = x ∧ o'.2.x = x' := by
  refine (PTri.same (.need ..)).zb ?_
  rintro key _ ⟨rfl, -⟩
  refine (PTri.same (.lift _)).zb ?_
  rintro t _ ⟨rfl, -⟩
  refine (PTri.same (.lift _)).zb ?_
  rintro _ _ ⟨rfl, -⟩
  refine PTri.zb (Φ := fun l l' => l = l' ∧ ∀ q ∈ l, q.2.1.isLeft) ?_ ?_
  · induction n with
    | zero => exact .pure' ⟨rfl, by simp⟩
    | succ n ih =>
      simp only [List.replicate_succ, List.mapM_cons]
      refine (PTri.ask _ _ _ (hx.1.trans hx.2.symm)).zb ?_
      rintro _ _ ⟨rfl, e⟩
      refine ih.zb ?_
      rintro _ _ ⟨rfl, e'⟩
      exact .pure' ⟨rfl, by simpa [e] using e'⟩
  · rintro l _ ⟨rfl, e⟩
    exact .pure' ⟨rfl, ⟨rfl, hx, List.forall_mem_map.2 e⟩, rfl, rfl⟩

theorem nameOf_tri (r t) : PTri hard S X ver π F C 0 0 (nameOf r t) (nameOf r t) Eq := by
  refine (PTri.same (P := fun _ => True) ((SpP.hash ..).zb fun _ _ => ?_)).mono fun _ _ e => e.1
  split; exacts [.pure' trivial, .throw' _]

theorem sym_tri {q q' : Sym} {Φ} (h : ∀ s s', RT π F s s' → BisL (fun o o' => Φ o.1 o'.1 ∧ RT π F o.2 o'.2)
    (tcall ef ob blank hard S X ver π true (.oprf (.finalize (.inr q) [])) s)
    (tcall ef ob blank hard S X ver π true (.oprf (.finalize (.inr q') [])) s')) :
    PTri hard S X ver π F C 0 0 (sym q) (sym q') Φ :=
  .call (q := .oprf (.finalize (.inr q) [])) (q' := .oprf (.finalize (.inr q') [])) (.of_bis h)

theorem enrolledS_tri (he : ¬ F.exact) {p p'} (h : WR p p') (r) : PTri hard S X ver π F C 0 0 (enrolledS p r) (enrolledS p' r) Eq := by
  rw [h.eq]
  refine (PTri.agree _ h.left r).zb ?_
  rintro y _ rfl
  refine (PTri.same (.lift _)).zb ?_
  rintro _ _ ⟨rfl, -⟩
  refine PTri.zb (Φ := fun _ _ => True) ?_ fun _ _ _ => .pure' rfl
  simp only [discard, Functor.mapConst, Function.comp_def]
  exact (sym_tri fun _ _ => made_bis he _ _).map fun _ _ _ => trivial

theorem opens_rel {p p'} (h : WR p p') (st) {k k' : Bytes} (hk : k.length = 32) (hk' : k'.length = 32) :
    OR' (opens p st k) (opens p' st k') := by
  have hl := h.len
  rw [h.eq]
  exact ⟨rfl, rfl, hk, hk', by cases st; exacts [.none, .some hl]⟩

theorem namedS_tri (g) {p p'} (h : WR p p') (st r) :
    PTri hard S X ver π F C 0 1 (namedS g p st r) (namedS g p' st r) OR' := by
  have ho := fun k k' => opens_rel h st (k := k) (k' := k')
  rw [h.eq] at ho ⊢
  refine PTri.zb (Φ := fun _ _ => True) ?_ fun _ _ _ => (PTri.same (.check ..)).zb fun _ _ _ => (nameOf_tri ..).zb ?_
  · simp only [discard, Functor.mapConst, Function.comp_def]
    exact (PTri.agree _ h.left r).map fun _ _ _ => trivial
  rintro nm _ rfl
  refine (PTri.same (.check ..)).zb ?_
  rintro _ _ ⟨-, e⟩
  refine (PTri.cell_tag ..).zb ?_
  rintro t _ rfl
  refine (PTri.same (.check ..)).zb fun _ _ _ => (PTri.cell_pad ..).bz fun _ _ c => .pure' (ho _ _ ?_ ?_) <;>
    simp only [decide_eq_true_eq] at e <;> simp [xor_length, c.1, c.2, e]

theorem ownS_tri (i hd) {k k' : Bytes} (hk : k.length = 32) (hk' : k'.length = 32) {p p'} (h : WR p p') (st r)
    (hx : hd = false → (p.x = F.x ↔ p'.x = F.x')) : PTri hard S X ver π F C 0 0 (ownS i hd k p st r) (ownS i hd k' p' st r) OR' := by
  unfold ownS
  rw [show p'.states = p.states by rw [h.eq]]
  refine (PTri.agree _ h.left r).zb ?_
  rintro y _ rfl
  refine (sym_tri (Φ := Eq) fun _ _ => same_bis _ (by cases hd <;> simp [hx]) _ _).zb ?_
  rintro (_ | _) _ rfl
  · exact .throw' _
  · exact .pure' (opens_rel h st hk hk')

theorem ownS_any (i hd k k') {p p'} (h : WR p p') (st r) :
    Tri hard S X ver π F C 0 0 (ownS i hd k p st r).run (ownS i hd k' p' st r).run fun a b =>
      (∃ e, a = .error e ∧ b = .error e) ∨ Site.tries false a = 1 ∧ Site.tries false b = 1 := by
  unfold ownS
  rw [show p'.states = p.states by rw [h.eq]]
  refine (PTri.agree _ h.left r).run.zb ?_
  rintro (_ | y) (_ | _) e <;> cases e
  · exact .pure' (.inl ⟨_, rfl, rfl⟩)
  refine (sym_tri (Φ := fun _ _ => True) ?_).run.zb ?_
  · rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e; exact .pure ⟨trivial, e⟩
  · rintro (_ | _ | _) (_ | _ | _) x <;>
      first | exact .pure' (.inr ⟨rfl, rfl⟩) | exact x.elim | (cases x; exact .pure' (.inl ⟨_, rfl, rfl⟩))

theorem stolenS_tri (he : F.exact) (i : ℕ) {m m'} (h : MR m m') (hi : F.ks[i]? = some (xor m.secret m'.secret)) :
    PTri hard S X ver π F C (C.Q / 2 ^ 256) 1 (stolenS i m) (stolenS i m') Eq := by
  obtain ⟨e, hk, hk'⟩ := h
  rw [e] at hi ⊢
  refine (PTri.same (.lift _)).zb ?_
  rintro r _ ⟨rfl, -⟩
  refine (nameOf_tri ..).zb ?_
  rintro nm _ rfl
  have := PTri.fresh (hard := hard) (S := S) (X := X) (ver := ver) (π := π) (C := C) he i m.kref nm hk hk' hi (Ψ := Eq)
    (f := fun head => cell nm (true, [head, str "harden", m.account]) >>= fun t =>
      lift { r with envelope := head ++ t.take num(digestBytes) }.bytes)
    (f' := fun head => cell nm (true, [head, str "harden", m.account]) >>= fun t =>
      lift { r with envelope := head ++ t.take num(digestBytes) }.bytes) fun head => (PTri.cell_tag ..).zb (by
      rintro t _ rfl; exact (PTri.same (.lift _)).mono fun _ _ e => e.1)
  simpa only [bind_assoc] using this

theorem verify_tri (w a pw pw' r) : PTri hard S X ver π F C 0 0 (verify shape w a pw r) (verify shape w a pw' r) fun o o' =>
    o.1 = o'.1 ∧ WR o.2.1 o'.2.1 ∧ o.2.2 = o'.2.2 ∧ (pw = pw' → o.2.1.x = o'.2.1.x) := by
  refine (PTri.same (.hash ..)).zb ?_
  rintro _ _ ⟨rfl, -⟩
  refine (PTri.same (SpP.elim (P := fun _ => True) _ (.pure' trivial) fun _ _ => (SpP.lift _).mono fun _ _ => trivial)).zb ?_
  rintro _ _ ⟨rfl, -⟩
  refine PTri.zb (Φ := fun x x' => (x.length = num(digestBytes) ∧ x'.length = num(digestBytes)) ∧ (pw = pw' → x = x')) ?_ fun _ _ hx =>
    (start_tri _ _ _ _ hx.1).zb fun _ _ e => .pure' ⟨e.1, e.2.1, rfl, fun c => by rw [e.2.2.1, e.2.2.2, hx.2 c]⟩
  by_cases c : pw = pw'
  · subst c
    refine (PTri.same (P := (·.length = num(digestBytes))) ((SpP.call (.block _)).map (fun _ _ => first_length (by decide) _) le_rfl)).mono ?_
    rintro _ _ ⟨rfl, e⟩; exact ⟨⟨e, e⟩, fun _ => rfl⟩
  · exact (PTri.input ..).mono fun _ _ e => ⟨e, fun e => absurd e c⟩

theorem pw_tri (h : SR d d' s s') : PTri hard S X ver π F C 0 0 (need .malformed s.pw) (need .malformed s'.pw) fun _ _ => d.isSome := by
  have := h.law
  rw [h.eq, h.pw]
  rcases d with _ | _ <;> rcases d' with _ | _ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at this
  exacts [.throw' _, .pure' rfl]

/-- After a second step: in step, or a guess at the web server was right on the left only. -/
def Post (F : Fr) (d d' : PW) (s s' : Site ℕ St' ℕ) (x x' : Bytes) {α} (o o' : α × Site ℕ St' ℕ) : Prop :=
  o'.2.tried = o.2.tried ∧ o.2.pw = d ∧ o'.2.pw = d' ∧ (s.tried < o.2.tried → x = x') ∧
    ((o.1 = o'.1 ∧ SR d d' o.2 o'.2 ∧ ksOf s s' <+: ksOf o.2 o'.2) ∨ (s.tried < o.2.tried ∧ x.length = num(digestBytes) ∧ x = F.x ∧ F.x ≠ F.x'))

theorem finishS_tri (he : ¬ F.exact) (hF : F.x = F.x' ∨ F.x'.length ≠ num(digestBytes)) (h : SR d d' s s') {j j'} (hj : JR s.made.length j j')
    (hd : d.isSome) (r g) : Tri hard S X ver π F C 0 1 (finishS s j r g) (finishS s' j' r g) (Post F d d' s s' j.p.x j'.p.x) := by
  obtain ⟨t, m, p, kd⟩ := j
  obtain ⟨_, _, p', kd'⟩ := j'
  obtain ⟨⟨⟩, ⟨⟩, hp, hk⟩ := hj
  dsimp only at hp hk
  have ht : s'.tried = s.tried := by rw [h.eq]
  have hw : s'.pw = d' := by rw [h.eq]
  cases hk with
  | set a b =>
    refine Tri.weak ((enrolledS_tri he hp r).run.map ?_)
    rintro (_ | y) (_ | _) e <;> cases e
    · exact ⟨ht, h.pw, hw, fun c => absurd c (lt_irrefl _), .inl ⟨rfl,
        ⟨by rw [h.eq], h.pw, h.law, h.opened, by simpa [Except.toOption] using h.made, by simpa [Except.toOption] using h.jobs⟩, by simp [ksOf, Except.toOption]⟩⟩
    · refine ⟨ht, h.pw, hw, fun c => absurd c (lt_irrefl _), .inl ⟨rfl,
        ⟨by rw [h.eq], h.pw, h.law, h.opened, List.rel_append h.made (.cons ⟨⟨?_, a, b⟩, hd⟩ .nil),
          h.jobs.imp fun _ _ e => rel_imp e fun _ _ e => ⟨e.1.mono (by simp), e.2⟩⟩, ?_⟩⟩
      · rw [hp.eq]
      · simp only [ksOf]; rw [List.zipWith_append h.made.length_eq]; exact List.prefix_append ..
  | named =>
    refine (namedS_tri _ hp _ r).run.map fun a b e => ?_
    obtain ⟨e1, e2, e3⟩ := e.list
    refine ⟨ht, h.pw, hw, fun c => absurd c (lt_irrefl _), .inl ⟨e2, ⟨?_, h.pw, h.law,
      List.rel_append h.opened (e1.imp fun _ _ e => ⟨e, hd⟩), h.made, h.jobs⟩, List.prefix_rfl⟩⟩
    dsimp only; rw [e3, hp.eq, h.eq]
  | @own i hid st hx hi =>
    have fin : ∀ a b : Except Err Opened, ER OR' a b → Post F d d' s s' p.x p'.x
        (a.map fun _ => (), { s with opened := s.opened ++ a.toOption.toList, tried := s.tried + Site.tries hid a })
        (b.map fun _ => (), { s' with opened := s'.opened ++ b.toOption.toList, tried := s'.tried + Site.tries hid b }) :=
      fun a b e =>
        have t : Site.tries hid b = Site.tries hid a := by
          rcases a with _ | _ <;> rcases b with _ | _ <;> first | rfl | (cases e; rfl) | cases e
        ⟨by simp [ht, t], h.pw, hw, fun c => hx (by
          cases hid; · rfl
          rcases a with (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [Site.tries] at c), .inl ⟨e.list.2.1,
        ⟨by dsimp only; rw [ht, t, h.eq], h.pw, h.law,
          List.rel_append h.opened (e.list.1.imp fun _ _ e => ⟨e, hd⟩), h.made, h.jobs⟩, List.prefix_rfl⟩⟩
    by_cases c : hid = false ∧ p.x = F.x ∧ F.x ≠ F.x'
    · obtain ⟨rfl, c⟩ := c
      refine Tri.weak ((ownS_any _ _ _ _ hp _ r).map ?_)
      rintro a b (⟨e, rfl, rfl⟩ | ⟨ta, tb⟩)
      · exact fin _ _ rfl
      · exact ⟨by simp [ht, ta, tb], h.pw, hw, fun _ => hx rfl, .inr ⟨by simp [ta], hp.len.1, c⟩⟩
    have hm := forall₂_get h.made i
    have hx' : hid = false → (p.x = F.x ↔ p'.x = F.x') := fun e => by
      rw [← hx e]
      rcases hF with hF | hF
      · rw [hF]
      · exact ⟨fun a => by by_contra b; exact c ⟨e, a, fun z => b (a.trans z)⟩, fun a => absurd (a ▸ hp.len.1) hF⟩
    rw [List.getElem?_eq_getElem hi] at hm
    obtain ⟨m', e', hm⟩ : ∃ m', s'.made[i]? = some m' ∧ MR s.made[i] m' := by
      generalize s'.made[i]? = o at hm; cases hm; exact ⟨_, rfl, ‹_ ∧ _›.1⟩
    simp only [finishS, List.getElem?_eq_getElem hi, e', Option.map_some, Option.getD_some]
    exact Tri.weak ((ownS_tri i hid hm.2.1 hm.2.2 hp st r hx').run.map fin)

def Op.second : Op → Bool
  | .deliver .. | .reply .. => true
  | _ => false
/-- The call whose second step this is. -/
def Op.job (q : Op) (s : Site ℕ St' ℕ) : Option (Job St') :=
  match q with
  | .deliver j _ | .reply j _ => s.jobs[j]?.join
  | _ => none
def xOf (o : Option (Job St')) : Bytes := (o.map (·.p.x)).getD []

theorem Plain.post {α} {o o' : α × Site ℕ St' ℕ} (h : Plain d d' s s' o o') (x x') : Post F d d' s s' x x' o o' :=
  ⟨by rw [h.2.1.eq], h.2.1.pw, by rw [h.2.1.eq], fun c => absurd (h.2.2.2.2 ▸ c) (lt_irrefl _),
    .inl ⟨h.1, h.2.1, by simp only [ksOf, h.2.2.1, h.2.2.2.1]; exact List.prefix_rfl⟩⟩

theorem SR.close (h : SR d d' s s') (j) : SR d d' (s.close j) (s'.close j) :=
  ⟨by simp only [Site.close]; rw [h.eq], h.pw, h.law, h.opened, h.made, forall₂_set h.jobs .none j⟩

theorem stepS_tri (h : SR d d' s s') (b b') (q : Op) (hq : ∀ D, q ≠ .draw D) (hs : F.sec = q.second)
    (he : F.exact ↔ F.sec = false) (hF : F.x = F.x' ∨ F.x'.length ≠ num(digestBytes)) (hk : F.ks = ksOf s s') :
    Tri hard S X ver π F C (C.Q / 2 ^ 256) 1 (stepS shape rates b q s) (stepS shape rates b' q s')
      (Post F d d' s s' (xOf (q.job s)) (xOf (q.job s'))) := by
  have ask : ∀ q : Pw.Call ℕ St' ℕ, (∀ j r, q ≠ .oprf (.finalize j r)) → (∀ n, q ≠ .rand n) →
      Tri hard S X ver π F C 0 0 (Comp.ask q) (Comp.ask q) Eq :=
    fun q hq hr => .of_bis fun _ _ e => (call_bis q hq (fun _ => hr) e).mono fun _ _ e => ⟨e.1.1, e.2⟩
  have same : ∀ {α} (a : α), Plain d d' s s' (a, s) (a, s') := fun _ => ⟨rfl, h, rfl, rfl, rfl⟩
  have up : ∀ {α} {c c' : Hon ℕ St' ℕ (α × Site ℕ St' ℕ)} {x x'}, Tri hard S X ver π F C 0 0 c c' (Plain d d' s s') →
      Tri hard S X ver π F C (C.Q / 2 ^ 256) 1 c c' (Post F d d' s s' x x') := fun t => Tri.weak (t.mono fun _ _ e => e.post _ _)
  have fin : ∀ {u u' : Site ℕ St' ℕ} (j : ℕ) {job job'} (r g), F.sec = true → SR d d' u u' → Keeps s u → Keeps s' u' →
      JR s.made.length job job' ∧ d.isSome → Tri hard S X ver π F C (C.Q / 2 ^ 256) 1 (finishS (u.close j) job r g) (finishS (u'.close j) job' r g)
        (Post F d d' s s' job.p.x job'.p.x) := fun {u u'} j job job' r g e hu k k' hj => by
    have := (finishS_tri (hard := hard) (S := S) (X := X) (ver := ver) (π := π) (C := C) (by simp [he, e]) hF (hu.close j)
      (j := job) (j' := job') (k.1 ▸ hj.1) hj.2 r g).bind (ε' := C.Q / 2 ^ 256) (n' := 0) (f := pure) (f' := pure)
      (Ψ := Post F d d' s s' job.p.x job'.p.x) fun _ _ e => .pure' (by
        simpa only [Post, ksOf, Site.close, k.1, k.2.1, k'.1] using e)
    simpa using this
  cases q with
  | key =>
    refine up ((ask _ (by simp) (by simp)).zb ?_)
    rintro (_ | ⟨sk, pk, kref⟩) _ rfl
    · exact .pure' (same _)
    refine (ask _ (by simp) (by simp)).zb ?_
    rintro k _ rfl
    exact .pure' ⟨rfl, ⟨by rw [h.eq], h.pw, h.law, h.opened, h.made, h.jobs⟩, rfl, rfl, rfl⟩
  | load =>
    refine up ((ask _ (by simp) (by simp)).map ?_)
    rintro k _ rfl
    exact ⟨rfl, ⟨by rw [h.eq], h.pw, h.law, h.opened, h.made, h.jobs⟩, rfl, rfl, rfl⟩
  | corrupt i =>
    simp only [stepS, Site.step]
    rw [show s'.secrets = s.secrets by rw [h.eq]]
    cases s.secrets[i]? with
    | none => exact up (.pure' (same _))
    | some k => exact up ((ask _ (by simp) (by simp)).map fun _ _ e =>
        ⟨by rw [e], ⟨by rw [h.eq], h.pw, h.law, h.opened, h.made, h.jobs⟩, rfl, rfl, rfl⟩)
  | draw D => exact absurd rfl (hq D)
  | send => exact up ((send_tri h _ _ _).mono fun _ _ e => ⟨e.1, e.2.1, e.2.2.1.1, e.2.2.2.1, e.2.2.1.2.1⟩)
  | enrol c a s₀ s₁ =>
    refine up (begin_tri h c fun w => (PTri.same (.check ..)).zb ?_)
    rintro _ _ ⟨-, e⟩
    simp only [decide_eq_true_eq] at e
    refine (pw_tri h).zb fun _ _ hd => PTri.map (Φ := fun r r' => r.1 = r'.1 ∧ WR r.2.1 r'.2.1 ∧
      r.2.2.length = 32 ∧ r'.2.2.length = 32) ?_ fun _ _ e => ⟨e.1, e.2.1, .set e.2.2.1 e.2.2.2, hd⟩
    refine PTri.zb (Φ := fun k k' => k.length = 32 ∧ k'.length = 32)
      (.pure' ⟨by split; exacts [e.2, e.1], by split; exacts [e.2, e.1]⟩) fun _ _ hk => (PTri.rand hs _).zb ?_
    rintro _ _ ⟨rfl, -⟩
    refine (PTri.same (.enrolment ..)).zb ?_
    rintro _ _ ⟨rfl, -⟩
    exact (PTri.input ..).zb fun _ _ hx => (start_tri _ _ _ _ hx).zb fun _ _ e => .pure' ⟨e.1, e.2.1, hk.1, hk.2⟩
  | verify c a r =>
    exact up (begin_tri h c fun w => (pw_tri h).zb fun _ _ hd => (verify_tri ..).map fun _ _ e =>
      ⟨e.1, e.2.1, by simp only [Prod.map, id, e.2.2.1]; exact .named, hd⟩)
  | rekey c i =>
    refine up (begin_tri h c fun w => (PTri.need _ (forall₂_get h.opened i)).zb ?_)
    rintro o o' ⟨⟨e1, e2, k1, k2, hx⟩, hd⟩
    refine PTri.map (Φ := fun r r' => r.1 = r'.1 ∧ WR r.2.1 r'.2.1 ∧
      r.2.2.length = 32 ∧ r'.2.2.length = 32) ?_ fun _ _ e => ⟨e.1, e.2.1, .set e.2.2.1 e.2.2.2, hd⟩
    unfold rekey
    rw [← e1, ← e2]
    refine (PTri.same (.enrolment ..)).zb ?_
    rintro _ _ ⟨rfl, -⟩
    exact (PTri.need _ hx).zb fun _ _ hx => (start_tri _ _ _ _ hx).zb fun _ _ e => .pure' ⟨e.1, e.2.1, k1, k2⟩
  | again c i g =>
    simp only [stepS, Site.step]
    have := forall₂_get h.made i
    rcases e : s.made[i]? with _ | m <;> rw [e] at this <;> generalize s'.made[i]? = o' at this <;> cases this
    · exact up (.pure' (same _))
    rename_i m' e'
    simp only [Option.elim]
    rw [e'.1.1]
    refine up (begin_tri h _ fun w => (pw_tri h).zb fun _ _ hd => (verify_tri ..).map fun _ _ e' =>
      ⟨e'.1, e'.2.1, ?_, hd⟩)
    simp only [Prod.map, id, e'.2.2.1]
    exact .own (fun c => e'.2.2.2 (by cases g; exacts [by simp at c, rfl])) (List.getElem?_eq_some_iff.1 e).1
  | deliver j n =>
    simp only [stepS, Op.job]
    have := rel_join (forall₂_get h.jobs j)
    generalize s.jobs[j]?.join = o at this
    generalize s'.jobs[j]?.join = o' at this
    cases this with
    | none => exact up (.pure' (same _))
    | some e =>
      simp only [Option.elim]
      rw [e.1.tenant, e.1.msg]
      refine (send_tri h _ _ _).zb ?_
      rintro ⟨_ | r, u⟩ ⟨_, u'⟩ ⟨⟨⟩, hu, k, k'⟩
      · exact up (.pure' ⟨rfl, hu, k.1, k'.1, k.2.1⟩)
      · exact (fin j r false hs hu k k' e).map fun _ _ e => ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1,
          e.2.2.2.2.imp_left fun e => ⟨by simp only [Prod.map, e.1], e.2⟩⟩
  | reply j r =>
    simp only [stepS, Op.job]
    have := rel_join (forall₂_get h.jobs j)
    generalize s.jobs[j]?.join = o at this
    generalize s'.jobs[j]?.join = o' at this
    cases this with
    | none => exact up (.pure' (same _))
    | @some job job' e =>
      simp only [Option.elim]
      rw [show s'.holds job'.p.record.kref = s.holds job.p.record.kref by rw [e.1.p.eq, h.eq]; rfl,
        show s'.bends shape job'.p.record.kref = s.bends shape job.p.record.kref by rw [e.1.p.eq, h.eq]; rfl,
        show job'.p.record.kref = job.p.record.kref by rw [e.1.p.eq]]
      split
      · exact fin j r _ hs h ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ e
      · exact up (.pure' (same _))
  | steal i =>
    simp only [stepS]
    have := forall₂_get h.made i
    rcases e : s.made[i]? with _ | m <;> rcases e' : s'.made[i]? with _ | m' <;> rw [e, e'] at this <;> cases this
    · exact up (.pure' (same _))
    rename_i hm
    refine (stolenS_tri (he.2 hs) i hm.1 (by simp [hk, ksOf, List.getElem?_zipWith, e, e'])).run.map fun a b c =>
      Plain.post ?_ _ _
    obtain rfl : a = b := by rcases a with _ | _ <;> rcases b with _ | _ <;> cases c <;> rfl
    exact ⟨rfl, ⟨by dsimp only; rw [hm.1.1, h.eq], h.pw, h.law, h.opened, h.made, h.jobs⟩, rfl, rfl, rfl⟩

end Sylvanite.Pw.Raid
