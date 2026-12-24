import Sylvanite.Proof.Math.Passwords.RaidSyncSecond
import Sylvanite.Proof.Math.Passwords.RaidSyncSend
/-! The two modes of the raid under fixed functions: the game's calls. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Sync
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par OkS Nm U₂ Z ins₁ ins₂ isOwn Cfg Net Waiting Opened Web Record enrol verify rekey start readMsg enrolled verified)
open Harden.Sync (read_bytes read_ok bytes_ok)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par} {α β γ δ : Type}
  {ω : Fns O fun _ : ℕ => Block} {shape : Bytes → Option Shape} {I : Idx} {rates : Rate × Rate}

abbrev St3 := Site ℕ St' ℕ
def syncWith (s : St3) (j : List (Option (Job St'))) (m : List Made) (f : Bool) : St3 := { s with jobs := j, made := m, failed := f }

/-- A waiting call and its counterpart. -/
def JobR (shape : Bytes → Option Shape) (t : Uc.Fn × Aux) (made : List Made) : Option (Job St') → Option (Job St') → Prop
  | none, none => True
  | some j, some j' => Ready shape j.tenant j.msg t.1 j.p ∧ ∃ e : Bytes, e.length = num(64 + digestBytes) ∧ j' = { j with p := withEnv j.p e } ∧
    match j.kind with
    | .set s => s.length = 32 ∧ j.p.x = t.2.x
    | .named r _ => e = j.p.record.envelope ∧ j.p.x = t.2.x ∧ (r = none → j.p.record.envelope = List.replicate num(64 + digestBytes) 0)
    | .own i hidden _ => (hidden = true → j.p.x = t.2.x) ∧ ∃ m, made[i]? = some m ∧
      Record.read.all m.record = .ok j.p.record ∧ j.p.account = m.account ∧ j.tenant = m.tenant
  | _, _ => False
theorem JobR.ext {a b m m' j j'} (e : Ext a b) (p : m <+: m') (h : JobR shape a m j j') : JobR shape b m' j j' := by
  rcases j with _ | ⟨t, g, q, k⟩ <;> rcases j' with _ | j' <;> try exact h
  obtain ⟨r, v, l, x, h⟩ := h
  refine ⟨r.ext e, v, l, x, ?_⟩
  cases k with
  | set => exact ⟨h.1, h.2.trans e.x.symm⟩
  | named => exact ⟨h.1, h.2.1.trans e.x.symm, h.2.2⟩
  | own =>
    obtain ⟨a, z, c, d⟩ := h
    obtain ⟨_, rfl⟩ := p
    exact ⟨fun y => (a y).trans e.x.symm, z, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 c).1, c], d⟩

theorem forall₂_join {R : Option α → Option β → Prop} (hn : R none none) {l l'} (h : List.Forall₂ R l l') (i : ℕ) :
    R l[i]?.join l'[i]?.join := by
  induction h generalizing i with
  | nil => exact hn
  | cons a _ ih => cases i; exacts [a, ih _]
theorem forall₂_set {R : α → β → Prop} {a b} (hn : R a b) {l l'} (h : List.Forall₂ R l l') (i : ℕ) :
    List.Forall₂ R (l.set i a) (l'.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons x y ih => cases i; exacts [.cons hn y, .cons x (ih _)]

variable (ob hard ω shape) in
/-- The invariant. `pw` is the password at the start of the call. -/
structure Inv (pw : Option (PMF Bytes × Bytes)) (s s' : St3) (t : Uc.Fn × Aux) (I : Idx) : Prop where
  eq : s' = syncWith s s'.jobs s'.made s'.failed
  keys : ∀ k ∈ s.keys, t.1.held[k.2]? = some (some k.1)
  secrets : ∀ k ∈ s.secrets, t.1.owner k.1 = some k.2
  cache : ∀ e ∈ s.cache, Entered ω t e
  x : ∀ d ∈ pw, t.2.x = hashF (fH ω) num(digestBytes) "input" [d.2]
  stay : pw.isSome → s.pw = pw
  fresh : pw = none → s.opened = [] ∧ s.made = [] ∧ ∀ j ∈ s.jobs, j = none
  opened : ∀ o ∈ s.opened, Fit t.2.x o
  jobs : List.Forall₂ (JobR shape t s.made) s.jobs s'.jobs
  len : s.made.length = I.length
  len' : s'.made.length = I.length
  made : ∀ i m, s.made[i]? = some m → ∃ m', s'.made[i]? = some m' ∧ MadeR ob hard ω t I i m m'

omit [Fintype O] [Nonempty O] in
theorem Inv.ext {pw s s' t u} (h : Inv ob hard ω shape pw s s' t I) (e : Ext t u) : Inv ob hard ω shape pw s s' u I :=
  ⟨h.eq, fun k m => e.holds (h.keys k m), fun k m => e.owner (h.secrets k m), fun k m => (h.cache k m).ext e,
    fun d m => e.x.trans (h.x d m), h.stay, h.fresh, e.x ▸ h.opened, h.jobs.imp fun _ _ => .ext e List.prefix_rfl, h.len, h.len',
    fun i m k => (h.made i m k).imp fun _ k => ⟨k.1, k.2.ext e List.prefix_rfl⟩⟩
omit [Fintype O] [Nonempty O] in
theorem Inv.flag {pw s s' f a} (h : Inv ob hard ω shape pw s s' (f, a) I) (b) : Inv ob hard ω shape pw s s' (f, { a with second := b }) I :=
  ⟨h.eq, h.keys, h.secrets, h.cache, h.x, h.stay, h.fresh, h.opened,
    h.jobs.imp fun a b k => by cases a <;> cases b <;> exact k, h.len, h.len',
    fun i m k => (h.made i m k).imp fun _ k => ⟨k.1, k.2.1, k.2.2, k.2.3⟩⟩
omit [Fintype O] [Nonempty O] in
theorem Inv.active {pw s s' t job} {j : ℕ} (h : Inv ob hard ω shape pw s s' t I) (e : s.jobs[j]?.join = some job) : pw ≠ none := fun z =>
  nomatch (h.fresh z).2.2 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))

theorem send_with (s : St3) (j m f tenant msg n) : (syncWith s j m f).send shape rates tenant msg n =
    Prod.map id (syncWith · j m f) <$> s.send shape rates tenant msg n := by
  simp only [Site.send, map_bind]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | _, _⟩ <;> rfl

theorem send_pair {pw} {s s' : St3} (tenant msg n) (t : St2 ef ob blank X) (h : Inv ob hard ω shape pw s s' t.1.2.2 I) :
    PR ef ob blank hard S X ver π ω I (fun o o' u => o.1 = o'.1 ∧ Inv ob hard ω shape pw o.2 o'.2 u I ∧ o.2.made = s.made ∧ o'.2.made = s'.made ∧
        ∀ r, o.1 = .ok r → Honest shape u.1 tenant msg r)
      (s.send shape rates tenant msg n) (s'.send shape rates tenant msg n) t := by
  let K (z : St3) := z.keys = s.keys ∧ z.secrets = s.secrets ∧ z.pw = s.pw ∧ z.opened = s.opened ∧ z.made = s.made ∧ z.jobs = s.jobs
  have : Sp { fin := 1 } (fun o => K o.2) (s.send shape rates tenant msg n) 0 :=
    (logged_cost (Harden.serve_cost (a := { fin := 1 }) shape ..).run _).bind (fun ⟨r, _⟩ _ =>
      SP.pure' (by cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) le_rfl
  have := PX.map (Ψ := fun o o' u J => J = I ∧ o.1 = o'.1 ∧ Inv ob hard ω shape pw o.2 o'.2 u I ∧ o.2.made = s.made ∧ o'.2.made = s'.made ∧
      ∀ r, o.1 = .ok r → Honest shape u.1 tenant msg r) (k := id) (k' := Prod.map id (syncWith · s'.jobs s'.made s'.failed))
    (((same (π := π) (ver := ver) (S := S) (hard := hard) (ω := ω) I this t).fact
      (T := fun o u => (∀ e ∈ o.2.cache, Entered ω u e) ∧ ∀ r, o.1 = .ok r → Honest shape u.1 tenant msg r)
      (send_left s tenant msg n t h.secrets h.cache)).mono (by
      rintro o _ u _ e - ⟨⟨rfl, rfl, k₁, k₂, k₃, k₄, k₅, k₆⟩, c, d⟩
      have h := h.ext e
      exact ⟨rfl, rfl, ⟨rfl, k₁ ▸ h.keys, k₂ ▸ h.secrets, c, h.x, fun x => k₃.trans (h.stay x),
        fun x => by rw [id, k₄, k₅, k₆]; exact h.fresh x, k₄ ▸ h.opened, by rw [id, k₅, k₆]; exact h.jobs,
        k₅ ▸ h.len, h.len', by rw [id, k₅]; exact h.made⟩, k₅, rfl, d⟩))
  rwa [id_map, ← send_with, ← h.eq] at this

theorem begin_pair {s s' : St3} (c : Cfg) {first first'} (t : St2 ef ob blank X) (h : Inv ob hard ω shape s.pw s s' t.1.2.2 I)
    (h₁ : ∀ w : Web ℕ, Holds t.1.2.2.1 w → w.tenant = c.tenant → w.stretch.ok →
      PP ef ob blank hard S X ver π ω I (fun o o' u => o.1 = o'.1 ∧ s.pw ≠ none ∧
        JobR shape u s.made (some ⟨c.tenant, o.1, o.2.1, o.2.2⟩) (some ⟨c.tenant, o'.1, o'.2.1, o'.2.2⟩)) (first w) (first' w) t) :
    PR ef ob blank hard S X ver π ω I (fun o o' u => o.1 = o'.1 ∧ Inv ob hard ω shape s.pw o.2 o'.2 u I) (s.begin c first) (s'.begin c first') t := by
  rw [h.eq]
  refine PX.bind (Φ := fun a b u J => J = I ∧ ER (fun o o' u => o.1 = o'.1 ∧ s.pw ≠ none ∧
    JobR shape u s.made (some ⟨c.tenant, o.1, o.2.1, o.2.2⟩) (some ⟨c.tenant, o'.1, o'.2.1, o'.2.2⟩)) a b u) ?_ ?_
  · change PP ef ob blank hard S X ver π ω I _ _ _ _
    simp only [Cfg.web, bind_assoc, pure_bind]
    refine .check fun ok => .need fun k e => h₁ _ (List.forall_mem_cons.2 ⟨h.keys _ (List.mem_of_getElem? e), fun k m => ?_⟩) rfl
      (of_decide_eq_true ok).1
    obtain ⟨i, -, e⟩ := List.mem_filterMap.1 m
    exact h.keys _ (List.mem_of_getElem? e)
  rintro (_ | ⟨msg, p, k⟩) (_ | ⟨_, p', k'⟩) u _ x - ⟨rfl, z⟩
  · cases z
    have h := h.ext x
    exact .pure ⟨rfl, rfl, rfl, h.keys, h.secrets, h.cache, h.x, h.stay, fun e => ⟨(h.fresh e).1, (h.fresh e).2.1,
      List.forall_mem_append.2 ⟨(h.fresh e).2.2, by simp⟩⟩, h.opened, List.rel_append h.jobs (.cons trivial .nil),
      h.len, h.len', h.made⟩
  · exact z.elim
  · exact z.elim
  obtain ⟨rfl, a, z⟩ := z
  have h := h.ext x
  obtain ⟨-, e, -, y, -⟩ := id z
  cases y
  exact .pure ⟨rfl, rfl, rfl, h.keys, h.secrets, h.cache, h.x, h.stay, fun e => absurd e a, h.opened,
    List.rel_append h.jobs (.cons z .nil), h.len, h.len', h.made⟩

theorem finish_pair {pw} {s s' : St3} {job job' resp rogue} (t : St2 ef ob blank X) (h : Inv ob hard ω shape pw s s' t.1.2.2 I) (hp : pw ≠ none)
    (hj : JobR shape t.1.2.2 s.made (some job) (some job')) (hr : Reply shape ver t.1.2.2.1 job.p.record.kref job.tenant job.msg resp rogue)
    (h2 : t.1.2.2.2.second) (hn : ∀ r st, job.kind = .named (some r) st → rogue = false ∧
      ∃ j, t.1.2.2.1.owner job.p.record.kref = some j ∧ (j, job.p.tag) ∈ t.1.2.2.2.used) :
    PX ef ob blank hard S X ver π ω I (fun o o' u J => o.1 = o'.1 ∧ Inv ob hard ω shape pw o.2 o'.2 u J) (s.finish job resp rogue) (finishS s' job' resp rogue) t := by
  obtain ⟨tenant, msg, p, k⟩ := job
  obtain ⟨rd, e, le, rfl, hk⟩ := hj
  have opn : ∀ {c c' : Pt Opened} {g g' : Except Err Opened → St3},
      PP ef ob blank hard S X ver π ω I (fun o o' t => o = o' ∧ Fit t.2.x o) c c' t →
      (∀ r, g' r = syncWith (g r) s'.jobs s'.made s'.failed ∧ (g r).keys = s.keys ∧ (g r).secrets = s.secrets ∧
        (g r).cache = s.cache ∧ (g r).pw = s.pw ∧ (g r).opened = s.opened ++ r.toOption.toList ∧ (g r).jobs = s.jobs ∧
        (g r).made = s.made) →
      PX ef ob blank hard S X ver π ω I (fun o o' u J => o.1 = o'.1 ∧ Inv ob hard ω shape pw o.2 o'.2 u J)
        ((fun r => (r.map fun _ => (), g r)) <$> c.run) ((fun r => (r.map fun _ => (), g' r)) <$> c'.run) t := fun k hg => by
    refine .map (PX.mono k ?_)
    rintro r r' u _ x - ⟨rfl, z⟩
    obtain ⟨rfl, f⟩ : r = r' ∧ ∀ o ∈ r.toOption.toList, Fit u.2.x o := by
      rcases r with _ | _ <;> rcases r' with _ | _
      · cases z; exact ⟨rfl, nofun⟩
      · exact z.elim
      · exact z.elim
      · obtain ⟨rfl, z⟩ := z; exact ⟨rfl, by simpa [Except.toOption] using z⟩
    have h := h.ext x
    obtain ⟨a, k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := hg r
    refine ⟨rfl, ?_⟩
    dsimp only
    rw [a]
    exact ⟨rfl, k₁ ▸ h.keys, k₂ ▸ h.secrets, k₃ ▸ h.cache, h.x, fun x => k₄.trans (h.stay x), fun z => absurd z hp,
      k₅ ▸ List.forall_mem_append.2 ⟨h.opened, f⟩, by rw [k₆, k₇]; exact h.jobs, k₇ ▸ h.len, h.len', by rw [k₇]; exact h.made⟩
  cases k with
  | set secret =>
    refine .map ((enrolled_pair t rd hr le hk.2 hk.1 h2).mono ?_)
    rintro (a | a) (b | b) u J x - z
    · obtain ⟨rfl, rfl⟩ := z
      have h := h.ext x
      refine ⟨rfl, ?_⟩
      simp only [Except.toOption, Option.toList, List.map_nil, List.append_nil]
      exact ⟨h.eq, h.keys, h.secrets, h.cache, h.x, h.stay, h.fresh, h.opened, h.jobs, h.len, h.len', h.made⟩
    · exact z.elim
    · exact z.elim
    obtain ⟨⟨y, rfl⟩, z⟩ := z
    have h := h.ext x
    refine ⟨rfl, by rw [h.eq]; rfl, h.keys, h.secrets, h.cache, h.x, h.stay, fun z => absurd z hp, h.opened,
      h.jobs.imp fun _ _ => .ext (.refl _) (List.prefix_append ..), by simp [Except.toOption, h.len],
      by simp [Except.toOption, h.len'], fun i m e => ?_⟩
    dsimp only [Except.toOption, Option.toList, List.map] at e ⊢
    by_cases c : i < s.made.length
    · rw [List.getElem?_append_left c] at e
      obtain ⟨m', e', k⟩ := h.made i m e
      exact ⟨m', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e').1, e'], k.ext (.refl _) (List.prefix_append ..)⟩
    · have l := (List.getElem?_eq_some_iff.1 e).1
      obtain rfl : i = I.length := by simp [← h.len] at l ⊢; omega
      rw [← h.len, List.getElem?_concat_length] at e
      cases e
      exact ⟨_, by rw [← h.len', List.getElem?_concat_length]; rfl, z⟩
  | named r st =>
    obtain ⟨rfl, hx, hz⟩ := hk
    rw [h.eq]
    cases r with
    | none => exact opn (decoy_pair st t rd (hz rfl)) fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some r =>
      obtain ⟨rfl, j, a, b⟩ := hn r st rfl
      exact opn (named_pair st t rd hr hx (fun _ e => by cases a.symm.trans e; exact b) (by simp [a]))
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | own i hidden st =>
    obtain ⟨hx, m, a₁, a₂, a₃, a₄⟩ := hk
    obtain ⟨m', b₁, b₂⟩ := h.made i m a₁
    have : (s'.made[i]?.map (·.secret)).getD [] = m.secret := by rw [b₁, b₂.eq]; rfl
    simp only [Site.finish, finishS, this]
    rw [h.eq]
    exact opn (own_pair hidden st t rd b₂ a₂ a₃ a₄ hx) fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the record says when a call starts within the budget. -/
def Pre (shape : Bytes → Option Shape) (s : St3) (t : Uc.Fn × Aux) : Op → Prop
  | .deliver j _ => t.2.second ∧ ∀ job ∈ s.jobs[j]?.join, ∀ r st, job.kind = .named (some r) st →
      ∃ i, t.1.owner job.p.record.kref = some i ∧ (i, job.p.tag) ∈ t.2.used
  | .reply j _ => t.2.second ∧ ∀ job ∈ s.jobs[j]?.join, ∀ r st, job.kind = .named (some r) st →
      ¬ s.bends shape job.p.record.kref ∧ ∃ i, t.1.owner job.p.record.kref = some i ∧ (i, job.p.tag) ∈ t.2.used
  | .steal i => ∀ m ∈ s.made[i]?, m.rogue = false ∧ ∃ i, t.1.owner m.kref = some i ∧ (i, m.tag) ∈ t.2.used
  | _ => True

theorem step_pair [hv : Ver shape ver] (b) (q : Op) {s s' : St3} (t : St2 ef ob blank X) (h : Inv ob hard ω shape s.pw s s' t.1.2.2 I) (hq : Pre shape s t.1.2.2 q) :
    PX ef ob blank hard S X ver π ω I (fun o o' u J => o.1 = o'.1 ∧ Inv ob hard ω shape s.pw o.2 o'.2 u J) (Site.step shape rates b q s) (stepS shape rates b q s') t := by
  have drop : ∀ {c c'}, PR ef ob blank hard S X ver π ω I (fun (o o' : q.Ans × St3) u => o.1 = o'.1 ∧ Inv ob hard ω shape s.pw o.2 o'.2 u I) c c' t →
      PX ef ob blank hard S X ver π ω I (fun o o' u J => o.1 = o'.1 ∧ Inv ob hard ω shape s.pw o.2 o'.2 u J) c c' t :=
    fun k => PX.mono k fun _ _ _ _ _ _ e => e.1 ▸ e.2
  have hp : s'.pw = s.pw := by rw [h.eq]; rfl
  have ho : s'.opened = s.opened := by rw [h.eq]; rfl
  have cl : ∀ {z z' : St3} {u} j, Inv ob hard ω shape s.pw z z' u I → s.pw ≠ none → Inv ob hard ω shape s.pw (z.close j) (z'.close j) u I := fun j k n =>
    ⟨by rw [k.eq]; rfl, k.keys, k.secrets, k.cache, k.x, k.stay, fun e => absurd e n, k.opened,
      forall₂_set (R := JobR shape _ _) (a := none) (b := none) trivial k.jobs j, k.len, k.len', k.made⟩
  cases q with
  | key =>
    rw [h.eq]
    refine (gen_same I t).bind ?_
    rintro (_ | ⟨sk, pk, kref⟩) _ u _ e - ⟨rfl, rfl, g⟩
    · exact .pure ⟨rfl, h.eq ▸ h.ext e⟩
    refine (validate_same _ pk kref u).bind ?_
    rintro k _ v _ e' - ⟨rfl, rfl, hk⟩
    have h := h.ext (e.trans e')
    exact .pure ⟨rfl, rfl, List.forall_mem_append.2 ⟨h.keys, by cases k; exacts [nofun, by simpa using hk _ rfl]⟩,
      List.forall_mem_append.2 ⟨h.secrets, by simpa using e'.owner (g _ rfl)⟩, h.cache, h.x, h.stay, h.fresh, h.opened,
      h.jobs, h.len, h.len', h.made⟩
  | load pk kref =>
    rw [h.eq]
    refine .map ((validate_same _ pk kref t).mono ?_)
    rintro k _ v _ e - ⟨rfl, rfl, hk⟩
    have h := h.ext e
    exact ⟨rfl, rfl, List.forall_mem_append.2 ⟨h.keys, by cases k; exacts [nofun, by simpa using hk _ rfl]⟩,
      h.secrets, h.cache, h.x, h.stay, h.fresh, h.opened, h.jobs, h.len, h.len', h.made⟩
  | corrupt i =>
    rw [h.eq]
    change PX ef ob blank hard S X ver π ω I _ (s.secrets[i]?.elim _ _) (s.secrets[i]?.elim _ _) _
    cases s.secrets[i]? with
    | none => exact .pure ⟨rfl, h.eq ▸ h⟩
    | some k =>
      refine .map ((ask_same I (.oprf (.corrupt k.2)) (by simp) t).mono ?_)
      rintro _ _ u _ e - ⟨rfl, rfl, -⟩
      have h := h.ext e
      exact ⟨rfl, rfl, h.keys, h.secrets, h.cache, h.x, h.stay, h.fresh, h.opened, h.jobs, h.len, h.len', h.made⟩
  | draw D =>
    rw [h.eq]
    change PX ef ob blank hard S X ver π ω I _ (if s.pw.isSome then _ else _) (if s.pw.isSome then _ else _) _
    split_ifs with c
    · exact .pure ⟨rfl, h.eq ▸ h⟩
    · refine .map ((same I (P := fun _ => True) (c := Comp.coin D) (fun _ _ => trivial) t).mono ?_)
      rintro _ _ u _ e - ⟨rfl, rfl, -⟩
      have h := h.ext e
      exact ⟨rfl, rfl, h.keys, h.secrets, h.cache, h.x, fun x => absurd x c, h.fresh, h.opened, h.jobs, h.len, h.len', h.made⟩
  | send tenant msg n => exact drop (PX.mono (send_pair tenant msg n t h) fun _ _ _ _ _ _ e => ⟨e.1, e.2.1, e.2.2.1⟩)
  | enrol c a s₀ s₁ =>
    simp only [Site.step, stepS, hp]
    refine drop (begin_pair c t h fun w hw ht ok => .check fun l => .need fun d hd => .map ?_)
    have l := of_decide_eq_true l
    simp only [enrol, Option.elim, pure_bind, enrolment, bind_assoc]
    refine .rand fun hdl u e hl => .need fun sh _ => .hash fun v e' => (start_pair (by split_ifs <;> simp) _ v
      (fun k m => (e.trans e').holds (hw k m)) hl ok (by simp [Web.blank])).bind ?_
    rintro ⟨m, p⟩ _ z e'' - ⟨rfl, -, -, y, k⟩
    exact .pure ⟨rfl, by simp [hd], ht ▸ k, _, by simp, rfl, by cases b; exacts [l.1, l.2],
      y.trans ((h.ext (e.trans (e'.trans e''))).x d hd).symm⟩
  | verify c a r =>
    simp only [Site.step, stepS, hp]
    refine drop (begin_pair c t h fun w hw ht ok => .need fun d hd => .map
      ((verify_pair t hw ok none (.inl ⟨rfl, rfl⟩)).mono ?_))
    rintro ⟨m, p, st⟩ _ u e - ⟨rfl, -, -, z, y, k⟩
    exact ⟨rfl, by simp [hd], ht ▸ k, _, k.env, rfl, rfl, y.trans ((h.ext e).x d hd).symm, z⟩
  | rekey c i =>
    simp only [Site.step, stepS, ho]
    refine drop (begin_pair c t h fun w hw ht ok => .need fun o e₀ => .map ?_)
    have m := List.mem_of_getElem? e₀
    have f := h.opened o m
    simp only [rekey, pure_bind, enrolment, bind_assoc]
    refine .need fun sh _ => .need fun x e => (start_pair (by split_ifs <;> simp) _ t hw f.2.1 ok (by simp [Web.blank])).bind ?_
    rintro ⟨_, p⟩ _ u e' - ⟨rfl, -, -, y, k⟩
    exact .pure ⟨rfl, fun z => by simp [(h.fresh z).1] at m, ht ▸ k, _, by simp, rfl, f.1,
      y.trans ((f.2.2 x e).trans e'.x.symm)⟩
  | again c i guess =>
    simp only [Site.step, stepS, hp]
    cases e : s.made[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff.2 (h.len'.trans h.len.symm ▸ List.getElem?_eq_none_iff.1 e)]
      exact .pure ⟨rfl, h⟩
    | some m =>
      obtain ⟨m', e', k⟩ := h.made i m e
      obtain ⟨r, v, -, -, -, k₂, k₃, -⟩ := k.ex
      rw [e', k.eq]
      refine drop (begin_pair _ t h fun w hw ht ok => .need fun d hd => .map
        ((verify_pair t hw ok (some v) (.inr ⟨_, _, r, v, rfl, rfl, rfl, k₂, k₃⟩)).mono ?_))
      rintro ⟨g, p, st⟩ _ u x - ⟨rfl, a₁, a₂, -, y, k⟩
      refine ⟨rfl, by simp [hd], ht ▸ k, v, (read_ok k₃).2.2, rfl, fun z => ?_, m, e, a₂ _ rfl, a₁, rfl⟩
      cases guess; exacts [y.trans ((h.ext x).x d hd).symm, nomatch z]
  | deliver j n =>
    simp only [Site.step, stepS]
    have := forall₂_join (R := JobR shape _ _) trivial h.jobs j
    cases e : s.jobs[j]?.join <;> cases e' : s'.jobs[j]?.join <;> rw [e, e'] at this
    · exact .pure ⟨rfl, h⟩
    · exact this.elim
    · exact this.elim
    rename_i job job'
    obtain ⟨-, v, -, y, -⟩ := id this
    subst y
    refine (send_pair job.tenant job.msg n t h).bind ?_
    rintro ⟨_ | resp, z⟩ ⟨_, z'⟩ u _ x - ⟨rfl, rfl, k, a, -, hh⟩
    · exact .pure ⟨rfl, k⟩
    refine .map ((finish_pair u (cl j k (h.active e)) (h.active e) (this.ext x (by rw [← a]; exact List.prefix_rfl))
      (fun _ => .inl (hh _ rfl)) (x.second.trans hq.1) fun r st c => ⟨rfl, ?_⟩).mono fun _ _ _ _ _ _ c => ⟨by rw [Prod.map, Prod.map, c.1], c.2⟩)
    exact (hq.2 job e r st c).imp fun _ c => ⟨x.owner c.1, x.used c.2⟩
  | reply j resp =>
    simp only [Site.step, stepS]
    have := forall₂_join (R := JobR shape _ _) trivial h.jobs j
    cases e : s.jobs[j]?.join <;> cases e' : s'.jobs[j]?.join <;> rw [e, e'] at this
    · exact .pure ⟨rfl, h⟩
    · exact this.elim
    · exact this.elim
    rename_i job job'
    obtain ⟨-, v, -, y, -⟩ := id this
    subst y
    have hh : s'.holds job.p.record.kref = s.holds job.p.record.kref := by rw [h.eq]; rfl
    have hb : s'.bends shape job.p.record.kref = s.bends shape job.p.record.kref := by rw [h.eq]; rfl
    change PX ef ob blank hard S X ver π ω I _ (if _ then _ else _) (@ite _ (s'.holds job.p.record.kref ∨
      (shape job.p.record.kref).any Channel.lets) inferInstance (finishS _ _ _ (s'.bends shape job.p.record.kref)) _) _
    rw [hh, hb]
    split_ifs with c
    · rw [← id_map (finishS ..)]
      refine .map ((finish_pair t (cl j h (h.active e)) (h.active e) this (fun n => .inr ?_) hq.1
        fun r st k => ⟨Bool.eq_false_iff.2 (hq.2 job e r st k).1, (hq.2 job e r st k).2⟩).mono
        fun _ _ _ _ _ _ ⟨c, k⟩ => ⟨c, k.eq, k.keys, k.secrets, k.cache, k.x, k.stay, k.fresh, k.opened, k.jobs, k.len,
          k.len', k.made⟩)
      obtain ⟨⟨sh, es, ev⟩, k, m, ek⟩ := Site.of_bends c n
      exact ⟨hv.out _ _ es ev, _, ek ▸ h.secrets k m⟩
    · exact .pure ⟨rfl, h⟩
  | steal i =>
    simp only [Site.step, stepS]
    cases e : s.made[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff.2 (h.len'.trans h.len.symm ▸ List.getElem?_eq_none_iff.1 e)]
      exact .pure ⟨rfl, h⟩
    | some m =>
      obtain ⟨m', e', k⟩ := h.made i m e
      obtain ⟨a, j, c, d⟩ := hq m e
      rw [e']
      refine PX.map (k := fun r : Except Err Bytes => (r.toOption, { s with
        stolen := (m.tenant, m.account, m.record) :: s.stolen, exposed := (m.kref, m.tag) :: s.exposed, lost := s.lost || m.rogue }))
        (PX.mono ((stolen_pair t k a fun _ e => by cases c.symm.trans e; exact d).fact
          (T := fun r _ => r = .ok m.record) (by simp [ExceptT.run, Pure.pure, ExceptT.pure, ExceptT.mk])) ?_)
      rintro _ (_ | r) u _ x - ⟨⟨rfl, z⟩, rfl⟩
      · exact z.elim
      cases z
      have h := h.ext x
      exact ⟨rfl, by rw [h.eq, k.eq]; rfl, h.keys, h.secrets, h.cache, h.x, h.stay, h.fresh, h.opened, h.jobs, h.len, h.len', h.made⟩

end Sylvanite.Pw.Raid.Sync
