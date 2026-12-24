import Sylvanite.Proof.Math.Uc.QAuth
/-! Behind a channel that authenticates responses, a deviation needs a failure of key binding. -/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model Scheme Cl
open Sylvanite.Comp hiding pure
variable {Q O Leak α : Type} {R : Q → Type} {S : Scheme Q R Leak} {C : S.ClientSim} {M : Model Q R}
  {free : Q → Prop} {lim : ℕ∞} {L : S.Last} {K : Kit S O} {reply : C.St → Comp Q R Bytes}
  {setLens : List ℕ → C.St → C.St} {H : ∀ q, R q}

variable (C) in
abbrev Net := Channel × S.Servers × S.MarkedClients C

variable (C lim) in
noncomputable def net : ∀ q : Call free, Net C → Comp Q R (q.Ans R Leak × Net C) :=
  behind S true (mixed S (b := (S.simulated C.marked false).blind)
    (f := (S.simulated C.marked false).finalize) lim)

/-- The keys that a call shows. -/
def echo : ∀ q : Call free, q.Ans R Leak → Option Load
  | .key _, r => r.2.map fun k => .full k.1 (some k.2)
  | .cli (.load l), _ => some l
  | _, _ => none

variable (C lim) in
/-- Runs all parties and loads every key that it sees. -/
noncomputable def echoing (q : Call free) (s : Net C) : Scheme.Env M Leak (q.Ans R Leak × Net C) := do
  let o ← alone (hon (net C lim q s))
  match echo q o.1 with
  | some l => (fun _ => o) <$> call (RG := Cli.Ans Leak) (Cli.load (I := List Bytes) l)
  | none => pure o

def reload (g : S.Clients) : Option Load → Comp Q R S.Clients
  | some l => Prod.snd <$> S.clients ⊤ (.load l) g
  | none => pure g

variable (C lim) in
noncomputable def echoed (q : Call free) (s : Net C × S.Clients) :
    Comp Q R (q.Ans R Leak × Net C × S.Clients) :=
  net C lim q s.1 >>= fun o => (fun g => (o.1, o.2, g)) <$> reload s.2 (echo q o.1)

/-- The key is on record. -/
def Known (H : ∀ q, R q) (g : S.Clients) (ck : S.CK) : Prop :=
  (∃ pk r l, Gives H (S.validate pk r) (l, some ck) ∧ (S.cref ck, pk) ∈ g.valid) ∨
    ∃ sh l, Gives H (S.stored sh (S.cref ck)) (l, some ck) ∧ (S.cref ck, sh) ∈ g.short

def Listed (H : ∀ q, R q) (g : S.Clients) (sk : S.SK) (pk : Bytes) : Prop :=
  Made S H sk pk ∧ (S.ref sk, pk) ∈ g.valid

def Live (C : S.ClientSim) (H : ∀ q, R q) (g : S.Clients) (c : Option (Bytes × Bytes × Bytes))
    (e : Option ((Bytes × Bytes × List Bytes) × (S.CK × Bytes × List Bytes) × C.St × Bool)) : Prop :=
  ∀ a ck t xs st fl, e = some (a, (ck, t, xs), st, fl) → (fl = true → S.Unbound H g) ∧
    ((∃ st₀ r o, May H (C.finish st₀ r) (o, st)) ∨ Known H g ck ∧ ∃ l req,
      May H (C.start ck t (xs.map List.length)) (l, some (req, st)) ∧ c = some (S.cref ck, t, S.reqId req))

structure Sound (H : ∀ q, R q) (s : Net C) (g : S.Clients) : Prop where
  masters : ∀ e ∈ s.2.1.masters, e.2 ∈ S.master.support
  keys : ∀ k, some k ∈ s.2.1.keys → Listed H g k.1 k.2
  refs : s.1.refs = s.2.1.keys.map (·.map fun k => S.ref k.1)
  held : s.1.held = s.2.2.keys.map (·.map S.cref)
  known : ∀ ck, some ck ∈ s.2.2.keys → Known H g ck
  valid : ∀ r ∈ s.2.2.valid.map Prod.fst, r ∈ g.valid.map Prod.fst
  live : List.Forall₂ (Live C H g) s.1.sessions s.2.2.sessions
  sent : ∀ e ∈ s.1.sent, ∃ sk pk req l, Listed H g sk pk ∧ e.1.1 = S.ref sk ∧ e.1.2.2 = S.reqId req ∧
    May H (S.blindEval sk e.1.2.1 req) (l, some e.2)

structure Grows (H : ∀ q, R q) (g g' : S.Clients) : Prop where
  valid : ∀ v ∈ g.valid, v ∈ g'.valid
  short : ∀ v ∈ g.short, v ∈ g'.short
  bad : S.Unbound H g → S.Unbound H g'

theorem may_reload {g g' : S.Clients} {l} (h : May H (reload g l) g') : Grows H g g' := by
  cases l with
  | none => cases may_pure.1 h; exact ⟨fun _ => id, fun _ => id, id⟩
  | some l =>
    obtain ⟨o, m, rfl⟩ := may_map.1 h
    obtain ⟨-, a, b, -⟩ := clients_grow _ _ _ m
    exact ⟨fun _ x => a.subset x, fun _ x => b.subset x, fun u => u.stays _ _ _ m⟩

theorem Known.mono {g g' : S.Clients} {ck} (w : Grows H g g') (h : Known H g ck) : Known H g' ck :=
  h.imp (fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, w.valid _ e⟩) fun ⟨a, b, c, d⟩ => ⟨a, b, c, w.short _ d⟩

theorem Sound.mono {s : Net C} {g g'} (w : Grows H g g') (h : Sound H s g) : Sound H s g' :=
  { h with
    keys := fun k m => ⟨(h.keys k m).1, w.valid _ (h.keys k m).2⟩
    known := fun k m => (h.known k m).mono w
    valid := fun r m => let ⟨v, a, b⟩ := List.mem_map.1 (h.valid r m); List.mem_map.2 ⟨v, w.valid _ a, b⟩
    live := h.live.imp fun _ _ x a ck t xs st fl e => ⟨fun y => w.bad ((x a ck t xs st fl e).1 y),
      (x a ck t xs st fl e).2.imp_right fun y => ⟨y.1.mono w, y.2⟩⟩
    sent := fun e m => let ⟨sk, pk, req, l, a, b⟩ := h.sent e m; ⟨sk, pk, req, l, ⟨a.1, w.valid _ a.2⟩, b⟩ }

theorem leaves_map {β γ : Type} {p : γ → Prop} {f : β → γ} {c : Comp Q R β}
    (h : Cl.Leaves (fun a => p (f a)) c) : Cl.Leaves p (f <$> c) := by
  induction c with
  | pure a => exact h
  | query q k ih => exact fun r => ih r (h r)
  | sample μ k ih => exact fun r => ih r (h r)

theorem forall₂_set {β γ : Type} {r : β → γ → Prop} {l l'} (h : List.Forall₂ r l l') (j : ℕ) {a b}
    (x : r a b) : List.Forall₂ r (l.set j a) (l'.set j b) := by
  induction h generalizing j with
  | nil => exact .nil
  | cons y z ih => cases j; exacts [.cons x z, .cons y (ih _)]

variable (hl : Laws C L K reply setLens H)
include hl

theorem canonical {g : S.Clients} (u : ¬ S.Unbound H g) {ck sk pk} (hk : Known H g ck)
    (hs : Listed H g sk pk) (e : S.cref ck = S.ref sk) :
    ∃ l, Gives H (S.validate pk (some (S.ref sk))) (l, some ck) := by
  obtain ⟨⟨s, m, l, g₀⟩, v⟩ := hs
  obtain ⟨l', ck₀, g₁, e₁⟩ := hl.honest.loads s m l sk pk g₀
  simp only [Unbound, not_or, not_exists, not_and, not_not, ne_eq] at u
  have a := u.2.1 _ v
  rcases hk with ⟨pk', r, l₂, g₂, v₂⟩ | ⟨sh, l₂, g₂, v₂⟩
  · have b := u.2.1 _ v₂
    rw [e] at b
    obtain rfl : pk = pk' := Option.some.inj (a.symm.trans b)
    exact ⟨l', hl.key.same _ _ _ _ _ _ _ g₁ g₂ (e₁.trans e.symm) ▸ g₁⟩
  · have b := u.2.2 _ v₂ pk (by rw [e]; exact a)
    exact ⟨l', hl.key.short _ _ _ _ _ _ _ g₁ b (by rw [e₁, ← e]; exact g₂) ▸ g₁⟩

theorem may_key {src} {s : S.Servers} {o} (h : May H (S.servers (.key src) s) o)
    (hm : ∀ e ∈ s.masters, e.2 ∈ S.master.support) : (∀ e ∈ o.2.masters, e.2 ∈ S.master.support) ∧
    ∃ k, o.2.keys = s.keys ++ [k] ∧ o.1.2 = k.map (fun k => (k.2, S.ref k.1)) ∧
      ∀ a, k = some a → Made S H a.1 a.2 := by
  obtain ⟨⟨seed, s'⟩, h, e⟩ := may_bind.1 h
  have : s'.keys = s.keys ∧ (∀ e ∈ s'.masters, e.2 ∈ S.master.support) ∧
      ∀ a, seed = some a → a ∈ S.seed.support := by
    rcases src with _ | ⟨j, l⟩
    · obtain ⟨a, h', e⟩ := may_map.1 h
      cases e; exact ⟨rfl, hm, by simpa [May] using h'⟩
    · simp only [Scheme.newSeed] at h
      split at h
      · cases may_pure.1 h; exact ⟨rfl, hm, by simp⟩
      obtain ⟨⟨m, ms⟩, h', e⟩ := may_bind.1 h
      obtain ⟨a, ha, e⟩ := may_bind.1 e
      cases may_pure.1 e
      have : m ∈ S.master.support ∧ ∀ e ∈ ms, e.2 ∈ S.master.support := by
        rcases mem_support_ro (fun _ => S.master) (q := j) (L := s.masters) (o := (m, ms))
          (by simpa [May] using h') with ⟨a, b⟩ | ⟨-, a, b⟩
        · obtain rfl : ms = _ := b; exact ⟨hm _ (Log.mem_of_get a), hm⟩
        · obtain rfl : ms = ⟨j, m⟩ :: s.masters := b; exact ⟨a, by simpa using ⟨a, hm⟩⟩
      obtain ⟨a', b, g⟩ := hl.derive m this.1 l
      cases gives_eq g ha
      exact ⟨rfl, this.2, by simpa using b⟩
  rcases seed with _ | seed
  · cases may_pure.1 e; exact ⟨this.2.1, none, by simp [this.1], rfl, by simp⟩
  obtain ⟨⟨l, k⟩, g, e⟩ := may_bind.1 e
  cases may_pure.1 e
  exact ⟨this.2.1, k, by simp [this.1], rfl, by rintro a rfl; exact ⟨seed, this.2.2 _ rfl, l, g⟩⟩

omit hl in
theorem may_onKey {β} {s : S.Servers} {i} {d : β} {c o} (h : May H (S.onKey s i d c) o) :
    o.2 = s ∧ (o.1 = d ∨ ∃ k, s.keys[i]? = some (some k) ∧ May H (c k.1 k.2) o.1) := by
  unfold onKey at h
  split at h
  · obtain ⟨a, m, rfl⟩ := may_map.1 h; exact ⟨rfl, .inr ⟨_, ‹_›, m⟩⟩
  · cases may_pure.1 h; exact ⟨rfl, .inl rfl⟩

open Classical in
theorem sound_step {q : Call free} {s : Net C} {g g' o} (h : Sound H s g) (m : May H (net C lim q s) o)
    (m' : May H (reload g (echo q o.1)) g') : Sound H o.2 g' := by
  have w := may_reload m'
  replace h := (⟨h, h.mono w⟩ : _ ∧ _)
  obtain ⟨h₀, h⟩ := h
  obtain ⟨c, sv, cl⟩ := s
  obtain ⟨r, c', sv', cl'⟩ := o
  replace m := may_behind m
  rcases m with e | ⟨d, m, e⟩
  · exact (show (c', sv', cl') = _ from e) ▸ h
  dsimp only at d m e m' ⊢
  subst e
  rcases q with _ | src | i | i | ⟨i, t, req⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | (ld | ⟨k, t, xs⟩ | ⟨j, resp⟩) <;>
    replace m := may_map.1 m <;> obtain ⟨a, m, e⟩ := m <;> cases e
  · exact h
  · obtain ⟨hm, k, e₁, e₂, mk⟩ := may_key hl m h.masters
    refine { h with masters := hm, keys := fun b mb => ?_, refs := ?_ }
    · rcases List.mem_append.1 (e₁ ▸ mb) with x | x
      · exact h.keys b x
      obtain rfl : some b = k := by simpa using x
      refine ⟨mk b rfl, ?_⟩
      obtain ⟨s, ms, l, g₀⟩ := mk b rfl
      obtain ⟨l', ck, g₁, e₃⟩ := hl.honest.loads s ms l _ _ g₀
      simp only [echo, e₂, Option.map_some, reload, clients] at m'
      replace m' := may_map.1 m'; obtain ⟨_, m', rfl⟩ := m'
      replace m' := may_bind.1 m'; obtain ⟨_, m', x⟩ := m'
      cases gives_eq g₁ m'
      cases may_pure.1 x
      simp [e₃]
    · have := h.refs
      simp only [Channel.note] at this ⊢
      rw [this, e₁, e₂]; cases k <;> simp
  · simp only [servers] at m; exact (may_onKey m).1 ▸ h
  · simp only [servers] at m; exact (may_onKey m).1 ▸ h
  · simp only [servers] at m
    obtain ⟨e, x⟩ := may_onKey m
    obtain ⟨r, sv'⟩ := a
    obtain rfl : sv' = sv := e
    refine { h with sent := fun e me => ?_ }
    rcases List.mem_append.1 me with y | y
    swap
    · exact h.sent e y
    rcases x with x | ⟨k, hk, x⟩
    · obtain rfl : r = _ := x
      simp at y
    replace x := may_map.1 x; obtain ⟨⟨l, a⟩, x, rfl⟩ := x
    have : c.refs[i]? = some (some (S.ref k.1)) := by
      rw [show c.refs = _ from h.refs, List.getElem?_map, hk]; rfl
    simp only [this, Option.join_some, Option.bind_some, Option.mem_toList, Option.map_eq_some_iff] at y
    obtain ⟨a', rfl, rfl⟩ := y
    exact ⟨k.1, k.2, req, l, h.keys k (List.mem_of_getElem? hk), rfl, rfl, x⟩
  · simp only [servers] at m; exact (may_onKey m).1 ▸ h
  · simp only [servers] at m; exact (may_onKey m).1 ▸ h
  · have hh := h.held
    rcases ld with ⟨pk, ref⟩ | ⟨sh, ref⟩ <;> simp only [clients] at m <;>
      simp only [echo, reload, clients] at m' <;> replace m' := may_map.1 m' <;> obtain ⟨_, m', rfl⟩ := m'
    · replace m := may_bind.1 m; obtain ⟨⟨l, k⟩, g₁, e⟩ := m
      cases may_pure.1 e
      replace g₁ := gives_of (hl.key.validate ..) g₁
      replace m' := may_bind.1 m'; obtain ⟨_, m', x⟩ := m'
      cases gives_eq g₁ m'
      cases may_pure.1 x
      refine { h with held := by simpa [Channel.note] using hh, known := fun ck mk => ?_, valid := ?_ }
      · rcases List.mem_append.1 mk with x | x
        · exact h.known ck x
        obtain rfl : some ck = k := by simpa using x
        exact .inl ⟨pk, ref, l, g₁, by simp⟩
      · intro r mr
        rw [List.map_append, List.mem_append] at mr ⊢
        exact mr.imp_left (h₀.valid r)
    · split at m
      · cases may_pure.1 m
        exact { h with held := by simpa [Channel.note] using hh
                       known := fun ck mk => h.known ck (by simpa using mk) }
      rename_i v
      rw [if_neg (not_not.2 (h₀.valid _ (not_not.1 v)))] at m'
      replace m := may_bind.1 m; obtain ⟨⟨l, k⟩, g₁, e⟩ := m
      cases may_pure.1 e
      replace g₁ := gives_of (hl.key.stored ..) g₁
      replace m' := may_bind.1 m'; obtain ⟨_, m', x⟩ := m'
      cases gives_eq g₁ m'
      cases may_pure.1 x
      refine { h with held := by simpa [Channel.note] using hh, known := fun ck mk => ?_ }
      rcases List.mem_append.1 mk with x | x
      · exact h.known ck x
      obtain rfl : some ck = k := by simpa using x
      exact .inr ⟨sh, l, (hl.pinnedShort _ _ _ _ g₁).symm ▸ g₁, by simp⟩
  · simp only [clients] at m
    split at m
    · rename_i ck hk
      replace m := may_bind.1 m; obtain ⟨_, m, e⟩ := m
      cases may_pure.1 e
      replace m := may_map.1 m; obtain ⟨⟨l, o⟩, m, rfl⟩ := m
      replace m := may_map.1 m; obtain ⟨⟨l, o⟩, m, e⟩ := m
      cases e
      refine { h with live := List.rel_append h.live (.cons ?_ .nil) }
      have : c.held[k]? = some (some (S.cref ck)) := by
        rw [show c.held = _ from h.held, List.getElem?_map, hk]; rfl
      rcases o with _ | ⟨req, st⟩
      · rintro _ _ _ _ _ _ ⟨⟩
      rintro _ _ _ _ _ _ ⟨⟩
      exact ⟨by simp, .inr ⟨h.known ck (List.mem_of_getElem? hk), l, req, m, by rw [this]; rfl⟩⟩
    · cases may_pure.1 m
      exact { h with live := List.rel_append h.live (.cons (by rintro _ _ _ _ _ _ ⟨⟩) .nil) }
  · simp only [clients] at m
    split at m
    swap
    · cases may_pure.1 m; exact h
    split at m
    · cases may_pure.1 m; exact h
    rename_i a₀ st hj _
    obtain ⟨⟨ck, t, xs⟩, st, fl⟩ := st
    replace m := may_bind.1 m; obtain ⟨⟨o, st'⟩, m, e⟩ := m
    cases may_pure.1 e
    have : ∃ l d st₁, May H (C.finish st resp) ((l, d), st₁) ∧
        st' = ((ck, t, xs), st₁, fl || decide (∃ d', d = some d' ∧ ∃ a ∈ d', a ≠ C.one)) := by
      simp only [simulated, ClientSim.marked] at m
      replace m := may_bind.1 m; obtain ⟨_, m, e⟩ := m
      replace m := may_map.1 m; obtain ⟨⟨⟨l, d⟩, st₁⟩, m, rfl⟩ := m
      refine ⟨l, d, st₁, m, ?_⟩
      cases d with
      | none => cases may_pure.1 e; rfl
      | some d => obtain ⟨_, -, e⟩ := may_bind.1 e; cases may_pure.1 e; rfl
    clear m
    obtain ⟨l, d', st₁, m, rfl⟩ := this
    have hlen := h.live.length_eq
    have lt := (List.getElem?_eq_some_iff.1 hj).1
    have lv : Live C H g' c.sessions[j] (some (a₀, (ck, t, xs), st, fl)) := by
      have := h.live.get (i := j) (hlen ▸ lt) lt
      rwa [List.get_eq_getElem, List.get_eq_getElem, (List.getElem?_eq_some_iff.1 hj).2] at this
    refine { h with live := ?_ }
    show List.Forall₂ _ c.sessions (cl.sessions.set j _)
    rw [← List.set_getElem_self (as := c.sessions) (i := j) (hlen ▸ lt)]
    refine forall₂_set h.live j ?_
    rintro _ _ _ _ _ _ ⟨⟩
    refine ⟨fun x => ?_, .inl ⟨_, _, _, m⟩⟩
    obtain ⟨f₁, f₂⟩ := lv _ _ _ _ _ _ rfl
    rcases Bool.or_eq_true_iff.1 x with x | x
    · exact f₁ x
    obtain ⟨d', rfl, a, ha, na⟩ := of_decide_eq_true x
    rcases f₂ with ⟨_, _, _, x⟩ | ⟨kn, l₁, req, st₀, e⟩
    · cases hl.honest.once _ _ _ _ x _ _ _ m
    by_contra u
    have : ((S.cref ck, t, S.reqId req), resp) ∈ c.sent := by
      simpa [Channel.drop, List.getElem?_eq_getElem (hlen ▸ lt), e] using d
    obtain ⟨sk, pk, req', l₂, li, e₁, e₂, ev⟩ := h.sent _ this
    obtain ⟨l₃, v⟩ := canonical hl u kn li e₁
    obtain ⟨s, ms, l₄, g₀⟩ := li.1
    obtain ⟨a₁, -, ag, -, fin⟩ := hl.honest.answer s ms l₄ sk pk g₀ l₃ ck v _ _ _ _ _ st₀
    rw [May, ag req' e₂.symm] at ev
    obtain rfl : resp = a₁ := hl.again _ _ _ _ _ _ ev
    have := fin _ m
    simp only [Option.some.injEq] at this
    subst this
    simp at ha
    exact na ha.2.symm

omit hl
theorem reload_gives (hk : S.LoadLaws H) (g : S.Clients) (l) : ∃ g', Gives H (reload g l) g' := by
  rcases l with _ | ⟨pk, r⟩ | ⟨sh, r⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨v, e⟩ := hk.validate pk r
    exact ⟨_, by simp only [Gives, reload, clients, eval_map, eval_bind, show (S.validate pk r).eval H = _ from e,
      PMF.pure_bind, pure_def, eval_pure, PMF.pure_map]; rfl⟩
  · obtain ⟨v, e⟩ := hk.stored sh r
    by_cases c : r ∈ g.valid.map Prod.fst
    · exact ⟨_, by simp only [Gives, reload, clients, c, not_true, if_false, eval_map, eval_bind,
        show (S.stored sh r).eval H = _ from e, PMF.pure_bind, pure_def, eval_pure, PMF.pure_map]; rfl⟩
    · exact ⟨_, by simp only [Gives, reload, clients, c, not_false_iff, if_true, eval_map,
        pure_def, eval_pure, PMF.pure_map]; rfl⟩

variable {Z : Env M free Leak α} {cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF : ℕ}

theorem altAdv_le_keyAdv (hM : M.Pointwise (Laws C L K reply setLens)) (good) :
    altAdv S C lim (authentic S true Z) ≤ S.keyAdv good (wrap (echoing C lim) Z ({}, {}, {})) := by
  classical
  have e : ∀ p : PMF Bool, p false = Pr p (· = false) := fun p => by
    rw [Privacy.Pr_eq_tsum, tsum_eq_single false] <;> simp
  rw [keyAdv_eq, keyBad, e, serve_wrap_of _ _ (echoed C lim) ?_, bind_map_left]
  swap
  · intro q s
    simp only [echoing, echoed, serve_bind, serve_alone, bind_map_left, map_bind, hon_bind]
    congr 1; funext o
    cases echo q o.1 <;> simp [reload, Functor.map_map]
  unfold altAdv devAdv
  erw [serve_asClientEnv S (b := (S.simulated C.marked false).blind)
    (f := (S.simulated C.marked false).finalize), serve_authentic, Functor.map_map, run_map', Privacy.Pr_map]
  have := judge_le hM (h := net C lim) (h' := echoed C lim) (fun H s s' => s = s'.1 ∧ Sound H s s'.2) ?_ Z
    (s := ({}, {}, {})) (s' := (({}, {}, {}), {}))
    (fun _ _ => ⟨rfl, by constructor <;> simp⟩) (K := fun o => .pure o)
    (K' := fun o => S.keyJudge good o.2.2) (E := fun o => S.Deviated C o.2.2.2) (E' := (· = false)) ?_
  · rwa [show ∀ c : M.Prog (α × Net C), (c >>= fun o => hon (.pure o)) = c from bind_pure] at this
  · rintro H hl q s ⟨_, g⟩ ⟨rfl, hs⟩
    unfold echoed
    rw [eval_bind, ← PMF.bind_pure ((net C lim q s).eval H)]
    rw [PMF.bind_bind]
    simp only [PMF.pure_bind]
    refine Lift.bind_same _ fun o ho => ?_
    obtain ⟨g', e⟩ := reload_gives hl.key.load g (echo q o.1)
    rw [eval_map, e, PMF.pure_map]
    exact Lift.pure ⟨rfl, rfl, sound_step hl hs ho (by rw [May, e]; simp)⟩
  · rintro H hl a s ⟨_, g⟩ ⟨rfl, hs⟩
    by_cases d : S.Deviated C s.2.2
    swap
    · exact (pr_eq_zero fun x hx => by cases may_pure.1 hx; exact d).le.trans zero_le
    obtain ⟨⟨x, ⟨ck, t, xs⟩, st, fl⟩, m, f⟩ := d
    obtain ⟨j, hj, ej⟩ := List.getElem_of_mem m
    have := hs.live.get (i := j) (hs.live.length_eq ▸ hj) hj
    rw [List.get_eq_getElem, List.get_eq_getElem, ej] at this
    exact (Privacy.Pr_le_one ..).trans ((Privacy.Pr_true _).ge.trans (Privacy.Pr_mono _ fun b hb _ =>
      ((this _ _ _ _ _ _ rfl).1 f).judge hl.key.load good b hb))

/-- The hash queries of all parties. -/
def tAuth (n cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF : ℕ) : ℕ :=
  tSrv cKey cEval cVal qH u qU qE qV + (qL * cLoad + qS * cBlind + qF * (cFin + n * cVal))

theorem echoing_bound (hC : S.Costs C cKey cLoad cBlind cEval cFin cVal) (hf : C.Few)
    (hZ : Bound Z qH u qU qE qV qL qS qF) (s) : EnvBound (wrap (echoing (M := M) C lim) Z s)
      (tAuth S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) (qL + u) 0 0 := by
  have c : ∀ (w : Cli (List Bytes) → ℕ) (v : Call free → ℕ), (∀ q r l, echo q r = some l → w (.load l) ≤ v q) →
      ∀ q s, Calls (echoing (M := M) C lim q s) w (v q) := fun w v h q s => by
    refine ((Calls.alone _ _).bind fun o => ?_).mono (Nat.zero_add _).le
    split
    exacts [((Calls.call _ _).map _).mono (h _ _ _ ‹_›), .pure ..]
  refine ⟨?_, Calls.wrap (c _ _ ?_) (hZ.load.add hZ.key) s,
    Calls.wrap (c _ (fun _ => 0) fun _ _ _ _ => le_rfl) (Calls.zero Z) s,
    Calls.wrap (c _ (fun _ => 0) fun _ _ _ _ => le_rfl) (Calls.zero Z) s⟩
  · rw [wrap_eq]
    have := hZ.hash.add (((((((hZ.key.smul (cKey + 1)).add (hZ.upkeep.smul cKey)).add
      (hZ.eval.smul cEval)).add (hZ.value.smul cVal)).add (hZ.load.smul cLoad)).add
      (hZ.start.smul cBlind)).add (hZ.finish.smul (cFin + S.nOut * cVal)))
    refine (Cost.sim ?_ this _).mono (le_of_eq (by unfold tAuth tSrv; ring))
    rintro (q | q) s
    · exact Cost.map (Cost.mono (Cost.ask ..) (by simp)) _
    refine Cost.bind (m := 0) (Hashes.hon ?_) fun o => ?_
    swap
    · split
      exacts [(Hashes.call _).map _, .pure ..]
    unfold net behind
    split
    · exact .pure ..
    refine Cost.map ?_ _
    have mk : S.Costs C.marked cKey cLoad cBlind cEval cFin cVal :=
      { hC with start := fun _ _ _ => (hC.start ..).map _, finish := fun _ _ => (hC.finish ..).map _ }
    have mf : C.marked.Few := fun st r => leaves_map (hf st.1 r)
    cases q with
    | hash q _ => exact Cost.map (Cost.mono (Cost.ask ..) (by simp)) _
    | cli q => exact Cost.map (Cost.mono (qbound_clients _ (mk.simulated mf false) lim q _) (by simp)) _
    | _ => exact Cost.map (Cost.mono (cost_servers hC _ _ rfl rfl) (by
        simp [wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession, Srv.wValue, Srv.wCheck, add_comm])) _
  · rintro (_ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) r l e <;> simp [echo] at e <;> simp [Cli.wLoad]

/-- **Authenticated responses.** -/
theorem altAdv_authentic [Fintype O] [Nonempty O]
    (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal) {good ε}
    (hk : S.KeyCore M good ε) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    altAdv S C lim (authentic S true Z) ≤
      ε (tAuth S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) (qL + u) :=
  (altAdv_le_keyAdv h.avg good).trans (hk _ _ _ (echoing_bound h.costs h.few hZ _))

end Sylvanite.Final.Uc.Wrap
