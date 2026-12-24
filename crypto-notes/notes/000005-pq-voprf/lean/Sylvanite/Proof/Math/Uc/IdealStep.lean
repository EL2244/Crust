import Sylvanite.Proof.Math.Uc.IdealTools
/-! Each call of the hybrid agrees with the ideal world unless it raises a flag. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open ENNReal
namespace Sylvanite.Final.Uc.Idl
open Model
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F}
  {U : Aux P} {bytes : O → Bytes} {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α : Type}
  {H : Q → A} {G : Point → O}

/-- What the simulated session may still do. -/
def Live (H : Q → A) (ck : S.CK) (st : C.St) (e : Session) : Prop :=
  if e.isOpen then ∃ l, May H (C.start ck e.tag (e.inputs.map List.length)) (l, some (e.req, st))
  else ∀ r o, May H (C.finish st r) o → o.1.2 = none

structure Rel (H : Q → A) (G : Point → O) (s : Hyb C) (k : Keys P) (st : P.State) : Prop where
  servers : k.servers = st.servers
  clients : k.clients = st.clients
  cks : s.cks = st.clients.keys
  keys : s.f.keys = st.servers.keys.map (·.map fun k => S.ref k.1)
  held : s.f.held = s.cks.map (·.map S.cref)
  sess : ∀ j, st.sessions j = (s.sessions j).map Prod.snd
  live : ∀ j e, s.f.sessions[j]?.join = some e → ∃ ck st, s.sessions j = some (ck, st) ∧ Live H ck st e
  bought : ∀ p, st.bought.lookup p = if p ∈ s.bought then some (G (.own p.1, p.2)) else none

/-- A flag is up, or answers are equal and states related. -/
def Ok (H : Q → A) (G : Point → O) (o : (α × Hyb C) × (Keys P × P.L))
    (o' : α × (P.State × P.L) × Fn) : Prop :=
  o.1.2.flags.Any ∨ (o.1.1 = o'.1 ∧ o'.2.2 = o.1.2.f ∧ o'.2.1.2 = o.2.2 ∧ Rel H G o.1.2 o.2.1 o'.2.1.1)

/-- The statement for one call. -/
abbrev Step (U : Aux P) (bytes : O → Bytes) (v : Bool) (lim : ℕ∞) (H : Q → A) (G : Point → O)
    (q : Call free) (s : Hyb C) (k : Keys P) (st : P.State) (L : P.L) : Prop :=
  Two (Ok H G) ((hden U G (hybCall U bytes v lim q s) (k, L)).eval H)
    ((fden P bytes G v lim q st L s.f).eval H)

theorem Two.of_map {β γ : Type} {Φ : α → β → Prop} (μ : PMF γ) (u : γ → α) (w : γ → β)
    (h : ∀ c ∈ μ.support, Φ (u c) (w c)) : Two Φ (μ.map u) (μ.map w) :=
  ⟨.of_map μ u w h, .of_map (Φ := fun b a => Φ a b) μ w u h⟩

theorem Two.bind_map {β γ : Type} {Φ : α → β → Prop} (μ : PMF γ) {k : γ → PMF α} {w : γ → β}
    (h : ∀ c ∈ μ.support, Two Φ (k c) (PMF.pure (w c))) : Two Φ (μ.bind k) (μ.map w) :=
  .bind_same μ h

theorem Two.flag {p : PMF ((α × Hyb C) × (Keys P × P.L))} {p'} (h : ∀ a ∈ p.support, a.1.2.flags.Any) :
    Two (Ok H G) p p' := .of_forall fun a ha _ _ => .inl (h a ha)

variable {s : Hyb C} {k : Keys P} {st : P.State} {L : P.L}

theorem Rel.absent (r : Rel H G s k st) {i : ℕ} (h : s.f.keys[i]?.join = none) {β} (d : β) (c) :
    S.onKey st.servers i d c = .pure (d, st.servers) := by
  rw [r.keys, List.getElem?_map] at h
  unfold Scheme.onKey
  split
  · simp_all
  · rfl

theorem Rel.present (r : Rel H G s k st) {i : ℕ} (h : s.f.keys[i]?.join ≠ none) :
    ∃ o, st.servers.keys[i]? = some (some o) := by
  rw [r.keys, List.getElem?_map] at h
  rcases e : st.servers.keys[i]? with _ | _ | o <;> simp_all

theorem onKey_some {β} {sv : S.Servers} {i o} (h : sv.keys[i]? = some (some o)) (d : β) (c) :
    S.onKey sv i d c = (·, sv) <$> c o.1 o.2 := by simp [Scheme.onKey, h]

theorem step_free (hs : Static U bytes free) (r : Rel H G s k st) (q hq) :
    Step U bytes v lim H G (.hash q hq : Call free) s k st L := by
  simp only [Step, hybCall, fden, sm, hden_map, hden_plain,
    logged_ask P (hs.free q hq).2, eval_map, eval_ask, PMF.pure_map]
  exact .pure (Or.inr ⟨rfl, rfl, rfl, r⟩)

theorem step_corrupt (r : Rel H G s k st) (i) :
    Step U bytes v lim H G (.corrupt i : Call free) s k st L := by
  simp only [Step, hybCall, fden, sm, hden_map, hden_kq, keyCall, r.servers, Scheme.servers]
  split_ifs with h
  · rw [r.absent h]; exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with servers := rfl }⟩)
  · obtain ⟨o, e⟩ := r.present h
    simp only [sm, Shape.answer, Shape.server, Scheme.servers, onKey_some e]
    exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with servers := rfl }⟩)

theorem step_upkeep (r : Rel H G s k st) (i) :
    Step U bytes v lim H G (.upkeep i : Call free) s k st L := by
  simp only [Step, hybCall, fden, sm, hden_map, hden_kq, keyCall, r.servers, Scheme.servers]
  split_ifs with h
  · rw [r.absent h]; exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with servers := rfl }⟩)
  · obtain ⟨o, e⟩ := r.present h
    simp only [sm, Shape.answer, Shape.server, Scheme.servers, onKey_some e, logged_map,
      eval_map, PMF.map_comp]
    exact .of_map _ _ _ fun c _ => Or.inr ⟨rfl, rfl, rfl, { r with servers := rfl }⟩

theorem step_eval (r : Rel H G s k st) (i t req) :
    Step U bytes v lim H G (.eval i t req : Call free) s k st L := by
  simp only [Step, hybCall, fden, sm, hden_map, hden_kq, keyCall, r.servers, Scheme.servers]
  split_ifs with h
  · rw [r.absent h]; exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with servers := rfl }⟩)
  · obtain ⟨o, e⟩ := r.present h
    simp only [ Shape.answer, Shape.server, Scheme.servers, onKey_some e,
      logged_map, eval_map, eval_bind, PMF.map_comp, PMF.bind_map]
    rw [← PMF.bind_pure_comp]
    refine .bind_same _ ?_
    rintro ⟨⟨l, _ | resp⟩, L'⟩ -
    · exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with servers := rfl }⟩)
    · have g : ∀ {β} (p : Fn → β), (∀ f t, p { f with tickets := t } = p f) →
          p (s.f.grant S.reqId S.nOut i t req) = p s.f := fun p hp => by
        unfold Fn.grant; split_ifs; exacts [rfl, hp _ _]
      exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with
        servers := rfl
        keys := (g Fn.keys fun _ _ => rfl).trans r.keys
        held := (g Fn.held fun _ _ => rfl).trans r.held
        live := fun j e he => r.live j e (g Fn.sessions (fun _ _ => rfl) ▸ he) }⟩)

theorem may_key {src} {sv : S.Servers} {o} (h : May H (S.servers (.key src) sv) o) :
    o.2.keys.map (·.map fun k => S.ref k.1) =
      sv.keys.map (·.map fun k => S.ref k.1) ++ [o.1.2.map Prod.snd] := by
  have ns : ∀ x, May H (S.newSeed src sv) x → x.2.keys = sv.keys := by
    rcases src with _ | ⟨j, label⟩ <;> simp only [May, Scheme.newSeed]
    · simp
    · split_ifs <;> simp
      rintro _ _ _ _ _ _ _ _ rfl; rfl
  simp only [May, Scheme.servers, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨⟨seed, sv'⟩, h1, h⟩ := h
  have := ns _ h1
  rcases seed with _ | seed
  · simp at h; subst h; simp_all
  · simp at h; obtain ⟨l, k, -, rfl⟩ := h; cases k <;> simp_all

theorem step_key (r : Rel H G s k st) (src) :
    Step U bytes v lim H G (.key src : Call free) s k st L := by
  simp only [Step, hybCall, fden, sm, hden_map, hden_kq, keyCall, r.servers, 
    Shape.answer, Shape.server, logged_map, eval_map, eval_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  refine .bind_map _ ?_
  rintro ⟨⟨⟨l, o⟩, sv⟩, L'⟩ hm
  have hk := may_key (may_of_logged P hm)
  refine .bind_left fun ck _ => ?_
  simp only [pure_def, eval_pure, PMF.pure_map, Function.comp_def]
  refine .pure ?_
  by_cases b : ∃ k ∈ o, some k.2 ∈ s.f.keys ∨ some k.2 ∈ s.f.held ∨ s.f.named.lookup k.1 ≠ none
  · exact .inl (.inl (.inr b))
  · have : o.filter (fun k => decide (some k.2 ∉ s.f.keys ∧ some k.2 ∉ s.f.held ∧
        s.f.named.lookup k.1 = none)) = o := by
      rcases o with _ | o
      · rfl
      · simp at b; simp [Option.filter, b]
    simp only [Ok, this]
    exact .inr ⟨trivial, trivial, trivial, { r with
      servers := rfl, keys := by simp only [r.keys]; exact hk.symm }⟩

theorem may_load {l} {cl : S.Clients} {o} (h : May H (S.clients ⊤ (.load l) cl) o) :
    ∃ ck, o.2.keys = cl.keys ++ [ck] ∧ o.1.2 = ck.map S.cref := by
  rcases l with ⟨pk, ref⟩ | ⟨sh, ref⟩ <;> simp only [May, Scheme.clients] at h
  · simp at h; obtain ⟨_, ck, -, rfl⟩ := h; exact ⟨ck, rfl, rfl⟩
  · split_ifs at h <;> simp at h
    · obtain ⟨_, ck, -, rfl⟩ := h; exact ⟨ck, rfl, rfl⟩
    · subst h; exact ⟨none, rfl, rfl⟩

theorem step_load (r : Rel H G s k st) (ld) :
    Step U bytes v lim H G (.cli (.load ld) : Call free) s k st L := by
  simp only [Step, hybCall, fden, sm, hden_map, hden_kq, keyCall, r.clients, 
    Shape.answer, logged_map, eval_map, eval_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  refine .bind_map _ ?_
  rintro ⟨⟨⟨l, o⟩, cl⟩, L'⟩ hm
  obtain ⟨ck, h1, h2⟩ := may_load (may_of_logged P hm)
  simp only at h1 h2
  simp only [pure_def, eval_pure, PMF.pure_map, Function.comp_def]
  refine .pure ?_
  by_cases b : ∃ k ∈ o, ∃ w ∈ s.f.wanted ld, w ≠ k
  · exact .inl (.inl (.inr b))
  · have : o.filter (fun r => (s.f.wanted ld).all (· = r)) = o := by
      rcases o with _ | o
      · rfl
      · simp at b; simpa [Option.filter] using b
    simp only [Ok, this]
    exact .inr ⟨trivial, trivial, trivial, { r with
      clients := rfl, cks := by simp [r.cks, h1], held := by simp [r.held, h1, h2] }⟩

theorem hden_output (ha : Apart U) (K ref t x δ n) :
    hden U G (output bytes K ref t x δ n) (k, L) = P.symbol K ref t x >>= fun c =>
      c.elim (.pure (none, k, L)) fun c =>
        (fun _ => (some (bytes (G (n, t, x))), k, L)) <$> ask (P.last (ref, t, x, δ * c)) := by
  simp only [output, hden_bind, hden_plain, logged_avoid P (ha.symbol ..) fun _ => .inr,
    Functor.map_map, bind_map_left]
  congr 1; funext c; cases c <;> simp

theorem may_output (ha : Apart U) {K ref t x δ n o}
    (h : o ∈ ((hden U G (output bytes K ref t x δ n) (k, L)).eval H).support) :
    o = (none, k, L) ∨ o = (some (bytes (G (n, t, x))), k, L) := by
  rw [hden_output ha] at h
  simp only [eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨_ | c, -, h⟩ := h <;> simp [PMF.pure_map] at h <;> simp [h]

theorem step_value (ha : Apart U) (r : Rel H G s k st) (i t x) :
    Step U bytes v lim H G (.value i t x : Call free) s k st L := by
  simp only [Step, hybCall, fden, sm, hden_bind, hden_kq, keyCall, r.servers, pure_def, pure_bind']
  split_ifs with h
  · have : st.servers.keys[i]?.join = none := by
      rw [r.keys, List.getElem?_map] at h; rcases e : st.servers.keys[i]? with _ | _ | o <;> simp_all
    rw [this]; exact .pure (Or.inr ⟨rfl, rfl, rfl, r⟩)
  · obtain ⟨⟨sk, pk⟩, e⟩ := r.present h
    simp only [e, Option.join_some, hybValue, hden_map, hden_bind, hden_plain, 
      Shape.answer, Shape.onRef, onKey_some e, logged_map, eval_map, eval_bind, PMF.map_bind,
      PMF.bind_map, Function.comp_def, PMF.map_comp]
    refine .bind_map _ ?_
    rintro ⟨⟨l, ok⟩, L'⟩ -
    refine .bind_left fun o ho => ?_
    rcases may_output ha ho with rfl | rfl <;> cases ok
    · simp only [pure_def, hden_pure, eval_pure, PMF.pure_map]
      exact Two.pure (Φ := Ok H G) (Or.inr ⟨rfl, rfl, rfl, { r with }⟩)
    · exact .of_forall fun a ha _ _ => by
        simp [PMF.pure_map] at ha; subst ha; exact .inl (by simp [Flags.Any])
    · exact .of_forall fun a ha _ _ => by
        simp [PMF.pure_map] at ha; subst ha; exact .inl (by simp [Flags.Any])
    · simp only [pure_def, hden_pure, eval_pure, PMF.pure_map]
      exact Two.pure (Φ := Ok H G) (Or.inr ⟨rfl, rfl, rfl, { r with }⟩)

theorem step_check (ha : Apart U) (r : Rel H G s k st) (i t x y) :
    Step U bytes v lim H G (.check i t x y : Call free) s k st L := by
  simp only [Step, hybCall, fden, sm, hden_bind, hden_kq, keyCall, r.servers, pure_def, pure_bind']
  split_ifs with h
  · have : st.servers.keys[i]?.join = none := by
      rw [r.keys, List.getElem?_map] at h; rcases e : st.servers.keys[i]? with _ | _ | o <;> simp_all
    rw [this]; exact .pure (Or.inr ⟨rfl, rfl, rfl, r⟩)
  · obtain ⟨⟨sk, pk⟩, e⟩ := r.present h
    simp only [e, Option.join_some, hybValue, hden_map, hden_bind, hden_plain, 
      Shape.answer, Shape.onRef, onKey_some e, logged_map, eval_map, eval_bind, PMF.map_bind,
      PMF.bind_map, Function.comp_def, PMF.bind_bind]
    refine .bind_same _ ?_
    rintro ⟨⟨l, ok⟩, L'⟩ -
    refine .bind_left fun o ho => ?_
    rcases may_output ha ho with rfl | rfl <;> cases ok
    all_goals simp only [pure_def, hden_pure, eval_pure, PMF.pure_bind, hden_map, hden_plain, eval_map,
      PMF.map_comp, onKey_some e, logged_map, Prod.map, id, if_true, Option.some.injEq]
    · exact .of_map _ _ _ fun c _ => Or.inr ⟨by simp, rfl, rfl, { r with }⟩
    · exact .flag fun a ha => by
        obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha; simp [Flags.Any]
    · exact .flag fun a ha => by
        obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha; simp [Flags.Any]
    · exact .of_map _ _ _ fun c _ => Or.inr ⟨by simp, rfl, rfl, { r with }⟩

theorem step_start (hl : Laws U bytes H) (r : Rel H G s k st) (n t xs) :
    Step U bytes v lim H G (.cli (.start n t xs) : Call free) s k st L := by
  have old : ∀ o j e, (s.f.sessions ++ [o])[j]?.join = some e →
      j = s.f.sessions.length ∧ o = some e ∨ j ≠ s.f.sessions.length ∧ s.f.sessions[j]?.join = some e := by
    intro o j e he
    rcases lt_trichotomy j s.f.sessions.length with c | c | c
    · exact .inr ⟨c.ne, by rwa [List.getElem?_append_left c] at he⟩
    · subst c; exact .inl ⟨rfl, by simpa using he⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at he; simp at he
  have hh : s.f.held[n]?.join = s.cks[n]?.join.map S.cref := by
    rw [r.held, List.getElem?_map]; rcases s.cks[n]? with _ | _ | _ <;> rfl
  simp only [Step, hybCall, fden, sm, hh, Shape.answer, ← r.cks]
  rcases s.cks[n]?.join with _ | ck
  · exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with
      live := fun j e he => r.live j e ((old _ j e he).elim (by simp) And.right) }⟩)
  simp only [Option.map_some, hden_map, hden_plain, logged_map, eval_map, PMF.map_comp]
  refine .of_map _ _ _ ?_
  rintro ⟨⟨l, o⟩, L'⟩ hm
  have hm := may_of_logged P hm
  by_cases b : ∃ r ∈ o, ¬ s.f.fresh S.reqId (S.cref ck) t r.1
  · exact .inl (.inr (.inl (.inr b)))
  have : (o.map Prod.fst).filter (fun req => decide (s.f.fresh S.reqId (S.cref ck) t req ∧
      xs.length = S.nOut)) = o.map Prod.fst := by
    rcases o with _ | o
    · rfl
    · have := (hl.start _ _ _ _ _ hm).1
      simp at b this; simp [Option.filter, b, this]
  simp only [Ok, Function.comp_def, this]
  refine .inr ⟨trivial, by cases o <;> rfl, trivial, { r with sess := fun j => ?_, live := fun j e he => ?_ }⟩
  · by_cases c : j = s.f.sessions.length
    · subst c; cases o <;> simp
    · simp [c, r.sess]
  · rcases old _ j e he with ⟨rfl, c⟩ | ⟨c, he⟩
    · rcases o with _ | o <;> simp at c
      subst c; exact ⟨ck, o.2, by simp, l, hm⟩
    · simpa [c] using r.live j e he

theorem may_outputs (ha : Apart U) {β} {K ref t} (x : β → Bytes) (δ : β → F) (n : β → Index) (l : List β) {o}
    (h : o ∈ ((hden U G (l.mapM fun b => output bytes K ref t (x b) (δ b) (n b)) (k, L)).eval H).support) :
    o.2 = (k, L) ∧ (none ∈ o.1 ∨ o.1 = l.map fun b => some (bytes (G (n b, t, x b)))) := by
  induction l generalizing o with
  | nil => simp at h; simp [h]
  | cons b l ih =>
    simp only [List.mapM_cons, hden_bind, eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨a, h1, c, h2, h3⟩ := h
    simp at h3; subst h3
    rcases may_output ha h1 with rfl | rfl <;> obtain ⟨e, h | h⟩ := ih h2 <;> simp [e, h]

theorem spend_some {f g : Fn} {i t n} (h : f.spend i t n = some g) :
    g.keys = f.keys ∧ g.held = f.held ∧ g.sessions = f.sessions := by
  unfold Fn.spend at h; split_ifs at h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem settle_some {pre} {f g : Fn} {e resp ls is} (h : f.settle pre v e resp ls = some (is, g)) :
    (g.keys = f.keys ∧ g.held = f.held ∧ g.sessions = f.sessions) ∧
    ∃ l, is = l.map (f.index e.ref) ∧ (ls = some l ∨ l = e.inputs.map (fun _ => none) ∧
      ∃ i ∈ f.owner e.ref, ((i, e.tag, e.req), resp) ∈ f.answers) := by
  have tail : ∀ l : List (Option Bytes), (do
      guard (l.length = e.inputs.length ∧ (v → l.all (· = none)))
      let g ← match f.owner e.ref with
        | some i => if f.served pre i e.tag (pre e.req) then f else f.spend i e.tag (l.count none)
        | none => f
      pure (l.map (f.index e.ref), g) : Option _) = some (is, g) →
      (g.keys = f.keys ∧ g.held = f.held ∧ g.sessions = f.sessions) ∧ is = l.map (f.index e.ref) := by
    intro l h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨-, -, h⟩ := h
    split at h
    · split_ifs at h
      · cases h; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · obtain ⟨g', h1, h⟩ := Option.bind_eq_some_iff.1 h
        cases h; exact ⟨spend_some h1, rfl⟩
    · cases h; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  unfold Fn.settle at h
  dsimp only at h
  split_ifs at h with c
  · exact ⟨(tail _ h).1, _, (tail _ h).2, .inr ⟨rfl, by simpa [Option.any_eq_true] using c⟩⟩
  · rcases ls with _ | l
    · cases h
    · exact ⟨(tail _ h).1, l, (tail _ h).2, .inl rfl⟩

theorem step_finish (ha : Apart U) (hl : Laws U bytes H) (r : Rel H G s k st) (j resp) :
    Step U bytes v lim H G (.cli (.finish j resp) : Call free) s k st L := by
  simp only [Step, hybCall, fden, sm, Shape.answer, r.sess]
  rcases he : s.f.sessions[j]?.join with _ | e
  · exact .pure (Or.inr ⟨rfl, rfl, rfl, r⟩)
  obtain ⟨ck, c, hc, live⟩ := r.live j e he
  simp only [hc, Option.map_some]
  by_cases hlim : lim ≤ s.f.rejected
  · rw [if_pos hlim, if_pos hlim]; exact .pure (Or.inr ⟨rfl, rfl, rfl, r⟩)
  rw [if_neg hlim, if_neg hlim]
  simp only [hden_bind, hden_plain, logged_map, eval_map, eval_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def]
  refine .bind_map _ ?_
  rintro ⟨⟨⟨l, d⟩, c'⟩, L'⟩ hm
  have hm := may_of_logged P hm
  have rel : ∀ (g : Fn) m fl, g.keys = s.f.keys ∧ g.held = s.f.held ∧
      g.sessions = s.f.sessions.set j (some { e with isOpen := false }) →
      Rel H G ⟨g, s.cks, Function.update s.sessions j (some (ck, c')), s.bought, m, fl⟩ k
        { st with sessions := Function.update st.sessions j (some c') } := fun g m fl hg =>
    { r with
      keys := hg.1.trans r.keys, held := hg.2.1.trans r.held
      sess := fun i => by by_cases a : i = j <;> simp [a, r.sess]
      live := fun i e' he' => by
        rw [hg.2.2] at he'
        by_cases a : i = j
        · subst a
          have : e' = { e with isOpen := false } := by
            rw [List.getElem?_set_self'] at he'
            rcases h : s.f.sessions[i]? with _ | _ <;> simp_all
          subst this
          exact ⟨ck, c', by simp, fun r o ho => hl.honest.once _ _ _ _ hm r o.1 o.2 ho⟩
        · rw [List.getElem?_set_ne (Ne.symm a)] at he'
          simpa [a] using r.live i e' he' }
  rcases d with _ | d
  · refine .pure ?_
    simp only [Option.map_none]
    split
    · exact .inr ⟨rfl, rfl, rfl, rel _ _ _ ⟨rfl, rfl, rfl⟩⟩
    · rename_i is g hg
      split_ifs at hg with o
      obtain ⟨-, l, -, h | h⟩ := settle_some hg
      · cases h
      · exact .inl (.inl (.inr ⟨⟨o, h.2⟩, by simp⟩))
  have o : e.isOpen := by
    by_contra o; rw [Live, if_neg o] at live; cases live _ _ hm
  simp only [hden_bind, eval_bind, o, if_true, Option.map_some]
  refine .bind_left fun y hy => ?_
  obtain ⟨hk, hy⟩ := may_outputs ha _ _ _ _ hy
  rcases y with ⟨ys, _⟩; cases hk
  refine .pure ?_
  rcases hy with hy | hy
  · exact .inl (.inr (.inr (.inr (.inl (.inr hy)))))
  rcases hg : Fn.settle S.reqId _ v e resp (some (d.map fun d => P.label (P.dev d))) with _ | ⟨is, g⟩
  · by_cases dv : v ∧ ∃ a ∈ d, a ≠ C.one
    · exact .inl (.inr (.inr (.inl (.inr dv))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr ⟨rfl, dv⟩)))))
  · obtain ⟨hf, l', rfl, h⟩ := settle_some hg
    by_cases b : (d.map fun d => P.label (P.dev d)) = l'
    · subst b
      refine .inr ⟨?_, rfl, rfl, rel g _ _ hf⟩
      simp only at hy; subst hy
      simp only [List.map_map, Function.comp_def, Option.getD_some, List.zip_map_left]
      rw [← List.zip_swap, List.map_map]; rfl
    · obtain ⟨rfl, h'⟩ := h.resolve_left fun h => b (Option.some.inj h)
      exact .inl (.inl (.inr ⟨⟨trivial, h'⟩, fun h => b (Option.some.inj h)⟩))

theorem step_call (hs : Static U bytes free) (ha : Apart U) (hl : Laws U bytes H) (r : Rel H G s k st)
    (q : Call free) : Step U bytes v lim H G q s k st L := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  exacts [step_free hs r .., step_key r .., step_corrupt r .., step_upkeep r .., step_eval r ..,
    step_value ha r .., step_check ha r .., step_load r .., step_start hl r .., step_finish ha hl r ..]

theorem step_hash (hs : Static U bytes free) (ha : Apart U) (r : Rel H G s k st) (q : Q) :
    Two (fun o o' => Ok H G o (o'.1.1, o'.1.2, o'.2)) ((hden U G (hybHash P q s) (k, L)).eval H)
      ((sden bytes G (P.hashCall bytes q (st, L)) s.f).eval H) := by
  simp only [hybHash, Shape.hashCall, sden_bind, sden_lift]
  rcases hq : P.read q with _ | ⟨ref, t, x, w⟩
  · simp only [hden_map, hden_plain, eval_map, eval_bind, PMF.bind_map, PMF.map_comp]
    rw [← PMF.bind_pure_comp]
    exact .bind_same _ fun c _ => .pure (Or.inr ⟨rfl, rfl, rfl, r⟩)
  have hk : P.keep q = false := Bool.eq_false_iff.2 fun e => by simpa [hq] using hs.keep q e
  simp only [logged_ask P hk, hden_bind, hden_kq, keyCall, r.servers, sden_bind, sden_lift, eval_map,
    eval_bind, eval_ask, PMF.pure_map, PMF.pure_bind, PMF.bind_map, Function.comp_def]
  refine .bind_same _ ?_
  rintro ⟨⟨i, _ | K⟩, L'⟩ -
  · simp only [hden_map, hden_plain, logged_ask P hk, eval_map, eval_ask, PMF.pure_map]
    exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with servers := rfl }⟩)
  simp only [hden_bind, hden_plain, logged_avoid P (ha.symbol ..) fun _ => .inr, sden_bind, sden_lift,
    eval_map, eval_bind, PMF.bind_map, Function.comp_def]
  refine .bind_same _ ?_
  rintro (_ | c) -
  · simp only [hden_map, hden_plain, logged_ask P hk, eval_map, eval_ask, PMF.pure_map]
    exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with servers := rfl }⟩)
  dsimp only
  generalize P.label (w / c) = l
  rcases i with _ | i <;> rcases l with _ | l
  rotate_left 2
  · simp only [Shape.value, r.bought, hden_map, hden_named, eval_map, eval_ask, PMF.pure_map, sden_bind]
    by_cases b : (i, t, x) ∈ s.bought
    · simp only [b, if_true]
      exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with servers := rfl }⟩)
    simp only [b, if_false, sden_map, sden_call]
    rcases hg : s.f.spend i t 1 with _ | g
    · exact .of_forall fun a ha _ _ => Or.inl (by simp at ha; simp [ha, Flags.Any])
    obtain ⟨h1, h2, h3⟩ := spend_some hg
    refine .pure (Or.inr ⟨rfl, rfl, rfl, { r with
      servers := rfl, keys := h1.trans r.keys, held := h2.trans r.held
      live := fun j e he => r.live j e (h3 ▸ he), bought := fun p => ?_ }⟩)
    by_cases a : p = (i, t, x)
    · simp [a]
    · simp [a, List.lookup_cons, beq_eq_false_iff_ne.2 a, r.bought]
  all_goals
    simp only [Shape.value, hden_map, hden_named, eval_map, eval_ask, PMF.pure_map, sden_bind, sden_map,
      sden_other, eval_bind, eval_pure, PMF.pure_bind]
    exact .pure (Or.inr ⟨rfl, rfl, rfl, { r with servers := rfl }⟩)

end Sylvanite.Final.Uc.Idl
