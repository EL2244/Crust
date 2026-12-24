import Sylvanite.Proof.Impl.ReduceVictimBound
import Sylvanite.Proof.Impl.ReduceVictimSpec
import Sylvanite.Proof.Impl.ReduceTidySuite
/-! The victim layer against the handler `mute`, under a fixed hash function. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Victim
open Final Final.Model Cost Scheme Trie Table Layer Privacy
open Sylvanite.Comp hiding pure
open Forger (Good)

section general
variable {G α β Q : Type} {RG : G → Type} {two : Bytes → Bool} {H : Bytes → Block}

theorem sim_liftR {R : Q → Type} {good : ∀ q : Q ⊕ G, SumR R RG q → Prop} {Ψ : α → β → Prop} {ε}
    {c : Comp G RG α} {c' : Comp G RG β} (x : Sim (fun g => good (.inr g)) Ψ ε c c') :
    Sim good Ψ ε (liftR c) (liftR c') := fun τ h I hI t ht => by
  have e : ∀ {γ} (d : Comp G RG γ), (liftR d : Comp (Q ⊕ G) (SumR R RG) γ).run h t =
      d.run (fun g => h (.inr g)) t := fun d => run_subst_ask (R := SumR R RG) Sum.inr h d t
  rw [e, e]; exact x τ _ I (fun g => hI (.inr g)) t ht

/-- The weight of the strings `two`. -/
def wTwo (two : Bytes → Bool) : (timed.E ⊕ Bytes) ⊕ G → ℕ
  | .inl (.inr b) => if two b then 1 else 0
  | _ => 0

theorem fixP_eq {c : timed.Adv G RG α} (h : c.Cost (wTwo two) 0) : fixP two H c = liftR (fix H c) := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (h.of_sample b))
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    have ih := fun r => ih r (by simpa using h2 r)
    rcases q with (n | b) | g
    · exact ih _
    · have : two b = false := by by_contra e; simp [wTwo, Bool.not_eq_false _ ▸ e] at h1
      refine Eq.trans ?_ (ih (H b))
      simp only [fixP, subst_query, Cost.str, this]; rfl
    · exact congrArg (Comp.query _) (funext ih)

/-- The same with the calls. -/
def wAny (two : Bytes → Bool) : (timed.E ⊕ Bytes) ⊕ G → ℕ
  | .inl (.inr b) => if two b then 1 else 0
  | .inl _ => 0
  | .inr _ => 1

theorem silent {good} {c : timed.Adv G RG α} {P} (h : c.Bound (wAny two) 0 P) (b : β) :
    Sim good (fun _ a => P a) 0 (pure b) (fixP two H c) := by
  induction c with
  | pure a => exact Sim.pure (Ψ := fun _ a => P a) (a := b) (b := a) h
  | sample p k ih => exact fun τ g I hI t ht => Lift.bind_right fun x _ => ih x (h x) τ g I hI t ht
  | query q k ih =>
    have ih := fun r => ih r ((h.2 r).mono (Nat.zero_sub _).le fun _ h => h)
    rcases q with (n | x) | g
    · exact ih _
    · have : two x = false := by by_contra e; simpa [wAny, Bool.not_eq_false _ ▸ e] using h.1
      simp only [fixP, subst_query, Cost.str, this]; exact ih (H x)
    · simpa [wAny] using h.1

theorem fixP_bind (c : timed.Adv G RG α) (k : α → timed.Adv G RG β) :
    fixP two H (c >>= k) = fixP two H c >>= fun a => fixP two H (k a) := subst_bind ..

theorem fixP_sim {Q σ} {R : Q → Type} (k : ∀ q, σ → timed.Adv G RG (R q × σ)) (A : Comp Q R α) (s : σ) :
    fixP two H (A.sim k s) = A.sim (fun q s => fixP two H (k q s)) s := subst_sim ..

theorem sim_post {good : ∀ g, RG g → Prop} {Ψ : α → β → Prop} {ε} {c : Comp G RG α} {c' : timed.Adv G RG β}
    {w m P} (x : Sim good Ψ ε c (fix H c')) (b : c'.Bound w m P) :
    Sim good (fun a b => Ψ a b ∧ P b) ε c (fix H c') := fun τ h I hI t ht => by
  have : ∀ t, ∀ o ∈ ((fix H c').run h t).support, P o.1 := by
    clear x
    induction c' generalizing m with
    | pure a => intro t o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact b
    | sample p k ih =>
      intro t o ho
      obtain ⟨y, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
      exact ih y (b y) t o ho
    | query q k ih =>
      rcases q with q | g
      · exact ih _ (b.2 _)
      · intro t o ho
        obtain ⟨y, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
        exact ih y.1 (b.2 _) _ o ho
  exact (x τ h I hI t ht).mono_support fun a _ o ho y => ⟨⟨y.1, this t o ho⟩, y.2⟩
end general

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {n : Nums} {H : Bytes → Block}

variable (cx H) in
noncomputable abbrev nxt (k : ℕ) (o : victim.VictimPhase × act.Act) :=
  next (victimProgram cx) srvBelow H k (some o)

/-- The answer is written in the reply, and the states are related. -/
def Match (K : ClientCode cx S L X E ε) (q : Told) (o : q.Ans × Spec X)
    (o' : Option (victim.VictimPhase × List Bytes)) : Prop :=
  ∃ t r, o' = some (.Ready t, r) ∧ (Reply.dec r).told q = o.1 ∧ Rep K t o.2

theorem nxt_draw (k s) : Eqv (nxt cx H k (s, .Draw 0#usize true)) (fix H (goV cx k s true (0#u8, []))) :=
  fun _ _ _ => PMF.pure_bind ..

theorem ret_sim {q P r o a f k} (h : Ret P r o) (hl : ∀ x ∈ r.leak, x < 256) (ha : r.told q = a)
    (hp : ∀ t, P t → Rep K t f) : Sim Good (Match K q) 0 (pure (a, f)) (nxt cx H k o) := by
  obtain ⟨t, m, rfl, e, x⟩ := h
  exact Sim.pure ⟨t, _, rfl, by rw [e, Reply.dec_enc _ hl, ha], hp t x⟩

theorem plain_go {s} (h : routedAt s = false) {op m} (hm : Cost.Short m) {k} {o : RMsg → _}
    (e : ∀ O m' w, stepO O cx s op m' w = .ok (o m')) :
    ∃ m', ofMsg m' = m ∧ Eqv (fix H (goV cx (k + 1) s false (op, m))) (nxt cx H k (o m')) := by
  obtain ⟨m', e1, e2⟩ := toMsg_some hm
  obtain ⟨w₀, e3⟩ := nil_words
  exact ⟨m', e2, go_step _ _ e1 e3 (fine_plain h op m' w₀).1 (e H m' w₀)⟩

theorem ask_sim {q s a g f k} (e : srvBelow.dec (ofMsg a) = some g) (φ : g.Ans ℕ → q.Ans)
    (hφ : ∀ r : Reply, r.told q = φ (r.to g)) (hr : Rep K s f) :
    Sim Good (Match K q) 0 ((fun r => (φ r, f)) <$> Comp.ask (R := Srv.Ans ℕ) g)
      (nxt cx H (k + 1) (.Passing s, .Ask a)) := by
  simp only [nxt, next, e, Option.elim]
  refine (Sim.ask g).bind0 ?_
  rintro r _ ⟨rfl, h1, h2, -⟩
  obtain ⟨m, em, go⟩ := plain_go (cx := cx) (H := H) (s := .Passing s) rfl (op := 0#u8) (k := k)
    (m := Cost.clip (srvBelow.enc g r)) ⟨(clip_short _).1.trans_lt (by norm_num),
      fun b hb => ((clip_short _).2 b hb).trans_lt (by norm_num)⟩
    (o := fun m => (.Ready s, .Return m)) fun _ _ _ => rfl
  refine Sim.congr (.refl _) go (Sim.pure ⟨s, _, rfl, ?_, hr⟩)
  rw [em, hφ, show Cost.clip (srvBelow.enc g r) = _ from h1, Reply.through g r h2]

variable (St : Steps K n) (Cl : Closed K)

include St in
/-- A routed step against a program `p` on the private function. -/
theorem routed_sim {c s} (hc : c < 2 ^ 127) (hw : Wf K c s) (hr : routedAt s)
    (tot : ∀ O m w, WP.spec (stepO O cx s 0#u8 m w) fun _ => True) {β γ : Type}
    {p : Comp Bytes (fun _ => Block) β} {law : PMF β} {δ δ'} (cl : Close δ law (out (unif _) p []))
    {Φ : β → _ → Prop} (hp : ∀ F m w, WP.spec (stepO (blend pub H F) cx s 0#u8 m w) fun o =>
      ∃ x, p.eval F = PMF.pure x ∧ Φ x o) {G : β → Comp Srv (Srv.Ans ℕ) γ} {Ψ k}
    (hk : ∀ x o, Φ x o → Sim Good Ψ δ' (G x) (nxt cx H k o)) :
    Sim Good Ψ (δ + δ') (coin law >>= G) (fix H (goV cx (k + 1) s true (0#u8, []))) := by
  obtain ⟨m₀, hm⟩ := nil_msg
  obtain ⟨w₀, hw₀⟩ := nil_words
  obtain ⟨q, l, e⟩ := go_routed_rel (H := H) (n := k) srvBelow (routes cx) hm hw₀
    (fine_routed St hc hw hr fun O => tot O m₀ w₀) (p := p) (Ψ := Φ) fun F => by
      obtain ⟨o, e, x, h1, h2⟩ := WP.spec_imp_exists (hp F m₀ w₀)
      exact ⟨o, x, e, h1, h2⟩
  refine Sim.congr (.refl _) e ((Sim.bind (ε' := δ') (Sim.coin ((Lift.of_close cl).trans l)) ?_).mono (fun _ _ h => h)
    (by rw [add_zero]))
  rintro x _ ⟨_, rfl, o, rfl, ho⟩
  exact hk x o ho

include St in
/-- A routed step that draws no coins. -/
theorem det_sim {c s} (hc : c < 2 ^ 127) (hw : Wf K c s) (hr : routedAt s) {Φ : (Bytes → Block) → _ → Prop}
    (sp : ∀ O m w, WP.spec (stepO O cx s 0#u8 m w) (Φ O)) {γ δ} {G : Comp Srv (Srv.Ans ℕ) γ} {Ψ k}
    (hk : ∀ F o, Φ (blend pub H F) o → Sim Good Ψ δ G (nxt cx H k o)) :
    Sim Good Ψ δ G (fix H (goV cx (k + 1) s true (0#u8, []))) := by
  have := routed_sim (H := H) St hc hw hr (fun O m w => WP.spec_mono (sp O m w) fun _ _ => trivial)
    (p := .pure ()) (law := PMF.pure ()) (δ := 0) (Close.of_eq (by simp)) (Φ := fun _ o => ∃ F, Φ (blend pub H F) o)
    (fun F m w => WP.spec_mono (sp _ m w) fun o h => ⟨(), rfl, F, h⟩) (G := fun _ => G) (k := k)
    fun _ o ⟨F, h⟩ => hk F o h
  rw [zero_add] at this
  exact Sim.congr ((Eqv.coin_pure ()).bind fun _ => .refl G).symm (.refl _) this

/-! ### The states stay related -/

theorem join_snoc {γ} (l : List (Option γ)) (a : Option γ) (i : ℕ) :
    (l ++ [a])[i]?.join = if i = l.length then a else l[i]?.join := by
  rcases lt_trichotomy i l.length with h | rfl | h
  · rw [List.getElem?_append_left h, if_neg h.ne]
  · simp
  · rw [if_neg h.ne', List.getElem?_eq_none h.le, List.getElem?_eq_none (by simp; omega)]

theorem Rep.loaded {s f k t} {ck : Option X.mute.CK} (h : Rep K s f) (hk : Option.Rel K.Key k ck)
    (e : Loaded S s k ck t) {g : X.mute.Clients} (g1 : g.keys = f.2.keys ++ [ck]) (g2 : g.sessions = f.2.sessions)
    (hv : ∀ r, r ∈ g.valid.map Prod.fst ↔ r ∈ f.2.valid.map Prod.fst ∨ ck.map S.cref = some r) :
    Rep K t (f.1, g) := by
  obtain ⟨e1, e2, e3, e4, -, -, e7, e8⟩ := e
  refine ⟨e1 ▸ h.pw, by simp [g1, e4, h.loads], fun i hi => ?_, fun r => by rw [e8, h.valid, hv],
    by rw [e3, g2]; exact h.starts, by rw [e2, g2]; exact h.sessions⟩
  have := h.keys i hi
  rw [e7, g1, join_snoc, ← h.loads]
  by_cases c : i = s.loads.val
  · rw [if_pos c, if_pos (congrArg num c)]
    rw [List.getElem?_eq_none (by rw [c, h.loads]), c] at this
    rw [c]
    generalize lookB s.keys (num s.loads.val) = z at this ⊢
    cases this
    cases hk with
    | none => exact .none
    | some y => exact .some y
  · rwa [if_neg c, if_neg fun x => c (num_inj hi (by scalar_tac) x)]

theorem Rep.bumped {s f t} (h : Rep K s f) (e : Bumped s t) {g : X.mute.Clients} (g1 : g.keys = f.2.keys)
    (g2 : g.valid = f.2.valid) (g3 : g.sessions = f.2.sessions ++ [none]) : Rep K t (f.1, g) := by
  obtain ⟨i, hi, rfl⟩ := e
  refine ⟨h.pw, g1 ▸ h.loads, g1 ▸ h.keys, g2 ▸ h.valid, by simp [g3, hi, h.starts], fun j hj => ?_⟩
  have := h.sessions j hj
  rw [g3, join_snoc]; split
  · rename_i c; rwa [List.getElem?_eq_none c.ge] at this
  · exact this

theorem Rep.opened {s f t d a} {st : X.mute.St} (h : Rep K s f)
    (e : Stored s (num s.starts.val) (some d) (s.starts.val + 1) t) (hd : K.Dm d st) {g : X.mute.Clients}
    (g1 : g.keys = f.2.keys) (g2 : g.valid = f.2.valid) (g3 : g.sessions = f.2.sessions ++ [some (a, st)]) :
    Rep K t (f.1, g) := by
  obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := e
  refine ⟨e1 ▸ h.pw, e3 ▸ g1 ▸ h.loads, e2 ▸ g1 ▸ h.keys, e4 ▸ g2 ▸ h.valid, by simp [g3, e5, h.starts],
    fun j hj => ?_⟩
  rw [e7, g3, join_snoc, ← h.starts]
  by_cases c : j = s.starts.val
  · rw [if_pos c, if_pos (congrArg num c)]; exact .some hd
  · rw [if_neg c, if_neg fun x => c (num_inj hj (by scalar_tac) x)]; exact h.sessions j hj

theorem Rep.spent {s f t j a b} (h : Rep K s f) (hj : j < 2 ^ 128) (e : f.2.sessions[j]? = some b)
    (ht : Stored s (num j) none s.starts.val t ∨ (t = s ∧ lookB s.sessions (num j) = some none))
    {g : X.mute.Clients} (g1 : g.keys = f.2.keys) (g2 : g.valid = f.2.valid)
    (g3 : g.sessions = f.2.sessions.set j (some (a, K.spent))) : Rep K t (f.1, g) := by
  have lt : j < f.2.sessions.length := (List.getElem?_eq_some_iff.1 e).1
  have k : ∀ {u : victim.Held}, (∀ y, lookB u.sessions y = if y = num j then some none else lookB s.sessions y) →
      ∀ i < 2 ^ 128, Option.Rel (fun o st => o.elim (st.2 = K.spent) (K.Dm · st.2)) (lookB u.sessions (num i))
        g.sessions[i]?.join := fun e7 i hi => by
    rw [e7, g3]
    by_cases c : i = j
    · rw [if_pos (congrArg num c), c]
      erw [List.getElem?_set_self lt]; exact .some rfl
    · rw [if_neg fun x => c (num_inj hi hj x)]
      erw [List.getElem?_set_ne (Ne.symm c)]; exact h.sessions i hi
  have l : g.sessions.length = f.2.sessions.length := by rw [g3]; exact List.length_set ..
  rcases ht with ⟨e1, e2, e3, e4, e5, -, e7⟩ | ⟨rfl, x⟩
  · exact ⟨e1 ▸ h.pw, e3 ▸ g1 ▸ h.loads, e2 ▸ g1 ▸ h.keys, e4 ▸ g2 ▸ h.valid, by rw [e5, l, h.starts], k e7⟩
  · exact ⟨h.pw, g1 ▸ h.loads, g1 ▸ h.keys, g2 ▸ h.valid, by rw [l, h.starts],
      k fun y => by split <;> simp [*]⟩

/-! ### The calls -/

theorem coin_sim {β γ} {p : PMF β} {φ : β → γ} {a} (e : p.map φ = PMF.pure a) {Ψ δ}
    {c : Comp Srv (Srv.Ans ℕ) (Option (victim.VictimPhase × List Bytes))}
    (h : Sim Good Ψ δ (pure a) c) : Sim Good Ψ δ (φ <$> coin p) c :=
  Sim.congr (fun _ g t => by
    rw [run_map, run_coin, PMF.map_comp]
    exact (PMF.map_comp φ p (·, t)).symm.trans (by rw [e]; exact PMF.pure_map ..)) (.refl _) h

theorem coin_left {β γ} {p : PMF β} {φ : β → γ} {a} (e : p = PMF.pure a) {Ψ δ}
    {c : Comp Srv (Srv.Ans ℕ) (Option (victim.VictimPhase × List Bytes))}
    (h : Sim Good Ψ δ (pure (φ a)) c) : Sim Good Ψ δ (φ <$> coin p) c :=
  coin_sim (by rw [e, PMF.pure_map]) h

theorem ev_bind {β γ} {c : Comp Bytes (fun _ => Block) β} {k : β → Comp Bytes (fun _ => Block) γ} {a b}
    (e : c.eval H = PMF.pure a) (e' : (k a).eval H = PMF.pure b) : (c >>= k).eval H = PMF.pure b := by
  rw [eval_bind, e, PMF.pure_bind, e']

theorem map_coin {G RG α β} (p : PMF α) (f : α → β) : Eqv (f <$> coin p : Comp G RG β) (coin (p.map f)) :=
  fun _ _ _ => by simp [PMF.map_comp, Function.comp_def]

theorem eqv_bind {G RG α β} (p : PMF α) (k : α → PMF β) :
    Eqv (coin (p.bind k) : Comp G RG β) (coin p >>= fun a => coin (k a)) := fun _ _ _ => PMF.bind_bind ..

theorem coin_bind_sim {β γ κ} {p : PMF β} {φ : β → γ} {l : PMF κ} {k : κ → PMF γ} (e : p.map φ = l.bind k) :
    Eqv (φ <$> coin p : Comp Srv (Srv.Ans ℕ) γ) (coin l >>= fun x => coin (k x)) := fun _ g t => by
  rw [run_map, run_coin, PMF.map_comp]
  exact (PMF.map_comp φ p (·, t)).symm.trans (by rw [e, PMF.map_bind]; simp [Function.comp_def])

include St Cl in
theorem tries_sim {c s m i t tw g key ck q} (hc : c + 1 < 2 ^ 127) (hs : HeldWf K c s)
    (hm : ofMsg m = [num i, t]) (ht : t.length < 2 ^ 30) (hg : K.Tw tw t g)
    (hl : lookB s.keys (num i) = some key) (hk : K.Key key ck) {G : ℕ × Option (Bytes × X.St) → q.Ans × Spec X}
    (fail : ∀ o k, Ret (Bumped s) { leak := [32] } o → Sim Good (Match K q) 0 (pure (G (32, none))) (nxt cx H k o))
    (ok : ∀ a req d st o k, a ≤ 32 → K.Dm d st → Ret (Stored s (num s.starts.val) (some d) (s.starts.val + 1))
      { leak := [a], a := some req } o → Sim Good (Match K q) 0 (pure (G (a, some (req, st)))) (nxt cx H k o)) :
    ∀ k (a : U32) j, a.val + (k + 1) = 32 → k + 1 ≤ j →
    Sim Good (Match K q) ((k + 1 : ℕ) * ε)
      (coin ((triesLaw (K.att H ck t g) (k + 1)).map fun r => G (a.val + r.1, r.2)))
      (fix H (goV cx j (.Trying s m tw a) true (0#u8, []))) := by
  obtain ⟨x, y, e, ex, ey⟩ := pair_of hm
  obtain ⟨p, cl, hp⟩ := Cl.blind H key ck y.deref tw g hk (by rw [bs_deref, ey]; exact hg)
  rw [bs_deref, ey] at cl
  have inj : ∀ info : Slice U8, bs info = t → info = y.deref := fun info e => by
    have : toU (bs info) = toU (bs y.deref) := by rw [e, bs_deref, ey]
    exact Slice.ext _ _ (by simpa only [toU_bytesV] using this)
  have l2 : s.starts.val < 2 ^ 127 := by have := hs.starts; omega
  let Rl := Option.Rel fun (a : V × dummy.Dummy) (b : Bytes × X.St) =>
    bv a.1 = b.1 ∧ a.1.length < 2 ^ 24 ∧ K.Dm a.2 b.2
  have one : ∀ k (a : U32) j, a.val + (k + 1) = 32 → (∀ b : U32, b.val = a.val + 1 → b.val < 32 →
      Sim Good (Match K q) (k * ε) (coin ((triesLaw (K.att H ck t g) k).map fun r => G (b.val + r.1, r.2)))
        (fix H (goV cx j (.Trying s m tw b) true (0#u8, [])))) → Sim Good (Match K q) ((k + 1 : ℕ) * ε)
      (coin ((triesLaw (K.att H ck t g) (k + 1)).map fun r => G (a.val + r.1, r.2)))
      (fix H (goV cx (j + 1) (.Trying s m tw a) true (0#u8, []))) := by
    intro k a j ha ih
    rw [triesLaw, PMF.map_bind]
    refine Sim.congr (eqv_bind _ _) (.refl _) ((routed_sim St (s := .Trying s m tw a) hc
      ⟨hs, by omega, pair_msg hm ht, by omega, g, by rw [hm]; exact hg⟩ rfl
      (fun O _ _ => WP.spec_mono (trying_spec O s m hm l2 hs.ok.2.2 tw a (by omega) (Φ := fun _ => True)
        (fun _ => trivial) fun key' info e ei => ?_) fun _ _ => trivial) cl
      (Φ := fun x o => ∃ r, Rl r x ∧ match r with
        | some x => Ret (Stored s (num s.starts.val) (some x.2) (s.starts.val + 1))
          { leak := [a.val + 1], a := some (bv x.1) } o
        | none => if a.val + 1 < 32 then ∃ b : U32, b.val = a.val + 1 ∧
          o = (.Trying s m tw b, .Draw 0#usize true) else Ret (Bumped s) { leak := [32] } o)
      (fun F _ _ => WP.spec_mono (trying_spec _ s m hm l2 hs.ok.2.2 tw a (by omega)
        (Φ := fun r => ∃ x, p.eval F = PMF.pure x ∧ Rl r x) (fun e => by rw [hl] at e; cases e) fun key' info e ei => by
          rw [hl] at e; cases e; rw [inj info ei]; exact hp F)
        fun o ⟨r, ⟨x, h1, h2⟩, h3⟩ => ⟨x, h1, r, h2, h3⟩) (δ' := k * ε) (G := fun x => coin _) ?_).mono
      (fun _ _ h => h) (by push_cast; rw [add_mul, one_mul, add_comm]))
    · obtain ⟨ck', hk'⟩ := hs.keys _ _ e
      obtain ⟨p, -, hp⟩ := K.blind O key' ck' info tw g hk' (ei ▸ hg)
      have := hp O O (Near.refl O)
      rw [blend_self] at this
      exact WP.spec_mono this fun _ _ => trivial
    rintro x o ⟨r, h2, h3⟩
    cases h2 with
    | none =>
      dsimp only at h3 ⊢
      rw [PMF.map_comp]
      split at h3
      · obtain ⟨b, hb, rfl⟩ := h3
        refine Sim.congr (.refl _) (nxt_draw _ _) ?_
        have := ih b hb (by omega)
        simp only [hb, Function.comp_def, Nat.add_assoc, Nat.add_comm 1] at this ⊢
        exact this
      · obtain rfl : k = 0 := by omega
        rw [triesLaw, PMF.pure_map]
        refine Sim.congr (Eqv.coin_pure _) (.refl _) ?_
        rw [show a.val = 31 by omega, Nat.cast_zero, zero_mul]
        exact fail o j h3
    | some y =>
      dsimp only at h3 ⊢
      rw [PMF.pure_map]
      refine Sim.congr (Eqv.coin_pure _) (.refl _) ((ok _ _ _ _ o j (by omega) y.2.2 (y.1 ▸ h3)).mono
        (fun _ _ h => h) zero_le)
  intro k
  induction k with
  | zero => intro a j ha hj; obtain ⟨j, rfl⟩ : ∃ x, j = x + 1 := ⟨j - 1, by omega⟩
            exact one 0 a j ha fun b _ _ => by omega
  | succ k ih => intro a j ha hj; obtain ⟨j, rfl⟩ : ∃ x, j = x + 1 := ⟨j - 1, by omega⟩
                 exact one _ a j ha fun b _ _ => ih b j (by omega) (by omega)

theorem not_some {γ} {l : List (Option γ)} {i : ℕ} (h : l[i]?.join = none) : l[i]? = none ∨ l[i]? = some none := by
  rcases e : l[i]? with _ | _ | _ <;> simp_all

theorem is_some {γ} {l : List (Option γ)} {i : ℕ} {a} (h : l[i]?.join = some a) : l[i]? = some (some a) := by
  rcases e : l[i]? with _ | _ | _ <;> simp_all

/-- Calls that start a client. -/
def starts : Told → ℕ | .pw (.cli (.start ..)) => 1 | _ => 0

/-- The layer answers `q` as `mute` does. -/
def Answers (K : ClientCode cx S L X E ε) (H : Bytes → Block) (q : Told) : Prop :=
  ∀ c s m k cl, c + 1 < 2 ^ 127 → HeldWf K c s → Small q → ofMsg m = (toldMsg q).2 → Rep K s (s.pw.map bv, cl) →
    Sim Good (Match K q) (starts q * (32 * ε)) (mute H q (s.pw.map bv, cl))
      (fix H (goV cx (k + 33) (.Called s (toldMsg q).1 m) true (0#u8, [])))

include St in
theorem called_det {c s m q k} (hc : c + 1 < 2 ^ 127) (hs : HeldWf K c s) (hq : Small q)
    (hm : ofMsg m = (toldMsg q).2) {Φ : (Bytes → Block) → _ → Prop}
    (sp : ∀ O, WP.spec (@victim.ready (Hasher.oracle O) cx s (toldMsg q).1 m) (Φ O)) {δ G}
    (hk : ∀ F o, Φ (blend pub H F) o → Sim Good (Match K q) δ G (nxt cx H (k + 32) o)) :
    Sim Good (Match K q) δ G (fix H (goV cx (k + 33) (.Called s (toldMsg q).1 m) true (0#u8, []))) :=
  det_sim St (s := .Called s (toldMsg q).1 m) hc ⟨hs, by omega, .inl ⟨q, hq, by rw [hm]⟩⟩ rfl (fun O _ _ => sp O) hk

theorem zero_sim {q} {c : Comp Srv (Srv.Ans ℕ) (q.Ans × Spec X)} {d δ} (h : Sim Good (Match K q) 0 c d) :
    Sim Good (Match K q) δ c d := h.mono (fun _ _ h => h) zero_le

include St Cl

omit Cl in
theorem answers_srv {g} : Answers K H (.pw (.srv g)) := by
  intro c s m k cl hc hs hq hm hr
  obtain ⟨d, o⟩ := dec_srv hq
  refine called_det St hc hs hq hm (fun O => ready_srv O s m _ o (by
    have := (short_told hq).1; rw [← hm] at this; simpa [ofMsg] using this)) ?_
  rintro F _ ⟨a, rfl, ea⟩
  exact zero_sim (ask_sim (q := .pw (.srv g)) (g := g) (by rw [ea, hm]; exact d) (fun r => r) (fun _ => rfl) hr)

omit Cl in
theorem answers_end {D} : Answers K H (.pw (.enrol D)) := by
  intro c s m k cl hc hs hq hm hr
  refine called_det St hc hs hq hm (fun O => ready_end O s m) ?_
  rintro F _ ⟨a, rfl, -⟩
  exact Sim.pure ⟨s, _, rfl, rfl, hr⟩ _

omit Cl in
theorem answers_steal {i t} : Answers K H (.pw (.steal i t)) := by
  intro c s m k cl hc hs hq hm hr
  refine called_det St hc hs hq hm (fun O => ready_uses O s m 12#u8 (by decide) hm (K.nOut.1 ▸ K.nOut.2)) fun F o h => zero_sim ?_
  simp only [mute]
  rcases hx : s.pw with _ | x <;> rw [hx] at h hr
  · exact ret_sim h nofun rfl fun _ e => e ▸ hr
  obtain ⟨a, rfl, ea⟩ := h
  exact ask_sim (q := .pw (.steal i t)) ((congrArg _ ea).trans (dec_pw hq.1 t _).1) (fun r => r) (fun _ => rfl) hr

omit Cl in
theorem answers_watch {i t} : Answers K H (.pw (.watch i t)) := by
  intro c s m k cl hc hs hq hm hr
  refine called_det St hc hs hq hm (fun O => ready_uses O s m 13#u8 (by decide) hm (K.nOut.1 ▸ K.nOut.2)) fun F o h => zero_sim ?_
  simp only [mute]
  rcases hx : s.pw with _ | x <;> rw [hx] at h hr
  · exact ret_sim h nofun rfl fun _ e => e ▸ hr
  obtain ⟨a, rfl, ea⟩ := h
  exact ask_sim (q := .pw (.watch i t)) ((congrArg _ ea).trans (K.nOut.1 ▸ (dec_pw hq.1 t _).2.1)) (fun r => r) (fun _ => rfl) hr

omit Cl in
theorem answers_open {i t} : Answers K H (.pw (.start i t)) := by
  intro c s m k cl hc hs hq hm hr
  refine called_det St hc hs hq hm (fun O => ready_uses O s m 14#u8 (by decide) hm (K.nOut.1 ▸ K.nOut.2)) fun F o h => zero_sim ?_
  simp only [mute]
  rcases hx : s.pw with _ | x <;> rw [hx] at h hr
  · exact ret_sim h nofun rfl fun _ e => e ▸ hr
  obtain ⟨a, rfl, ea⟩ := h
  exact ask_sim (q := .pw (.start i t)) ((congrArg _ ea).trans (K.nOut.1 ▸ (dec_pw hq.1 t _).2.2)) (fun r => r) (fun _ => rfl) hr

theorem answers_full {pk r} : Answers K H (.pw (.cli (.load (.full pk r)))) := by
  intro c s m k cl hc hs hq hm hr
  have l1 : s.loads.val < 2 ^ 127 := by have := hs.loads; omega
  refine called_det St hc hs hq hm (fun O => ready_full K O s m hm ⟨hs.ok.1, hs.ok.2.1⟩ l1) ?_
  rintro F o ⟨key, ck, e, h1, h2⟩
  rw [Cl.validate] at e
  refine zero_sim (coin_left (ev_bind e rfl) (ret_sim h2 (by simp) rfl fun t x => hr.loaded h1 x rfl rfl fun y => ?_))
  cases ck <;> simp [ClientSim.mute, eq_comm]

theorem answers_short {sh r} : Answers K H (.pw (.cli (.load (.short sh r)))) := by
  intro c s m k cl hc hs hq hm hr
  have l1 : s.loads.val < 2 ^ 127 := by have := hs.loads; omega
  refine called_det St hc hs hq hm (fun O => ready_short K O s m hm ⟨hs.ok.1, hs.ok.2.1⟩ l1) fun F o h => zero_sim ?_
  split at h
  · obtain ⟨key, ck, e, h1, h2⟩ := h
    have v : r ∈ cl.valid.map Prod.fst := (hr.valid r).1 ‹_›
    have cr : ∀ y ∈ ck, S.cref y = r := by
      obtain ⟨a, b, -, rfl, rfl⟩ := pair_of hm
      obtain ⟨_, -, o', e', -, x⟩ := WP.spec_imp_exists (Cl.stored (blend pub H F) a.deref b.deref)
      rw [bs_deref, bs_deref] at e'
      have : (0, ck) ∈ (PMF.pure (0, o')).support := by rw [← e', e]; simp
      obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 this)
      simpa only [bs_deref] using x
    rw [Cl.stored'] at e
    refine coin_left ((congrArg (eval H) (if_neg (not_not.2 v))).trans (ev_bind e rfl))
      (ret_sim h2 (by simp) rfl fun t x => hr.loaded h1 x rfl rfl fun y => ⟨.inl, fun h => h.elim id fun h => ?_⟩)
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact cr c hc ▸ v
  · have v : r ∉ cl.valid.map Prod.fst := fun x => ‹¬ _› ((hr.valid r).2 x)
    exact coin_left (congrArg (eval H) (if_pos v))
      (ret_sim h nofun rfl fun t x => hr.loaded .none x rfl rfl (by simp))

theorem answers_start {i t} : Answers K H (.pw (.cli (.start i t ()))) := by
  intro c s m k cl hc hs hq hm hr
  have l2 : s.starts.val < 2 ^ 127 := by have := hs.starts; omega
  have kr := hr.keys i hq.1
  generalize e : lookB s.keys (num i) = o at kr
  generalize e' : cl.keys[i]?.join = o' at kr
  cases kr with
  | none =>
    refine called_det St hc hs hq hm (fun O => ready_start_none O s m hm l2 e) fun F o h => zero_sim ?_
    refine coin_left (a := (([], none), { cl with sessions := cl.sessions ++ [none] })) ?_
      (ret_sim h nofun rfl fun t x => hr.bumped x rfl rfl rfl)
    rcases not_some e' with x | x <;> simp only [pwClient, clients, x] <;> rfl
  | @some key ck hk =>
    let G : ℕ × Option (Bytes × X.St) → (List ℕ × Option Bytes) × Spec X := fun r =>
      (([r.1], r.2.map Prod.fst), s.pw.map bv, { cl with sessions := cl.sessions ++ [r.2.map fun o =>
        ((S.cref ck, t, List.replicate S.nOut (List.replicate ((s.pw.map bv).elim 0 List.length) 0)), o.2)] })
    have ev : Eqv (mute H (.pw (.cli (.start i t ()))) (s.pw.map bv, cl)) (coin (((X.start ck t
        (List.replicate S.nOut ((s.pw.map bv).elim 0 List.length))).eval H).map G)) := by
      simp only [mute, pwClient, clients, is_some e', eval_bind]
      refine (map_coin _ _).trans fun _ g u => congrArg (fun p => (coin p).run g u) ?_
      simp only [ClientSim.mute, List.map_replicate, List.length_replicate, PMF.map_bind, eval_pure, PMF.pure_map]
      exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_map ..)
    refine called_det St hc hs hq hm (fun O => ready_start K O s m hm l2 e hk) ?_
    rintro F o h
    dsimp only at h
    erw [Cl.start, Cl.att] at h
    refine Sim.congr ev (.refl _) ?_
    rcases h with ⟨a, h⟩ | ⟨tw, x, h, a, rfl⟩ <;> rw [a]
    · rw [PMF.pure_map]
      exact zero_sim (Sim.congr (Eqv.coin_pure _) (.refl _)
        (ret_sim h (by simp) rfl fun t x => hr.bumped x rfl rfl rfl))
    · refine Sim.congr (.refl _) (nxt_draw _ _) ?_
      have := tries_sim (H := H) St Cl hc hs hm hq.2 h e hk (q := .pw (.cli (.start i t ()))) (G := G)
        (fun o k h => ret_sim h (by simp) rfl fun t x => hr.bumped x rfl rfl rfl)
        (fun a req d st o k ha hd h => ret_sim h (by simp; omega) rfl fun t x => hr.opened x hd rfl rfl rfl)
        31 0#u32 (k + 32) rfl (by omega)
      simp only [starts, Nat.cast_one, one_mul]
      simp only [show (0#u32 : U32).val = 0 from rfl, zero_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at this
      exact this.mono (fun _ _ h => h) (by norm_num)

theorem answers_finish {j r} : Answers K H (.pw (.cli (.finish j r))) := by
  intro c s m k cl hc hs hq hm hr
  have wf : Wf K (c + 1) (.Called s 18#u8 m) := ⟨hs, by omega, .inl ⟨_, hq, by rw [hm]; rfl⟩⟩
  have kr := hr.sessions j hq.1
  generalize e : lookB s.sessions (num j) = o at kr
  generalize e' : cl.sessions[j]?.join = o' at kr
  obtain ⟨p, pl, hp⟩ := Cl.pick
  have any : ∀ O, @dummy.pick (Hasher.oracle O) cx ⦃ _ => True ⦄ := fun O => by
    obtain ⟨p, -, hp⟩ := K.pick
    have := hp O O; rw [blend_self] at this
    exact WP.spec_mono this fun _ _ => trivial
  have lim : ¬ (⊤ : ℕ∞) ≤ cl.rejected := by simp
  cases kr with
  | none =>
    refine called_det St hc hs hq hm (fun O => ready_finish O s m hm (any O)) fun F o h => zero_sim ?_
    rw [e] at h
    refine coin_left (a := (([], none), cl)) ?_ (ret_sim h nofun rfl fun t x => x ▸ hr)
    rcases not_some e' with x | x <;> simp only [pwClient, clients, x, eval_map] <;>
      exact PMF.pure_map ..
  | @some d b hd =>
    obtain ⟨a, st⟩ := b
    let G : Bool → (List ℕ × Option (List Bytes)) × Spec X := fun v =>
      (([0], if v then some [] else none), s.pw.map bv, { cl with
        sessions := cl.sessions.set j (some (a, K.spent))
        accepted := cl.accepted ++ if v then [⟨a.1, a.2.1, a.2.2, []⟩] else []
        rejected := cl.rejected + if v then 0 else 1 })
    have ev : ∀ l : PMF Bool, ((X.finish st r).eval H).map (fun o => (o.1.1, o.1.2.isSome, o.2)) =
        l.map (fun v => (0, v, K.spent)) →
        Eqv (mute H (.pw (.cli (.finish j r))) (s.pw.map bv, cl)) (G <$> coin l) := fun l hl => by
      simp only [mute, pwClient, clients, is_some e', if_neg lim]
      refine (map_coin _ _).trans (.trans (fun _ g u => congrArg (fun p => (coin p).run g u) ?_) (map_coin _ _).symm)
      have := congrArg (PMF.map fun o : ℕ × Bool × X.St => ((([o.1], if o.2.1 then some [] else none),
        s.pw.map bv, { cl with
          sessions := cl.sessions.set j (some (a, o.2.2))
          accepted := cl.accepted ++ if o.2.1 then [⟨a.1, a.2.1, a.2.2, []⟩] else []
          rejected := cl.rejected + if o.2.1 then 0 else 1 }) : (List ℕ × Option (List Bytes)) × Spec X)) hl
      rw [PMF.map_comp, PMF.map_comp] at this
      refine Eq.trans ?_ this
      simp only [ClientSim.mute, eval_map, eval_bind, PMF.map_bind, PMF.bind_map, eval_pure, PMF.pure_map]
      refine congrArg (PMF.bind _) (funext ?_)
      rintro ⟨⟨l, _ | d⟩, st⟩ <;> simp [PMF.pure_map]
    cases d with
    | none =>
      obtain rfl : st = K.spent := hd
      refine called_det St hc hs hq hm (fun O => ready_finish O s m hm (any O)) fun F o h => zero_sim ?_
      rw [e] at h
      refine Sim.congr (ev (PMF.pure false) (by erw [K.finish_spent, PMF.pure_map, PMF.pure_map]; rfl)) (.refl _) ?_
      exact coin_sim (PMF.pure_map ..) (ret_sim h (by simp) rfl fun t x =>
        hr.spent hq.1 (is_some e') (.inr ⟨x, e⟩) rfl rfl rfl)
    | some d =>
      refine Sim.congr (ev (K.sel.map fun x => K.ver H st x r) (by
        rw [K.finish H d st r hd, PMF.map_comp]; rfl)) (.refl _) ?_
      refine zero_sim (Sim.congr (coin_bind_sim (l := K.sel) (k := fun x => PMF.pure (G (K.ver H st x r)))
        (PMF.map_comp ..)) (.refl _) ((routed_sim St hc wf rfl
        (fun O _ _ => WP.spec_mono (ready_finish O s m hm (any O)) fun _ _ => trivial) (δ := 0) (δ' := 0)
        (Close.of_eq pl.symm) (Φ := fun x o => ∃ src, K.Src src x ∧ o = (.Picked s m src, .Draw 0#usize true))
        (fun F _ _ => WP.spec_mono (ready_finish _ s m hm (hp H F)) fun o h => by
          rw [e] at h; obtain ⟨src, ⟨x, h1, h2⟩, h3⟩ := h; exact ⟨x, h1, src, h2, h3⟩) ?_).mono
        (fun _ _ h => h) (by simp)))
      rintro x _ ⟨src, hx, rfl⟩
      refine Sim.congr (Eqv.coin_pure _) (nxt_draw _ _) (det_sim St (s := .Picked s m src) hc
        ⟨hs.mono (Nat.le_succ c), pair_msg hm hq.2, x, hx⟩ rfl
        (fun O _ _ => picked_spec O s m hm hs.ok.2.2 src (Φ := (· = K.ver O st x r))
          (fun h => by rw [e] at h; cases h) fun d' resp e1 e2 => by
            rw [e] at e1; cases e1; exact e2 ▸ K.accepts O d st src x resp hd hx) ?_)
      rintro F o ⟨_, rfl, h⟩
      rw [Cl.ver] at h
      exact ret_sim h (by simp) rfl fun t y => hr.spent hq.1 (is_some e') (.inl y) rfl rfl rfl

omit Cl in
theorem answers_set {x} : Answers K H (.set x) := by
  intro c s m k cl hc hs hq hm hr
  refine called_det St hc hs hq hm (fun O => ready_set O s m hm) fun F o h => zero_sim (ret_sim h nofun rfl ?_)
  rintro _ ⟨v, rfl, rfl⟩
  exact { hr with pw := by dsimp only; cases s.pw <;> rfl }

theorem answers (q) : Answers K H q := by
  rcases q with (g | _ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨i, t, _⟩ | ⟨j, r⟩) | x
  exacts [answers_srv St, answers_end St, answers_steal St, answers_watch St, answers_open St,
    answers_full St Cl, answers_short St Cl, answers_start St Cl, answers_finish St Cl, answers_set St]

theorem call_sim {c s q f} (hc : c + 1 < 2 ^ 127) (hs : HeldWf K c s) (hq : Small q) (hr : Rep K s f) :
    Sim Good (fun o o' => Match K q o o' ∧ Idle K (c + 1) o') (starts q * (32 * ε)) (mute H q f)
      (fix H (goV cx Env.fuel (.Ready s) false (toldMsg q))) := by
  refine sim_post ?_ (call_bound (w := fun _ => 0) (u := 0) (v₀ := 0) (v₁ := 0) (ps := 0) (by simp) St (by simp)
    hc hs hq (by simp))
  obtain ⟨pw, cl⟩ := f
  obtain rfl : s.pw.map bv = pw := hr.pw
  rw [show Env.fuel = 2 ^ 64 - 34 + 33 + 1 by norm_num [Env.fuel]]
  generalize 2 ^ 64 - 34 = k
  obtain ⟨m, e, go⟩ := plain_go (cx := cx) (H := H) (s := .Ready s) rfl (op := (toldMsg q).1) (k := k + 33)
    (short_told hq) (o := fun m => (.Called s (toldMsg q).1 m, .Draw 0#usize true)) fun _ _ _ => rfl
  exact Sim.congr (.refl _) (go.trans (nxt_draw _ _)) (answers St Cl q c s m k cl hc hs hq e hr)

omit St Cl in
theorem two_pub (b : Bytes) (h : pub b) (hb : b.length < 2 ^ 30) :
    wTwo (G := Srv) two (.inl (.inr b)) ≤ 0 + 0 * b.length := by
  have : b.length < 2 ^ 31 := by omega
  simp only [pub, this, decide_true, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [wTwo, h.2]

omit St Cl in
theorem toll_zero (q) : toll n 0 0 0 q = 0 := by
  unfold toll rest; split <;> simp [rt]

/-- **The layer against the handler.** -/
theorem run_sim {α} {B : timed.Adv Told Told.Ans α} {a m : ℕ} (ha : Calls B starts a) (hm : m < 2 ^ 126)
    (hn : Calls B (fun _ => 1) m) (hl : Calls B big 0) :
    Sim GoodAbove (fun _ _ => True) (a * (32 * ε)) (B.sim (muteAll (X := X) H) (none, {}))
      (fixP two H ((victimLayer cx α).run (fun _ => some <$> B) ())) := by
  let Φ : ℕ → Spec X → Option victim.VictimPhase → Prop := fun k f o =>
    k ≤ m ∧ ∃ s, o = some (.Ready s) ∧ HeldWf K (m - k) s ∧ Rep K s f
  have main := Sim.sim (good := GoodAbove) (k := muteAll (X := X) H)
    (k' := fun q s => fixP two H ((env cx).serve (victimProgram cx) toldCodec q s)) (ε := 32 * ε) Φ
    (by rintro k k' _ _ e ⟨x, s, rfl, y, z⟩; exact ⟨by omega, s, rfl, y.mono (by omega), z⟩) ?_ ha hn hl
    (s := (none, {})) (s' := some (.Ready ⟨none, .Empty, 0#u128, .Empty, .Empty, 0#u128⟩))
    ⟨le_rfl, _, rfl, wf_empty, rfl, rfl, fun _ _ => .none, fun r => ⟨fun x => (by cases (show lookB (.Empty : trie.Trie Bool) r = none from rfl) ▸ x), nofun⟩, rfl,
      fun _ _ => .none⟩
  · rw [Layer.run, Env.andThen, fixP_bind, show Env.fuel = 2 ^ 64 - 1 + 1 by norm_num [Env.fuel]]
    refine ((silent ((plain_bound (cx := cx) (u := 0) (by simp [wAny]) (s := .Fresh) rfl (m := []) ⟨by simp, by simp⟩
      (c := 0) (post := (· = some (.Ready ⟨none, .Empty, 0#u128, .Empty, .Empty, 0#u128⟩, [])))
      (fun _ _ _ => rfl) fun _ _ => ⟨le_rfl, fun _ => rfl⟩).mono (by simp) fun _ h => h) ()).bind0
      (k := fun _ => B.sim (muteAll (X := X) H) (none, {})) ?_ :)
    rintro _ _ rfl
    simp only [Option.elim, fixP_bind]
    erw [sim_map, map_eq_pure_bind, fixP_bind, bind_assoc, fixP_sim]
    rw [← bind_pure (B.sim _ _), ← add_zero ((a : ℝ≥0∞) * _)]
    refine main.bind ?_
    rintro ⟨x, f⟩ ⟨_, _⟩ ⟨rfl, -, s, rfl, y, -⟩
    have fin := finish_bound (w := wAny two) (u := 0) (v₀ := 0) (v₁ := 0) (by simp [wAny]) St two_pub
      (by omega) y (α := α)
    rw [toll_zero] at fin
    exact silent (P := fun _ => True) (fin.map _ fun _ _ => trivial) _
  · rintro ((k | b) | q) j f _ hq ⟨x, s, rfl, y, z⟩
    · exact Sim.pure ⟨rfl, by simpa using x, s, rfl, by simpa using y, z⟩ _
    · refine (Sim.bind0 (Sim.refl _ (str two H b)) ?_).mono (fun _ _ h => h) zero_le |>
        Sim.congr (.refl _) fun _ _ _ => by simp only [Env.serve, toldCodec, if_true]; rfl
      rintro r _ rfl; exact Sim.pure ⟨rfl, by simpa using x, s, rfl, by simpa using y, z⟩
    · have x : 1 + j ≤ m := x
      have sq : Small q := by by_contra e; simp [big, e] at hq
      have c := call_bound (w := wTwo two) (u := 0) (v₀ := 0) (v₁ := 0) (ps := 0) (by simp [wTwo]) St two_pub
        (by omega) y sq fun _ _ _ _ => le_rfl
      rw [toll_zero] at c
      refine (fixP_eq (c.cost.map _)).symm ▸ sim_liftR (fix_map _ _ ▸ Sim.map_right
        ((call_sim St Cl (by omega) y sq z).mono ?_ le_rfl))
      rintro o _ ⟨⟨t, r, rfl, e1, e2⟩, _, _, ⟨⟩, e3⟩
      exact ⟨e1.symm, by omega, t, rfl, e3.mono (show m - (1 + j) + 1 ≤ _ by omega), e2⟩

end Sylvanite.Impl.Victim

namespace Sylvanite.Final.Setting
open Model Scheme Cost Impl Victim
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} (h : T.Short)
  {cx ε n} (K : ClientCode cx T.strS T.strL T.strX T.strE ε) (St : Steps K n)
include h St

/-- **Password guessing.** `B` is the guesser with a program that draws the password. -/
theorem victim_law (g p u) {A : timed.Adv Pw (Pw.Ans ℕ) Bytes} {B : timed.Adv Told Told.Ans Bytes}
    (e : Alike B (drawn A)) {a m : ℕ} (ha : Calls B starts a) (hm : m < 2 ^ 126) (hn : Calls B (fun _ => 1) m)
    (hl : Calls B big 0) :
    T.sch.fresh.omuAdv (T.sch.forger T.lst T.sim (echo T.W T.Good) u
      (rewrite (asString T.W) (pwPrf T.sim g p (typedAdv T.β.lower (untimed A))))) ≤
    T.strS.fresh.omuAdv (T.strS.forger T.strL T.strX T.strE u
      ((victimLayer cx Bytes).run (fun _ => some <$> B) ())) + a * (32 * ε) := by
  refine cross h (Ψ := fun _ _ => True) (fun H τ o I hI t ht => ?_) u
  have x := typed_mute T H GoodAbove g p (untimed A) τ o I hI t ht
  have y := run_sim (H := H) St (T.victim_closed K) ha hm hn hl τ o I hI t ht
  have k : ∀ D : timed.Adv Told Told.Ans Bytes, (D.sim (muteAll (X := T.strX) H) (none, {})).run o t =
      ((untimed D).run (fun q => match q with
        | .inl (.inl z) => z.elim
        | .inl (.inr b) => Comp.compose (muteAll (X := T.strX) H) o (.inl (.inr b))
        | .inr q => Comp.compose (muteAll (X := T.strX) H) o (.inr q)) ((none, {}), t)).map
        fun o => ((o.1, o.2.1), o.2.2) := fun D => by
    rw [Comp.run_sim, untimed, Comp.run_subst]
    congr 2; funext q s
    rcases q with (z | b) | q
    · exact PMF.pure_map ..
    · exact (Comp.run_ask ..).symm
    · exact (Comp.run_ask ..).symm
  have d : untimed (drawn (timedOf (untimed A))) = untimed (drawn A) := by
    simp only [untimed, drawn, timedOf, Comp.subst_subst]
    congr 1; funext q
    rcases q with (z | b) | q
    exacts [rfl, rfl, by cases q <;> rfl]
  rw [k, d, ← e, ← k] at x
  simpa using (x.trans y).mono (Ψ := fun o o' => True ∧ o.2 = o'.2 ∧ I o.2)
    (by rintro _ _ ⟨_, ⟨-, a, b⟩, -, c, -⟩; exact ⟨trivial, a.trans c, b⟩) le_rfl

end Sylvanite.Final.Setting
