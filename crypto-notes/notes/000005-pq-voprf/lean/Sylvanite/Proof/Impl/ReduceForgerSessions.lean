import Sylvanite.Proof.Impl.ReduceForgerSessLoops
/-! The layer answers `session`, `start` and `finish` as the forger does, in the sense of `Answers`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger.Sess
open Final Cost Scheme Trie Table Privacy Model
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {c : ℕ} {s : forger.St} {u : U128}
  {whole : Bool} {m : RMsg} {H : Bytes → Block} {β : Type} {i : ℕ} {t : Bytes} {sh : Bool} {xs : List Bytes}
  {Ψ : β → Option (forger.ForgerPhase × List Bytes) → Prop} {made : List (Named ℕ)} {f : S.Forging X}

/-! ### The tables -/

theorem rep_given (h : Rep K made s f) (g) : Rep K made s { f with book := { f.book with given := g } } :=
  { h with }

theorem join_append {α} (l : List (Option α)) (j : ℕ) : (l ++ [none])[j]?.join = l[j]?.join := by
  rcases Nat.lt_trichotomy j l.length with h | rfl | h
  · rw [List.getElem?_append_left h]
  · simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]

theorem Skipped.rep {s'} (h : Rep K made s f) (x : Skipped whole s s') :
    Rep K made s' (if whole then f else { f with sessions := f.sessions ++ [none] }) := by
  obtain ⟨n, hn, rfl⟩ := x
  cases whole
  · exact { h with
      started := by simp [hn, h.started]
      sessions := fun j hj => by simpa only [Bool.false_eq_true, if_false, join_append] using h.sessions j hj }
  · exact { h with started := hn.trans h.started }

theorem Noted.rep {s' p r} (h : Rep K made s f) (hp : Fit p.1 p.2.1) (x : Noted s s' (tripleKey p) r) :
    Rep K made s' { f with replies := (p, r) :: f.replies, book := { f.book with seen := p :: f.book.seen } } := by
  obtain ⟨a, b, v, rfl, -, -, -, h1, h2, rfl⟩ := x
  refine { h with seen := fun q hq => ?_, replies := fun q hq => ?_ }
  · simp only [h1, tripleKey_inj hq hp, List.mem_cons, ← h.seen q hq]
    split <;> simp [*]
  · simp only [h2, tripleKey_inj hq hp, List.lookup_cons, ← h.replies q hq]
    by_cases e : q = p
    · simp [e]
    · simp [e, beq_false_of_ne e]

theorem Stored.start {s' d st} (h : Rep K made s f) (hs : s.cl.started.val < 2 ^ 128) (hd : K.Dm d st)
    (x : Stored s s' (num s.cl.started.val) (some d) 1) :
    Rep K made s' { f with sessions := f.sessions ++ [some st] } := by
  obtain ⟨n, tb, hn, -, h1, rfl⟩ := x
  refine { h with started := by simp [hn, h.started], sessions := fun j hj => ?_ }
  have := h.sessions j hj
  dsimp only
  rw [h1]
  by_cases e : j = f.sessions.length
  · rw [if_pos (by rw [e, h.started]), e]; simpa using hd
  · rw [if_neg fun x => e ((num_inj hj hs x).trans h.started)]
    rcases Nat.lt_or_gt_of_ne e with l | l
    · rwa [List.getElem?_append_left l]
    · rwa [List.getElem?_eq_none (by simp; omega), ← List.getElem?_eq_none l.le]

theorem Stored.finish {s' j st} (h : Rep K made s f) (hj : j < 2 ^ 128) (hs : f.sessions[j]? = some (some st))
    (x : Stored s s' (num j) none 0) :
    Rep K made s' { f with sessions := f.sessions.set j (some K.spent) } := by
  obtain ⟨n, tb, hn, -, h1, rfl⟩ := x
  have l := (List.getElem?_eq_some_iff.1 hs).1
  refine { h with started := by simp [hn, h.started], sessions := fun j' hj' => ?_ }
  have := h.sessions j' hj'
  dsimp only
  rw [h1]
  by_cases e : j' = j
  · rw [if_pos (by rw [e]), e]; simp [l]
  · rwa [if_neg fun x => e (num_inj hj' hj x), List.getElem?_set_ne (Ne.symm e)]

/-! ### The calls -/

variable (K made) in
/-- The call `q` ends with the same answer, in related states. -/
def Over (q : Srv) (c : ℕ) (a : q.Ans ℕ × S.Forging X) (o : Option (forger.ForgerPhase × List Bytes)) : Prop :=
  ∃ s' ms, o = some (.Ready s', ms) ∧ (Reply.dec ms).to q = a.1 ∧ StWf K (c + grows q) s' ∧ Rep K made s' a.2

variable (K made) in
abbrev After (q : Srv) (f : S.Forging X) (c : ℕ) (a : q.Ans ℕ × S.Forging X) :=
  Over K made q c (a.1, { a.2 with book := S.note f.book q a.1 })

theorem over_of {q a s' ms} {r : Reply} (e : ms = r.enc) (hl : ∀ x ∈ r.leak, x < 256) (ha : r.to q = a.1)
    (h : StWf K (c + grows q) s') (rep : Rep K made s' a.2) : Over K made q c a (some (.Ready s', ms)) :=
  ⟨s', ms, rfl, by rw [e, Reply.dec_enc _ hl, ha], h, rep⟩

theorem short_of {q : Srv} (h : Small (.inr q)) : Cost.Short (srvMsg q).2 :=
  ⟨h.1.trans (by norm_num), fun b hb => (h.2.1 b hb).trans (by norm_num)⟩

/-- `Answers` follows once the layer simulates the forger's call from every well-formed state. -/
theorem answers_of {q : Srv} (h : ∀ H made f c s m, Small (.inr q) → c < 2 ^ 111 → StWf K c s → Rep K made s f →
      s.forgery = none → toMsg (srvMsg q).2 = some m → ofMsg m = (srvMsg q).2 →
      Sim Good (After K made q f c) (wBlind q * ε)
        (fix H (S.forgeCall (M := timed) L X E made q f)) (go cx u H Env.fuel (.Ready s) false (srvMsg q) [])) :
    Answers K u (.inr q) := by
  rintro H made n f _ hq ⟨s, c, rfl, h1, h2, h3⟩ hf
  obtain ⟨m, hm, em⟩ := toMsg_some (short_of hq)
  have hs : s.forgery = none := by
    have := h3.forgery; rw [hf] at this
    generalize s.forgery = x at this; cases this; rfl
  simp only [Sum.elim_inr] at h2
  simp only [Env.answer, fix_map]
  refine Sim.map ((h H made f c s m hq (by omega) h1 h3 hs hm em).mono ?_ le_rfl)
  rintro a _ ⟨s', ms, rfl, e, w, r⟩
  exact ⟨e.symm, s', c + grows q, rfl, w, by omega, r⟩

variable (hF : Few K u) {d₀ : ℕ} (hR : (forgerProgram cx u).Routes notCoins d₀)

theorem fuel_eq : Env.fuel = 2 ^ 64 - 1 + 1 := by norm_num [Env.fuel]

theorem eqv_hon {G RG α β} (p : Comp Bytes (fun _ => Block) α) (g : α → β) :
    Eqv (fix H (g <$> alone (hon p) : timed.Adv G RG β)) (Comp.coin ((p.eval H).bind fun a => PMF.pure (g a))) :=
  fix_map (H := H) (alone (hon p) : timed.Adv G RG α) g ▸ ((fix_hon p).map g).trans fun _ _ _ => by
    simp [PMF.map, Function.comp_def]

theorem finish_bind {d st} (hd : K.Dm d st) (resp) (g : ℕ → Bool → X.St → PMF β) :
    (((X.finish st resp).eval H).bind fun o => g o.1.1 o.1.2.isSome o.2) =
      K.sel.bind fun x => g 0 (K.ver H st x resp) K.spent := by
  have := congrArg (PMF.bind · fun o => g o.1 o.2.1 o.2.2) (K.finish H d st resp hd)
  simpa only [PMF.bind_map, Function.comp_def] using this

include hF hR in
theorem answers_finish (j r) : Answers K u (.inr (.finish j r)) := by
  refine answers_of fun H made f c s m hq hc h rep hf hm em => ?_
  have hi : IsCall 10#u8 m := ⟨.inr (.finish j r), hq, by rw [em]; rfl⟩
  have hj : j < 2 ^ 128 := hq.2.2
  have h' := h
  have hs := rep.sessions j hj
  obtain ⟨w₀, hw₀⟩ := nil_words
  have key : ∀ p : PMF ((List ℕ × Bool) × S.Forging X), (∀ o, (match lookB s.cl.sessions (num j) with
      | none => ∃ a, o = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc {}
      | some none => ∃ a, o = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc { leak := [0] }
      | some (some _) => o = (.Opening s m, .Draw 0#usize true)) →
      Like (After K made (.finish j r) f c) 0 p (nxt cx u H (2 ^ 64 - 1) o)) →
      Like (After K made (.finish j r) f c) 0 p (go cx u H Env.fuel (.Ready s) false (10#u8, [num j, r]) []) :=
    fun p hp => fuel_eq ▸ step_to hF hc (keeps_finish hf) h hm hw₀ (.inl hi)
      (step_finish H hf w₀ ▸ on_finish_spec em) hp
  simp only [wBlind, Nat.cast_zero, zero_mul, forgeCall]
  rcases e : f.sessions[j]? with _ | _ | st <;> rw [e] at hs <;>
    generalize ex : lookB s.cl.sessions (num j) = x at hs key
  · cases hs
    exact Sim.congr (Eqv.coin_pure _).symm (.refl _) (key (PMF.pure (([], false), f)) (by
      rintro _ ⟨a, rfl, ea⟩; exact Like.pure (over_of ea (by simp) rfl h' rep)))
  · cases hs
    exact Sim.congr (Eqv.coin_pure _).symm (.refl _) (key (PMF.pure (([], false), f)) (by
      rintro _ ⟨a, rfl, ea⟩; exact Like.pure (over_of ea (by simp) rfl h' rep)))
  refine Sim.congr (eqv_hon _ _) (.refl _) (key _ ?_)
  obtain ⟨x, rfl, hd⟩ : ∃ y, x = some y ∧ y.elim (st = K.spent) (K.Dm · st) := by
    cases hs with | some h => exact ⟨_, rfl, h⟩
  rcases x with _ | d
  · rintro _ ⟨a, rfl, ea⟩
    obtain rfl : st = K.spent := hd
    rw [K.finish_spent, PMF.pure_bind]
    refine Like.pure (over_of ea (by simp) rfl h' ?_)
    have : f.sessions.set j (some K.spent) = f.sessions := by
      obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 e
      rw [← e, List.set_getElem_self]
    simp only [this]; exact rep
  · rintro _ rfl
    rw [finish_bind (K := K) (d := d) hd r fun l b st' =>
      PMF.pure (([l], b), ({ f with sessions := f.sessions.set j (some st') } : S.Forging X))]
    obtain ⟨n, hn⟩ : ∃ n, 2 ^ 64 - 1 = n + 1 + 1 := ⟨2 ^ 64 - 3, by norm_num⟩
    rw [hn]
    refine Sim.congr (.refl _) (nxt_routed _ _) (pick_like hF hR hc keeps_opening ⟨h, hi⟩
      (fun _ _ => trivial) (fun _ _ _ => rfl) fun src x hx => ?_)
    refine step_nil hF hc keeps_finishing ⟨h, hi, x, hx⟩ (fun _ _ => trivial)
      (fun _ _ => finishing_spec H h hc em hx (st := st) fun d' hd' => by cases ex.symm.trans hd'; exact hd) ?_
    rintro _ ⟨s', a, b, rfl, g, ea, hb⟩
    exact Like.pure (over_of ea (by simp) (by rw [← hb d ex]; rfl) (wf_mono (g.wf h (by simp)) (by simp))
      (g.finish rep hj e))

include hF hR in
theorem request_like (hc : c < 2 ^ 111) (h : StWf K c s) (hf : s.forgery = none)
    (hi : IsCall (sessionOp whole) m) (hm : IsSess whole m i t sh xs) {ms} (em : toMsg ms = some m)
    {k₁ k₂} (hk : lookB s.keys.live (num i) = some (k₁, k₂))
    {G : (List ℕ × Option (Bytes × X.St × Bytes)) × S.Forging X → PMF β}
    (fail : ∀ l r n, (∀ x ∈ l, x < 256) → Ends whole s l r → Like Ψ 0 (G ((l, none), f)) (nxt cx u H n r))
    (ok : ∀ key ck (a : U32) req d st resp n, (S.validate (bv k₁) (some (bv k₂))).eval H = PMF.pure (0, some ck) →
      K.Key key ck → m.length ≤ 1027 → a.val ≤ 32 → req.length < 2 ^ 24 → K.Dm d st →
      (E.reply st).eval H = PMF.pure resp → 2000 ≤ n →
      Like Ψ 0 (G (([0, a.val], some (bv req, st, resp)),
        { f with replies := ((i, t, S.reqId (bv req)), resp) :: f.replies }))
        (go cx u H n (.Made s m whole key a req d) false (0#u8, []) [])) :
    Like Ψ ((32 : ℕ) * ε) (((S.forgeRequest X E i t (xs.map List.length) (bv k₁, bv k₂) f).eval H).bind G)
      (go cx u H Env.fuel (.Ready s) false (sessionOp whole, ms) []) := by
  obtain ⟨w₀, hw₀⟩ := nil_words
  rw [fuel_eq]
  refine step_to hF hc (keeps_request hf) h em hw₀ (.inl hi)
    (step_request H hf w₀ ▸ on_request_spec H h hc hm) fun o ho => ?_
  rw [hk] at ho
  obtain ⟨x, hv, ho⟩ := ho
  simp only [forgeRequest, Comp.eval_bind, hv, PMF.pure_bind]
  rcases x with _ | ck
  · exact (Sim.congr (by simpa using Eqv.refl _) (.refl _) (fail _ o _ (by simp) ho)).mono (fun _ _ h => h) (by simp)
  rcases ho with ⟨hs, ho⟩ | ⟨key, tw, g, rfl, h1, h2, h3, hs⟩
  · exact (Sim.congr (by simpa [hs] using Eqv.refl _) (.refl _) (fail _ o _ (by simp) ho)).mono
      (fun _ _ h => h) (by simp)
  simp only [Comp.eval_bind, hs, PMF.bind_bind]
  refine Sim.congr (.refl _) (nxt_routed _ _) ?_
  have := tries_like hF hR hc (Ψ := Ψ) (N := 2000) h hi hm h3 h1 h2 (G := fun r => (Comp.eval H (match r.2 with
      | some (req, st) => do
        let resp ← E.reply st
        pure (([0, r.1], some (req, st, resp)), { f with replies := ((i, t, S.reqId req), resp) :: f.replies })
      | _ => pure (([0, r.1], none), f))).bind G)
    (fun r n hr => by simpa using fail _ r n (by simp) hr)
    (fun a req d st n a1 a2 a3 a4 => by
      obtain ⟨v, -, e, -⟩ := WP.spec_imp_exists (K.answer H d st a3)
      simpa [e] using ok key ck a req d st _ n hv h1 h3 a1 a2 a3 e a4) 31 0#u32 (2 ^ 64 - 1) rfl (by norm_num)
  refine Sim.congr ?_ (.refl _) this
  refine (congrArg (fun k => Comp.coin (PMF.bind _ k)) (funext ?_)) ▸ Eqv.refl _
  rintro ⟨a, _ | ⟨req, st⟩⟩ <;> simp

theorem live_cases (rep : Rep K made s f) (hi : i < 2 ^ 128) :
    (lookB s.keys.live (num i) = none ∧ f.live.getD i none = none) ∨
      ∃ k₁ k₂, lookB s.keys.live (num i) = some (k₁, k₂) ∧ f.live.getD i none = some (bv k₁, bv k₂) := by
  have := rep.live i hi
  rcases e : lookB s.keys.live (num i) with _ | ⟨a, b⟩ <;> rw [e] at this
  exacts [.inl ⟨rfl, this.symm⟩, .inr ⟨a, b, rfl, this.symm⟩]

include hF in
theorem dead_like (hc : c < 2 ^ 111) (h : StWf K c s) (hf : s.forgery = none)
    (hi : IsCall (sessionOp whole) m) (hm : IsSess whole m i t sh xs) {ms} (em : toMsg ms = some m)
    (hk : lookB s.keys.live (num i) = none) {a : β}
    (fail : ∀ r n, Ends whole s [] r → Like Ψ 0 (PMF.pure a) (nxt cx u H n r)) (δ) :
    Sim Good Ψ δ (Pure.pure a) (go cx u H Env.fuel (.Ready s) false (sessionOp whole, ms) []) := by
  obtain ⟨w₀, hw₀⟩ := nil_words
  rw [fuel_eq]
  refine (Sim.congr (Eqv.coin_pure a).symm (.refl _) (step_to hF hc (keeps_request hf) h em hw₀ (.inl hi)
    (step_request H hf w₀ ▸ on_request_spec H h hc hm) fun o ho => ?_)).mono (fun _ _ h => h) zero_le
  rw [hk] at ho
  exact fail o _ ho

include hF hR in
theorem answers_start (i t xs) : Answers K u (.inr (.start i t xs)) := by
  refine answers_of fun H made f c s m hq hc h rep hf hm em => ?_
  have hi : IsCall (sessionOp false) m := ⟨.inr (.start i t xs), hq, by rw [em]; rfl⟩
  have hs : IsSess false m i t false xs := ⟨em, hq.2.2, hq.2.1 t (by simp [srvMsg]),
    fun x hx => hq.2.1 x (by simp [srvMsg, hx])⟩
  have fail : ∀ l r n, (∀ x ∈ l, x < 256) → Ends false s l r → Like (After K made (.start i t xs) f c) 0
      (PMF.pure ((l, none), { f with sessions := f.sessions ++ [none] })) (nxt cx u H n r) := by
    rintro l _ n hl ⟨s', a, rfl, x, e⟩
    exact Like.pure (over_of e hl rfl (x.wf h) (x.rep rep))
  simp only [forgeCall, onLive]
  rcases live_cases rep hs.num with ⟨e, e'⟩ | ⟨k₁, k₂, e, e'⟩ <;> rw [e']
  · exact dead_like hF hc h hf hi hs hm e (fun r n => fail _ r n (by simp)) _
  refine Sim.congr (eqv_hon _ _) (.refl _) (request_like hF hR hc h hf hi hs hm e fail ?_)
  intro key ck a req d st resp n hv hk hl ha hr hd er hn
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine step_nil hF hc keeps_made ⟨h, hi, hl, ⟨_, hk⟩, ha, hr, _, hd⟩ (fun _ _ => trivial)
    (fun _ _ => blinded_spec H h hc hs hk a ha req hr hd) ?_
  rintro _ ⟨resp', s₁, er', -, nt, s₂, ans, rfl, g, ea⟩
  obtain rfl : resp = resp' := by simpa using congrArg PMF.support (er.symm.trans er')
  have e0 : s₁.cl.started = s.cl.started := by obtain ⟨_, _, _, -, -, -, -, -, -, rfl⟩ := nt; rfl
  have := h.started
  exact Like.pure (over_of ea (by simp; omega) rfl (g.wf (nt.wf h) (by rintro _ ⟨⟩; exact ⟨_, hd⟩))
    (Stored.start (nt.rep rep ⟨hs.num, hs.tag.trans (by norm_num)⟩) (by rw [e0]; omega) hd (e0 ▸ g)))

include hF hR in
theorem answers_session (i t xs sh) : Answers K u (.inr (.session i t xs sh)) := by
  refine answers_of fun H made f c s m hq hc h rep hf hm em => ?_
  have hi : IsCall (sessionOp true) m := ⟨.inr (.session i t xs sh), hq, by rw [em]; rfl⟩
  have hs : IsSess true m i t sh xs := ⟨em, hq.2.2, hq.2.1 t (by simp [srvMsg]),
    fun x hx => hq.2.1 x (by simp [srvMsg, hx])⟩
  have fail : ∀ l r n, (∀ x ∈ l, x < 256) → Ends true s l r → Like (After K made (.session i t xs sh) f c) 0
      (PMF.pure ((l, none, none, none), f)) (nxt cx u H n r) := by
    rintro l _ n hl ⟨s', a, rfl, x, e⟩
    exact Like.pure (over_of e hl rfl (x.wf h) (rep_given (x.rep rep) _))
  simp only [forgeCall, onLive]
  rcases live_cases rep hs.num with ⟨e, e'⟩ | ⟨k₁, k₂, e, e'⟩ <;> rw [e']
  · exact dead_like hF hc h hf hi hs hm e (fun r n => fail _ r n (by simp)) _
  refine Sim.congr (fix_hon _) (.refl _) ?_
  rw [Comp.eval_bind]
  refine request_like hF hR hc h hf hi hs hm e fail ?_
  intro key ck a req d st resp n hv hk hl ha hr hd er hn
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  refine step_nil hF hc keeps_made ⟨h, hi, hl, ⟨_, hk⟩, ha, hr, _, hd⟩ (fun _ _ => trivial)
    (fun _ _ => blinded_spec H h hc hs hk a ha req hr hd) ?_
  rintro o ⟨resp', s₁, er', lr, nt, b, hb, ans, ho⟩
  obtain rfl : resp = resp' := by simpa using congrArg PMF.support (er.symm.trans er')
  have h₁ := nt.wf h
  have h₁' := wf_mono h₁ (Nat.le_succ c)
  have r₁ := nt.rep rep ⟨hs.num, hs.tag.trans (by norm_num)⟩
  simp only [Comp.eval_bind, hb _ _ _ hv, PMF.pure_bind]
  cases b <;> obtain ⟨rfl, ea⟩ := ho
  · exact Like.pure (over_of ea (by simp; omega) rfl h₁' (rep_given r₁ _))
  have ok : ReplyOk (ofMsg ans) := by
    have lq : req.val.length < 2 ^ 24 := hr
    rw [ea]
    refine ⟨⟨by simp [Reply.enc], ?_⟩, by simp [Reply.enc], by simp [Reply.enc],
      by rw [size_enc]; simp [size]; omega⟩
    simp [Reply.enc]; omega
  let f₁ : S.Forging X := { f with replies := ((i, t, S.reqId (bv req)), resp) :: f.replies }
  let g : ℕ → Bool → X.St → PMF (Srv.Ans ℕ (.session i t xs sh) × S.Forging X) := fun l b _ =>
    if !(b && sh) then PMF.pure (([0, a.val] ++ [0, l], some (bv req), some resp, none), f₁) else
    (S.rands i t xs f.fn).map fun o => (([0, a.val] ++ [0, l], some (bv req), some resp, some o.1), { f₁ with fn := o.2 })
  have := finish_bind (H := H) hd resp g
  refine Sim.congr (d := Comp.coin (K.sel.bind fun x => g 0 (K.ver H st x resp) K.spent)) ?_ (nxt_routed _ _)
    (pick_like hF hR hc keeps_picking ⟨h₁, hi, hl, ok, ⟨_, rfl, ea⟩, _, hd⟩ (fun _ _ => trivial)
      (fun _ _ _ => rfl) fun src x hx => ?_)
  · rw [← this]
    simp only [if_true, Comp.eval_bind]
    refine (congrArg (fun k => Comp.coin (PMF.bind _ k)) (funext ?_)) ▸ Eqv.refl _
    rintro ⟨⟨l, y⟩, st'⟩
    simp only [g]
    split <;> simp [f₁]
  refine step_nil hF hc keeps_closing ⟨h₁, hi, hl, ok, ⟨_, rfl, ea⟩, ⟨_, hd⟩, x, hx⟩ (fun _ _ => trivial)
    (fun _ _ => closing_spec (s := s₁) H hs ea rfl hd hx) fun o ho => ?_
  simp only [Option.getD_some] at ho
  simp only [g]
  cases hv' : K.ver H st x resp && sh <;> simp only [hv', Bool.false_eq_true, if_false, if_true] at ho
  · subst ho
    exact Like.pure (over_of ea (by simp; omega) rfl h₁' (rep_given r₁ _))
  have hl' : m.length = 3 + xs.length := by
    refine (len_ofMsg m).symm.trans ?_; rw [hs.msg]; simp [sessMsg]; omega
  have := outs_like hF hc (H := H) hi hs hl ok ea rfl xs [] s₁ _ (alloc.vec.Vec.new _) 3#usize o n rfl rfl (by simp)
    (by simp) h₁ r₁ (by omega) (by
      cases xs
      · rw [if_neg (by simp [hl'])]; rw [if_neg (by simp)] at ho; exact ho
      · rw [if_pos (by simp [hl'])]; simpa using ho)
  refine Sim.congr (c := Comp.coin _) (d := _ <$> Comp.coin _) (fun _ _ _ => PMF.bind_map ..) (.refl _)
    (Sim.map_left (this.mono ?_ le_rfl))
  rintro y _ ⟨s', rfl, w, r⟩
  exact over_of rfl (by simp; omega) rfl (wf_mono w (Nat.le_succ c)) (rep_given r _)

end Sylvanite.Impl.Forger.Sess
