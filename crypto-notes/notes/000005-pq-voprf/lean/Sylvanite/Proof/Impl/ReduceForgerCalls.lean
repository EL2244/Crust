import Sylvanite.Proof.Impl.ReduceForgerCallsCode
/-! The forger's machine makes keys and answers key, corrupt, upkeep, eval, value and check as the forger does. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger.Calls
open Final Cost Scheme Trie Table Privacy Model
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {c : ℕ} {s : forger.St} {u : U128}

/-! ### The invariant -/

theorem isCall {op m} (h : IsCall op m) (h1 : op ≠ 1#u8) : ∃ q, Small (.inr q) ∧ srvMsg q = (op, ofMsg m) := by
  obtain ⟨b | q, hs, e⟩ := h
  · exact absurd (congrArg Prod.fst e).symm h1
  · exact ⟨q, hs, e⟩

/-- The call with a given opcode. -/
theorem op_cases (q : Srv) : match q with
    | .key _ => (srvMsg q).1.val = 2 | .corrupt _ => (srvMsg q).1.val = 3 | .upkeep _ => (srvMsg q).1.val = 4
    | .eval .. => (srvMsg q).1.val = 5 | .value .. => (srvMsg q).1.val = 6 | .check .. => (srvMsg q).1.val = 7
    | .session .. => (srvMsg q).1.val = 8 | .start .. => (srvMsg q).1.val = 9
    | .finish .. => (srvMsg q).1.val = 10 := by
  rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem call3 {op m} (h : IsCall op m) (ho : op = 5#u8 ∨ op = 6#u8) : ∃ i t x, ofMsg m = [num i, t, x] ∧
    i < 2 ^ 128 ∧ t.length < 2 ^ 30 ∧ x.length < 2 ^ 30 := by
  obtain ⟨q, hs, e⟩ := isCall h (by rcases ho with rfl | rfl <;> decide)
  have := op_cases q
  rw [e] at this
  rcases ho with rfl | rfl <;> cases q <;> simp at this <;>
    exact ⟨_, _, _, (congrArg Prod.snd e).symm, hs.2.2, hs.2.1 _ (by simp [srvMsg]), hs.2.1 _ (by simp [srvMsg])⟩

theorem call4 {m} (h : IsCall 7#u8 m) : ∃ i t x y, ofMsg m = [num i, t, x, y] ∧
    i < 2 ^ 128 ∧ t.length < 2 ^ 30 ∧ x.length < 2 ^ 30 := by
  obtain ⟨q, hs, e⟩ := isCall h (by decide)
  have := op_cases q
  rw [e] at this
  cases q <;> simp at this
  exact ⟨_, _, _, _, (congrArg Prod.snd e).symm, hs.2.2, hs.2.1 _ (by simp [srvMsg]), hs.2.1 _ (by simp [srvMsg])⟩

theorem small_size {m} (h : ReplyOk m) : size m ≤ 2 ^ 27 := h.2.2.2.trans (by norm_num)

theorem ready_next {op m s' a} (h : ReplyOk (ofMsg a)) (h1 : op ≠ 1#u8) (h2 : op ≠ 255#u8) :
    Next u op m (.Ready s) (.Ready s', .Return a) :=
  ⟨small_size h, fun e => absurd e h2, fun e => absurd e h1⟩

theorem keeps_relay (op) : Keeps K u (.Relay s) op := fun _ _ _ _ _ hw hi =>
  (WP.spec_ok _).2 ⟨hw, small_size hi, trivial⟩

theorem keeps_evaluated (m op) : Keeps K u (.Evaluated s m) op := fun c a _ _ hc hw hi => by
  obtain ⟨i, t, r, hm, h1, h2, h3⟩ := call3 hw.2 (.inl rfl)
  apply WP.spec_mono (evaluated_spec hw.1 (by omega) m hm h1 h2 h3 a hi)
  rintro _ ⟨s', a', rfl, w, ok, -⟩
  exact ⟨w, small_size ok, trivial⟩

theorem keeps_valued (m op) : Keeps K u (.Valued s m) op := fun c _ w _ _ hw hi => by
  obtain ⟨i, t, r, hm, h1, h2, h3⟩ := call3 hw.2 (.inr rfl)
  apply WP.spec_mono (valued_spec hw.1 m hm h1 h2 h3 w.deref (by rw [dval]; exact hi))
  rintro _ ⟨s', a', rfl, w, ok, -⟩
  exact ⟨w, small_size ok, trivial⟩

theorem keeps_tested (m op) : Keeps K u (.Tested s m) op := fun c _ w O _ hw hi => by
  obtain ⟨i, t, x, y, hm, h1, h2, h3⟩ := call4 hw.2
  apply WP.spec_mono (tested_spec O hw.1 m hm h1 h2 h3 w.deref (by rw [dval]; exact hi))
  rintro _ ⟨s', a', rfl, w, ok, -⟩
  exact ⟨w, small_size ok, trivial⟩

/-- On a ready state without a forgery, a step is `forger.call` on the opcode. -/
theorem ready_eq (hf : s.forgery = none) (O op m w) :
    @forger.step (Hasher.oracle O) cx u (.Ready s) op m w = @forger.call (Hasher.oracle O) cx s op m := by
  simp only [forger.step, forger.ready, hf]

theorem keeps_ready (hf : s.forgery = none) {op : U8} (h2 : 2 ≤ op.val) (h7 : op.val ≤ 7) :
    Keeps K u (.Ready s) op := fun c m w O hc hw hi => by
  have n1 : op ≠ 1#u8 := by rintro rfl; simp at h2
  have n2 : op ≠ 255#u8 := by rintro rfl; simp at h7
  have hi := hi.resolve_right n2
  obtain ⟨q, hs, e⟩ := isCall hi n1
  have w1 : StWf K (c + bump op (.Ready s)) s := stWf_mono hw (Nat.le_add_right ..)
  have idle : ∀ {s' a}, ofMsg a = Reply.enc {} → Next u op m (.Ready s) (.Ready s', .Return a) :=
    fun e => ready_next (e ▸ replyOk_idle) n1 n2
  have ho := op_cases q
  have hm := (congrArg Prod.snd e).symm
  rw [ready_eq hf]
  obtain rfl : (srvMsg q).1 = op := congrArg Prod.fst e
  cases q with
  | key src =>
    have : (srvMsg (.key src)).1 = 2#u8 := by rcases src with _ | _ <;> rfl
    rw [this] at n1 n2 ⊢
    apply WP.spec_mono (on_key_spec hw hc m src hm hs)
    rintro _ ⟨s', a, rfl, w, ok, -⟩
    exact ⟨w, ready_next ok n1 n2⟩
  | corrupt i =>
    apply WP.spec_mono (on_corrupt_spec hw m hm hs.2.2)
    rintro _ ⟨s', w, -, h⟩
    split at h <;> obtain ⟨a, rfl, ha⟩ := h
    · exact ⟨stWf_mono w (Nat.le_add_right ..), by simp [rank], .inl rfl, by simp [load],
        ⟨.corrupt i, ha, .inl ⟨e, .inl rfl, hs⟩⟩, trivial⟩
    · exact ⟨stWf_mono w (Nat.le_add_right ..), idle ha⟩
  | upkeep i =>
    apply WP.spec_mono (relay_spec s 4#u8 m hm)
    intro _ h
    split at h <;> obtain ⟨a, rfl, ha⟩ := h
    · exact ⟨w1, by simp [rank], .inr rfl, by simp [load], ⟨.upkeep i, ha, .inl ⟨e, .inr (.inl rfl), hs⟩⟩, trivial⟩
    · exact ⟨w1, idle ha⟩
  | eval i t r =>
    apply WP.spec_mono (on_eval_spec O hw (by omega) m hm hs.2.2 (hs.2.1 _ (by simp [srvMsg]))
      (hs.2.1 _ (by simp [srvMsg])))
    intro _ h
    split at h
    · obtain ⟨a, rfl, ha⟩ := h; exact ⟨w1, idle ha⟩
    · obtain ⟨a, rfl, ha⟩ := h
      exact ⟨⟨w1, hi⟩, by simp [rank], rfl, by simp [load], ⟨.eval i t r, ha, .inl ⟨e, .inr (.inr rfl), hs⟩⟩, trivial⟩
    · obtain ⟨y, -, s', a, rfl, w, ok, -⟩ := h; exact ⟨w, ready_next ok n1 n2⟩
  | value i t x =>
    apply WP.spec_mono (on_value_spec K O s m hm)
    intro _ h
    split at h
    · obtain ⟨a, rfl, ha⟩ := h; exact ⟨w1, idle ha⟩
    obtain ⟨ok, -, h⟩ := h
    split at h
    · subst h; exact ⟨⟨w1, hi⟩, by simp [rank], rfl, by simp [load], rfl, rfl⟩
    · obtain ⟨a, rfl, ha⟩ := h; exact ⟨w1, ready_next (ha ▸ replyOk_one (by simp) _) n1 n2⟩
  | check i t x y => exact spec_hw ((WP.spec_ok _).2 ⟨⟨w1, hi⟩, by simp [rank], rfl, by simp [load], rfl, rfl⟩)
  | _ => dsimp only at ho; omega

theorem making_keeps {k} {n : U128} (h : KeysWf c k) {op m s} (hr : u.val - n.val + 1 < rank u s)
    (hs : s = .Fresh ∨ ∃ k n, s = .Making k n) :
    forger.making u k n ⦃ r => Wf K u c r.1 ∧ Next u op m s r ⦄ := by
  apply WP.spec_mono (making_spec k n)
  intro r hr
  split at hr <;> obtain ⟨a, rfl, ha⟩ := hr <;> rcases hs with rfl | ⟨_, _, rfl⟩
  · exact ⟨⟨h, ‹_›⟩, hr, trivial, by simp [load], ⟨.key none, ha, rfl⟩, trivial⟩
  · exact ⟨⟨h, ‹_›⟩, hr, trivial, by simp [load], ⟨.key none, ha, rfl⟩, trivial⟩
  · exact ⟨emptySt_wf h, by simp [ha, size], trivial⟩
  · exact ⟨emptySt_wf h, by simp [ha, size], trivial⟩

def noKeys : forger.Keys := ⟨.Empty, .Empty, 0#u128, .Empty, .Empty⟩

theorem noKeys_wf : KeysWf c noKeys :=
  ⟨⟨ok_empty, ok_empty, ok_empty, ok_empty⟩, Nat.zero_le _, by simp [noKeys, lookB], by simp [noKeys, lookB]⟩

theorem keeps_fresh (op) : Keeps K u .Fresh op := fun _ _ _ _ _ _ _ =>
  making_keeps noKeys_wf (by simp [rank]) (.inl rfl)

theorem keeps_making (k n op) : Keeps K u (.Making k n) op := fun _ m _ _ _ hw hi =>
  made_spec hw.1 hw.2 m hi _ (forger.making u) fun _ _ h e _ =>
    making_keeps h (by have := hw.2; simp only [rank]; omega) (.inr ⟨_, _, rfl⟩)

/-! ### The answers -/

noncomputable abbrev run (cx : params_ctx.Ctx) (u : U128) (H : Bytes → Block) (n : ℕ)
    (s : forger.ForgerPhase) (m : Msg) (ws : List Word) :
    Comp Srv (Srv.Ans ℕ) (Option (forger.ForgerPhase × List Bytes)) :=
  fix H ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u) n s false m ws)

/-- The machine is ready again, and its reply and state are those of the forger. -/
def Ends (K : ClientCode cx S L X E ε) (made : List (Named ℕ)) (c : ℕ) (b : Final.Book) (q : Srv) (a : q.Ans ℕ × S.Forging X)
    (o : Option (forger.ForgerPhase × List Bytes)) : Prop :=
  ∃ s' m, o = some (.Ready s', m) ∧ (Reply.dec m).to q = a.1 ∧ StWf K (c + 2 * grows q) s' ∧
    Rep K made s' { a.2 with book := S.note b q a.1 }

theorem answers_of {q : Srv} (hq : wBlind q = 0)
    (h : ∀ H made f s c m n, Small (.inr q) → StWf K c s → c ≤ 2 ^ 110 → Rep K made s f → s.forgery = none →
      toMsg (srvMsg q).2 = some m → ofMsg m = (srvMsg q).2 → IsCall (srvMsg q).1 m →
      Sim Good (Ends K made c f.book q) 0 (fix H (S.forgeCall (M := timed) L X E made q f))
        (run cx u H (n + 1 + 1) (.Ready s) (srvMsg q) [])) : Answers K u (.inr q) := by
  rintro H made m f _ hs ⟨s, c, rfl, hw, hc, R⟩ hf
  obtain ⟨m', h1, h2⟩ := toMsg_some (m := (srvMsg q).2)
    ⟨hs.1.trans (by norm_num), fun b hb => (hs.2.1 b hb).trans (by norm_num)⟩
  have hn : s.forgery = none := by have := R.forgery; rw [hf] at this; cases e : s.forgery; rfl; simp [e] at this
  obtain ⟨n, hn'⟩ : ∃ n, Env.fuel = n + 1 + 1 := ⟨2 ^ 64 - 2, by norm_num [Env.fuel]⟩
  simp only [Sum.elim_inr] at hc
  have := h H made f s c m' n hs hw (by omega) R hn h1 h2 ⟨.inr q, hs, by rw [h2]; rfl⟩
  rw [← hn'] at this
  simp only [Env.answer, fix_map, Sum.elim_inr, hq, Nat.cast_zero, zero_mul]
  refine Sim.map (this.mono ?_ le_rfl)
  rintro a _ ⟨s', x, rfl, e, w, R'⟩
  exact ⟨e.symm, s', c + 2 * grows q, rfl, w, by omega, R'⟩

theorem noWords : ∃ w, toVec (u64s []) = some w := (toVec_some (by simp)).imp fun _ h => h.1

theorem next_ask {q : Srv} {a H n s'} (h : srvBelow.dec (ofMsg a) = some q) :
    next (forgerProgram cx u) srvBelow H n (some (s', .Ask a)) = Comp.ask q >>= fun r =>
      run cx u H n s' (0#u8, Cost.clip (Reply.of q r).enc) [] := by
  simp only [next, h, Option.elim]; rfl

variable (hF : Few K u)
include hF

/-- The first step of a call. -/
theorem first (hw : StWf K c s) (hc : c ≤ 2 ^ 110) (hf : s.forgery = none) {op : U8} {x m}
    (h2 : 2 ≤ op.val) (h7 : op.val ≤ 7) (hm : toMsg x = some m) (hi : IsCall op m) {H}
    {Q : forger.ForgerPhase × act.Act → Prop} (hs : @forger.call (Hasher.oracle H) cx s op m ⦃ r => Q r ⦄) :
    ∃ o, Q o ∧ ∀ n, Eqv (run cx u H (n + 1) (.Ready s) (op, x) [])
      (next (forgerProgram cx u) srvBelow H n (some o)) := by
  obtain ⟨w, e⟩ := noWords
  exact step_to hF (keeps_ready hf h2 h7) (by omega) hw hm e (.inl hi) (ready_eq hf H op m w ▸ hs)

/-- The step on an answer from below. -/
theorem second {p} (hK : Keeps K u p 0#u8) (hw : Wf K u c p) (hc : c < 2 ^ 111) {q r} (hg : Good q r)
    (ho : (Reply.of q r).outs = none) (hi : ∀ m w, ReplyOk (ofMsg m) → In 0#u8 m w p) {H}
    {Q : forger.ForgerPhase × act.Act → Prop} (hs : ∀ m w, ofMsg m = (Reply.of q r).enc → ReplyOk (ofMsg m) →
      @forger.step (Hasher.oracle H) cx u p 0#u8 m w ⦃ r => Q r ⦄) :
    ∃ o, Q o ∧ ∀ n, Eqv (run cx u H (n + 1) p (0#u8, Cost.clip (Reply.of q r).enc) [])
      (next (forgerProgram cx u) srvBelow H n (some o)) := by
  obtain ⟨w, e⟩ := noWords
  have ok := replyOk_clip _ ho
  obtain ⟨m, h1, h2⟩ := toMsg_some ok.1
  exact step_to hF hK hc hw h1 e (hi _ _ (h2 ▸ ok)) (hs m w (h2.trans hg.1) (h2 ▸ ok))

/-- The step on `digestWords` words. -/
theorem drawn {p} (hK : Keeps K u p 0#u8) (hw : Wf K u c p) (hc : c < 2 ^ 111) {ws : List Word}
    (hl : ws.length = num(digestWords)) (hi : ∀ m (w : alloc.vec.Vec U64), w.length = num(digestWords) → In 0#u8 m w p) {H}
    {Q : forger.ForgerPhase × act.Act → Prop} (hs : ∀ m (w : alloc.vec.Vec U64), w.deref.val.length = num(digestWords) →
      wordsV w.deref.val = ws → @forger.step (Hasher.oracle H) cx u p 0#u8 m w ⦃ r => Q r ⦄) :
    ∃ o, Q o ∧ ∀ n, Eqv (run cx u H (n + 1) p (0#u8, []) ws)
      (next (forgerProgram cx u) srvBelow H n (some o)) := by
  obtain ⟨w, e, ew⟩ := toVec_some (l := u64s ws) (by simp [hl])
  obtain ⟨m, h1, -⟩ := toMsg_some (m := []) ⟨by simp, by simp⟩
  have l : w.val.length = num(digestWords) := by simp [ew, hl]
  exact step_to hF hK hc hw h1 e (hi _ _ l) (hs m w (by rwa [dval]) (by simp [ew]))

theorem answers_key (src) : Answers K u (.inr (.key src)) :=
  answers_of rfl fun H made f s c m n hs hw hc R hf h1 h2 hi => by
    have e : (srvMsg (.key src)).1 = 2#u8 := by rcases src with _ | _ <;> rfl
    rw [e] at hi
    obtain ⟨_, ⟨s', a, rfl, w, -, P⟩, ev⟩ := first hF hw hc hf (by simp) (by simp) h1 hi (H := H)
      (on_key_spec hw (by omega) m src h2 hs)
    rw [show srvMsg (.key src) = (2#u8, (srvMsg (.key src)).2) from Prod.ext e rfl]
    obtain ⟨p1, p2⟩ := P made f R _ rfl
    exact Sim.congr (.refl _) (ev _) (Sim.pure ⟨s', _, rfl, p1, stWf_mono w (by simp only [grows]; omega), p2⟩)

omit hF in
theorem live_eq {made f} (R : Rep K made s f) {i} (hi : i < 2 ^ 128) :
    (lookB s.keys.live (num i)).isSome = (f.live.getD i none).isSome := by
  rw [← R.live i hi, Option.isSome_map]

/-- A call that is passed down, and its answer passed back. -/
theorem relayed {H made n q} {f f' : S.Forging X} (hw : StWf K c s) (hc : c ≤ 2 ^ 110) (ho : ∀ r, (Reply.of q r).outs = none)
    (R : ∀ r, Rep K made s { f with book := S.note f'.book q r }) :
    Sim Good (Ends K made c f'.book q) 0 ((·, f) <$> Comp.ask q) (Comp.ask q >>= fun r =>
      run cx u H (n + 1) (.Relay s) (0#u8, Cost.clip (Reply.of q r).enc) []) := by
  refine (Sim.ask q).bind0 ?_
  rintro r _ ⟨rfl, hg⟩
  obtain ⟨_, ⟨a, rfl, ha⟩, ev⟩ := second hF (keeps_relay (s := s) _) hw (by omega) hg (ho r) (fun _ _ h => h)
    (H := H) (Q := fun o => ∃ a, o = (.Ready s, .Return a) ∧ ofMsg a = (Reply.of q r).enc)
    fun m _ e _ => (WP.spec_ok _).2 ⟨m, rfl, e⟩
  exact Sim.congr (.refl _) (ev _) (Sim.pure
    ⟨s, _, rfl, ha ▸ Reply.through q r hg.2.1, stWf_mono hw (by omega), R r⟩)

theorem answers_corrupt (i) : Answers K u (.inr (.corrupt i)) :=
  answers_of rfl fun H made f s c m n hs hw hc R hf h1 h2 hi => by
    obtain ⟨_, ⟨s', w, P, h⟩, ev⟩ := first hF hw hc hf (op := 3#u8) (by simp) (by simp) h1 hi (H := H)
      (on_corrupt_spec hw m h2 hs.2.2)
    refine Sim.congr (.refl _) (ev _) ?_
    rw [live_eq R hs.2.2] at h
    simp only [forgeCall, onLive]
    cases e : f.live.getD i none with
    | none =>
      obtain ⟨a, rfl, ha⟩ := by simpa only [e, Option.isSome_none, Bool.false_eq_true, if_false] using h
      exact Sim.pure ⟨s', _, rfl, by rw [ha]; rfl, stWf_mono w (by simp only [grows]; omega), P made f R _⟩
    | some k =>
      obtain ⟨a, rfl, ha⟩ := by simpa only [e, Option.isSome_some, if_true] using h
      erw [next_ask (q := .corrupt i) (by rw [ha]; exact congrArg (some <| Srv.corrupt ·) (unnum_num hs.2.2))]
      exact relayed hF w hc (fun _ => rfl) fun _ => P made f R _

theorem answers_upkeep (i) : Answers K u (.inr (.upkeep i)) :=
  answers_of rfl fun H made f s c m n hs hw hc R hf h1 h2 hi => by
    obtain ⟨_, h, ev⟩ := first hF hw hc hf (op := 4#u8) (by simp) (by simp) h1 hi (H := H)
      (relay_spec s 4#u8 m h2)
    refine Sim.congr (.refl _) (ev _) ?_
    rw [live_eq R hs.2.2] at h
    simp only [forgeCall, onLive]
    cases e : f.live.getD i none with
    | none =>
      obtain ⟨a, rfl, ha⟩ := by simpa only [e, Option.isSome_none, Bool.false_eq_true, if_false] using h
      exact Sim.pure ⟨s, _, rfl, by rw [ha]; rfl, stWf_mono hw (by omega), R⟩
    | some k =>
      obtain ⟨a, rfl, ha⟩ := by simpa only [e, Option.isSome_some, if_true] using h
      erw [next_ask (q := .upkeep i) (by rw [ha]; exact congrArg (some <| Srv.upkeep ·) (unnum_num hs.2.2))]
      exact relayed hF hw hc (fun _ => rfl) fun _ => R

theorem answers_eval (i t r) : Answers K u (.inr (.eval i t r)) :=
  answers_of rfl fun H made f s c m n hs hw hc R hf h1 h2 hi => by
    have ht : t.length < 2 ^ 30 := hs.2.1 _ (by simp [srvMsg])
    have hr : r.length < 2 ^ 30 := hs.2.1 _ (by simp [srvMsg])
    obtain ⟨_, h, ev⟩ := first hF hw hc hf (op := 5#u8) (by simp) (by simp) h1 hi (H := H)
      (on_eval_spec H hw (by omega) m h2 hs.2.2 ht hr)
    refine Sim.congr (.refl _) (ev _) ?_
    rw [R.live i hs.2.2, R.replies (i, t, S.reqId r) ⟨hs.2.2, by dsimp only; omega⟩] at h
    simp only [forgeCall, onLive]
    cases e : f.live.getD i none with
    | none =>
      rw [e] at h
      obtain ⟨a, rfl, ha⟩ := h
      exact Sim.pure ⟨s, _, rfl, by rw [ha]; rfl, stWf_mono hw (by omega), R⟩
    | some k =>
      cases e' : f.replies.lookup (i, t, S.reqId r) with
      | some resp =>
        rw [e, e'] at h
        obtain ⟨y, hy, s', a, rfl, w, -, ha, P⟩ := h
        simp only [Option.elim, fix_map]
        refine Sim.congr (((fix_hon _).trans (hy ▸ Eqv.coin_pure _)).map _) (.refl _) ?_
        have := P made f R
        have d : (Reply.dec (ofMsg a)).to (.eval i t r) = ([0], y) := by rw [ha, Reply.dec_enc _ (by simp)]; rfl
        rw [d] at this
        exact Sim.pure ⟨s', _, rfl, d, stWf_mono w (by simp only [grows]; omega), this⟩
      | none =>
        rw [e, e'] at h
        obtain ⟨a, rfl, ha⟩ := h
        erw [next_ask (q := .eval i t r)
          (by rw [ha]; exact congrArg (fun j => some (Srv.eval j t r)) (unnum_num hs.2.2))]
        refine (Sim.ask (Srv.eval i t r)).bind0 ?_
        rintro x _ ⟨rfl, hg⟩
        obtain ⟨_, ⟨s', a, b, rfl, w, eb, ea, P⟩, ev⟩ := second hF (keeps_evaluated (s := s) m _) ⟨hw, hi⟩
          (by omega) hg rfl (fun _ _ h => h) (H := H)
          (Q := fun o => ∃ s' a b, o = (.Ready s', .Return a) ∧ StWf K (c + 1) s' ∧
            b = (Reply.of (.eval i t r) x).enc ∧ ofMsg a = b ∧ Rep K made s' { f with
              book := S.note f.book (.eval i t r) ((Reply.dec (ofMsg a)).to (.eval i t r)) })
          fun a _ e ok => WP.spec_mono (evaluated_spec hw (by omega) m h2 hs.2.2 ht hr a ok) (by
            rintro _ ⟨s', a', rfl, w, -, e', P⟩
            exact ⟨s', a', _, rfl, w, rfl, e'.trans e, P made f R⟩)
        have d : (Reply.dec (ofMsg a)).to (.eval i t r) = x := by rw [ea, eb]; exact Reply.through _ _ hg.2.1
        rw [d] at P
        exact Sim.congr (.refl _) (ev _) (Sim.pure ⟨s', _, rfl, d, stWf_mono w (by simp only [grows]; omega), P⟩)

omit hF in
theorem sim_rand (K : ClientCode cx S L X E ε) (p f) : Sim (RG := Srv.Ans ℕ) Good
    (fun o ws => ws.length = num(digestWords) ∧ o = randAt f p ws) 0 (Comp.coin (S.rand p f)) (Comp.coin (wordLaw num(digestWords))) := by
  refine Sim.coin ?_
  rw [rand_eq K]
  exact Lift.map_left (Lift.refl _ fun ws h => ⟨length_wordLaw num(digestWords) ws h, rfl⟩)

theorem answers_value (i t x) : Answers K u (.inr (.value i t x)) :=
  answers_of rfl fun H made f s c m n hs hw hc R hf h1 h2 hi => by
    have ht : t.length < 2 ^ 30 := hs.2.1 _ (by simp [srvMsg])
    have hx : x.length < 2 ^ 30 := hs.2.1 _ (by simp [srvMsg])
    obtain ⟨_, h, ev⟩ := first hF hw hc hf (op := 6#u8) (by simp) (by simp) h1 hi (H := H)
      (on_value_spec K H s m h2)
    refine Sim.congr (.refl _) (ev _) ?_
    rw [R.live i hs.2.2] at h
    simp only [forgeCall, onLive]
    cases e : f.live.getD i none with
    | none =>
      rw [e] at h
      obtain ⟨a, rfl, ha⟩ := h
      exact Sim.pure ⟨s, _, rfl, by rw [ha]; rfl, stWf_mono hw (by omega), { R with }⟩
    | some k =>
      rw [e] at h
      obtain ⟨ok, hok, h⟩ := h
      refine Sim.congr (fix_hon _) (.refl _) ?_
      rw [Comp.eval_bind, hok, PMF.pure_bind]
      cases ok with
      | false =>
        obtain ⟨a, rfl, ha⟩ := h
        exact Sim.congr (Eqv.coin_pure _) (.refl _)
          (Sim.pure ⟨s, _, rfl, by rw [ha]; rfl, stWf_mono hw (by omega), { R with }⟩)
      | true =>
        subst h
        refine Sim.congr (d := Comp.coin (S.rand (i, t, x) f.fn) >>= fun o =>
          pure ((([0], some o.1), { f with fn := o.2 }) : _ × S.Forging X)) (fun _ _ _ => ?_) (.refl _)
          ((sim_rand K _ _).bind0 ?_)
        · simp [PMF.bind_map, PMF.map_comp, Function.comp_def]; rfl
        rintro _ ws ⟨hl, rfl⟩
        obtain ⟨_, ⟨s', a, rfl, w, -, P⟩, ev⟩ := drawn hF (keeps_valued (s := s) m _) ⟨hw, hi⟩ (by omega) hl
          (fun _ _ h => h) (H := H) fun _ w l e => e ▸ valued_spec hw m h2 hs.2.2 ht hx w.deref l
        obtain ⟨p1, p2⟩ := P made f R
        exact Sim.congr (.refl _) (ev _) (Sim.pure ⟨s', _, rfl,
          by rw [p1, Reply.dec_enc _ (by simp)]; rfl, stWf_mono w (by simp only [grows]; omega), { p2 with }⟩)

theorem answers_check (i t x y) : Answers K u (.inr (.check i t x y)) :=
  answers_of rfl fun H made f s c m n hs hw hc R hf h1 h2 hi => by
    have ht : t.length < 2 ^ 30 := hs.2.1 _ (by simp [srvMsg])
    have hx : x.length < 2 ^ 30 := hs.2.1 _ (by simp [srvMsg])
    obtain ⟨_, rfl, ev⟩ := first hF hw hc hf (op := 7#u8) (by simp) (by simp) h1 hi (H := H)
      (Q := (· = (.Tested s m, .Draw num(digestWords)#usize false))) (spec_hw ((WP.spec_ok _).2 rfl))
    refine Sim.congr (.refl _) (ev _) ?_
    simp only [forgeCall, fix_bind]
    refine (Sim.congr ((fix_hon _).trans (by rw [Comp.eval_coin]; exact .refl _)) (.refl _)
      (sim_rand K (i, t, x) f.fn)).bind0 ?_
    rintro _ ws ⟨hl, rfl⟩
    obtain ⟨_, ⟨s', a, rfl, w, -, P⟩, ev⟩ := drawn hF (keeps_tested (s := s) m _) ⟨hw, hi⟩ (by omega) hl
      (fun _ _ h => h) (H := H) fun _ w l e => e ▸ tested_spec H hw m h2 hs.2.2 ht hx w.deref l
    obtain ⟨p1, h⟩ := P made f R
    refine Sim.congr (.refl _) (ev _) ?_
    rw [R.live i hs.2.2] at h
    simp only [onLive]
    cases e : f.live.getD i none with
    | none =>
      rw [e] at h
      exact Sim.pure ⟨s', _, rfl, by rw [h]; rfl, stWf_mono w (by simp only [grows]; omega), { p1 with }⟩
    | some k =>
      rw [e] at h
      obtain ⟨ok, hok, h⟩ := h
      refine Sim.congr (fix_hon _) (.refl _) ?_
      rw [Comp.eval_bind, hok, PMF.pure_bind]
      simp only [K.verdict]
      exact Sim.congr (Eqv.coin_pure _) (.refl _) (Sim.pure ⟨s', _, rfl,
        by rw [h, Reply.dec_enc _ (by simp)]; rfl, stWf_mono w (by simp only [grows]; omega), { p1 with }⟩)

/-! ### The start -/

omit hF in
theorem making_rep {made k} (h : Making made k) : Rep K made (emptySt k) {} := by
  refine ⟨h.rep, h.given, rfl, fun i _ => ?_, fun j _ l => ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, .none⟩
  · simp [emptySt, h.live, lookB]
  · simp [emptySt, h.labels, lookB]
  all_goals simp [emptySt, lookB, foundFor]

/-- `j` more keys after `ks`. -/
noncomputable def moreKeys : ℕ → List (Named ℕ) → Comp Srv (Srv.Ans ℕ) (List (Named ℕ))
  | 0, ks => pure ks
  | j + 1, ks => Comp.ask (Srv.key none) >>= fun r : (Srv.key none).Ans ℕ => moreKeys j (ks ++ [(r, r.2.map Prod.snd)])

omit hF in
theorem moreKeys_succ (j ks) : moreKeys (j + 1) ks = moreKeys j ks >>= fun ks =>
    Comp.ask (Srv.key none) >>= fun r : (Srv.key none).Ans ℕ => pure (ks ++ [(r, r.2.map Prod.snd)]) := by
  induction j generalizing ks with
  | zero => rfl
  | succ j ih => exact (congrArg _ (funext fun r => ih _)).trans (bind_assoc ..).symm

omit hF in
theorem makeKeys_eq (K : ClientCode cx S L X E ε) (H j) :
    fix H (S.makeKeys (M := timed) L j) = moreKeys j [] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [moreKeys_succ, ← ih, makeKeys, fix_bind]
    congr 1; funext ks
    rw [fix_bind]; congr 1; funext r
    obtain ⟨l, _ | k⟩ := r
    · rfl
    · simp only [nameOf, Option.elim, K.nameRef]; rfl

/-- The keys are made and the machine is ready. -/
def Started (K : ClientCode cx S L X E ε) (made : List (Named ℕ))
    (o : Option (forger.ForgerPhase × List Bytes)) : Prop :=
  ∃ s, o = some (.Ready s, []) ∧ StWf K 0 s ∧ Rep K made s {}

theorem sim_making (H) : ∀ (j n : ℕ) ks k (i : U128) o, KeysWf 0 k → Making ks k → ks.length = i.val →
    i.val + j = u.val → j ≤ n → forger.making u k i = .ok o →
    Sim Good (Started K) 0 (moreKeys j ks) (next (forgerProgram cx u) srvBelow H n (some o)) := by
  intro j
  induction j with
  | zero =>
    intro n ks k i o w mk _ hi _ e
    have := making_spec (u := u) k i
    rw [e, WP.spec_ok, if_neg (by omega)] at this
    obtain ⟨a, rfl, ha⟩ := this
    exact Sim.pure ⟨_, ha ▸ rfl, emptySt_wf w, making_rep mk⟩
  | succ j ih =>
    intro n ks k i o w mk hl hi hn e
    have := making_spec (u := u) k i
    rw [e, WP.spec_ok, if_pos (by omega)] at this
    obtain ⟨a, rfl, ha⟩ := this
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    erw [next_ask (q := .key none) (by rw [ha]; rfl)]
    refine (Sim.ask (Srv.key none)).bind0 ?_
    rintro r _ ⟨rfl, hg⟩
    obtain ⟨o, ⟨k', i', w', hi', mk', e'⟩, ev⟩ := second hF (keeps_making k i _) (c := 0) ⟨w, by omega⟩
      (by omega) hg rfl (fun _ _ h => h) (H := H) (Q := fun o => ∃ k' i', KeysWf 0 k' ∧ i'.val = i.val + 1 ∧
        Making (ks ++ [(r, r.2.map Prod.snd)]) k' ∧ forger.making u k' i' = .ok o)
      fun m _ em ok => made_spec w (u := u) (by omega) m ok _ (forger.making u) fun k' i' w' hi' mk' => by
        obtain ⟨o, eo, -⟩ := WP.spec_imp_exists (making_spec (u := u) k' i')
        rw [eo]; exact (WP.spec_ok _).2 ⟨k', i', w', hi', mk' ks r mk hl hg em, eo⟩
    exact Sim.congr (.refl _) (ev _) (ih n _ k' i' o w' mk' (by simp; omega) (by omega) (by omega) e')

/-- The start of the machine makes the forger's keys. -/
theorem sim_start (hu : u.val < 2 ^ 63) (H) {m} (hm : m < 2 ^ 100) :
    Sim Good (fun made o => ∃ p, o = some (p, []) ∧ Φ K u made m {} (some p)) 0
      (fix H (S.makeKeys (M := timed) L u.val)) (run cx u H Env.fuel .Fresh (0#u8, []) []) := by
  obtain ⟨n, hn, hn'⟩ : ∃ n, Env.fuel = n + 1 ∧ 2 ^ 63 ≤ n := ⟨2 ^ 64 - 1, by norm_num [Env.fuel], by norm_num⟩
  obtain ⟨w, ew⟩ := noWords
  obtain ⟨x, ex, -⟩ := toMsg_some (m := []) ⟨by simp, by simp⟩
  obtain ⟨o, eo, -⟩ := WP.spec_imp_exists (making_spec (u := u) noKeys 0#u128)
  obtain ⟨_, rfl, ev⟩ := step_to hF (keeps_fresh 0#u8) (c := 0) (by norm_num) trivial ex ew trivial (H := H)
    (Q := (· = o)) (by change forger.making u noKeys 0#u128 ⦃ _ ⦄; rw [eo]; exact (WP.spec_ok _).2 rfl)
  rw [makeKeys_eq K, hn]
  refine (Sim.congr (.refl _) (ev n) (sim_making hF H u.val n [] noKeys 0#u128 _ noKeys_wf
    ⟨⟨by simp, by simp, by simp [noKeys, lookB], by simp [noKeys, lookB]⟩, rfl, rfl, rfl⟩ rfl (by simp)
    (by omega) eo)).mono ?_ le_rfl
  rintro made _ ⟨s, rfl, w, R⟩
  exact ⟨_, rfl, s, 0, rfl, w, by omega, R⟩

end Sylvanite.Impl.Forger.Calls
