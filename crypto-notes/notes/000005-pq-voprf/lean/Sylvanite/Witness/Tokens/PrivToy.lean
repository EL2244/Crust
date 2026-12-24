import Sylvanite.Witness.Tokens.UnlinkToy
/-! The unlinkability game can be won against a verifiable scheme whose request is the input. -/
open ENNReal
namespace Sylvanite.Impl.Tok.Un.Toy
open Sylvanite.Tok Sylvanite.Tok.Client Final Final.Model Final.Scheme Pub Final.Cl

/-- Blind sends its one input; every output is `resp 0`, the value of `fn`. -/
noncomputable abbrev clear : Scheme Empty NoR Unit :=
  { echo with
    blind := fun _ _ xs => pure ((), if xs.length = 1 then some (xs.flatten, ()) else none)
    finalize := fun _ _ => pure (((), some [resp 0]), ())
    fn := fun _ _ _ _ => pure (some (resp 0)) }

theorem clear_lawful (H) : Lawful clear k₀ H where
  fn _ _ _ _ := ⟨_, rfl⟩
  validate := (echo_lawful H).validate
  stored := (echo_lawful H).stored
  finalize _ _ _ _ _ h := by
    cases congrArg (·.1.2) ((PMF.mem_support_pure_iff ..).1 h)
    exact ⟨rfl, by simp [length_resp]⟩

structure Sane (s : clear.Clients) : Prop where
  keys : ∀ k, some k ∈ s.keys → k ∈ s.valid.map Prod.fst
  sess : ∀ a st, some (a, st) ∈ s.sessions → a.1 ∈ s.valid.map Prod.fst ∧ a.2.2.length = 1
  acc : ∀ a ∈ s.accepted, a.ref ∈ s.valid.map Prod.fst ∧ a.inputs.length = 1 ∧ a.outputs = [resp 0]

theorem sane_step (lim q) (s : clear.Clients) (h : Sane s) : Leaves (fun o => Sane o.2) (clear.clients lim q s) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases q with (⟨pk, _ | r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [clients]
  · exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
  · refine ⟨fun k hk => ?_, fun a st m => ⟨?_, (h2 a st m).2⟩, fun a m => ⟨?_, (h3 a m).2⟩⟩ <;>
      simp only [List.map_append, List.mem_append] at *
    exacts [hk.imp (h1 k) (by simp), .inl (h2 a st m).1, .inl (h3 a m).1]
  · split_ifs with c
    · exact ⟨fun k hk => (List.mem_append.1 hk).elim (h1 k) fun e => by simp at e; exact e ▸ c, h2, h3⟩
    · exact ⟨by simpa using h1, h2, h3⟩
  · split
    · rename_i ck e
      refine ⟨h1, fun a st m => (List.mem_append.1 m).elim (h2 a st) fun m => ?_, h3⟩
      by_cases c : x.length = 1 <;> simp [c] at m
      obtain ⟨rfl, -⟩ := m
      exact ⟨h1 _ (List.mem_of_getElem? e), c⟩
    · exact ⟨h1, by simpa using h2, h3⟩
  · split
    · rename_i a st e
      have := h2 a st (List.mem_of_getElem? e)
      split_ifs
      · exact ⟨h1, h2, h3⟩
      · refine ⟨h1, fun a' st' m => (List.mem_or_eq_of_mem_set m).elim (h2 a' st') fun e => ?_, fun a' m =>
          (List.mem_append.1 m).elim (h3 a') fun e => ?_⟩
        · cases e; exact this
        · cases List.mem_singleton.1 e; exact ⟨this.1, this.2, rfl⟩
    · exact ⟨h1, h2, h3⟩

theorem leaves_hon {α} (P : α → Prop) (c : Comp Empty NoR α) : Leaves P (hon c : M₀.Prog α) ↔ Leaves P c := by
  induction c with
  | pure a => rfl
  | query q => exact q.elim
  | sample p k ih => exact forall_congr' ih

theorem leaves_mono {Q : Type} {R : Q → Type} {α} {P P' : α → Prop} {c : Comp Q R α} (h : Leaves P c)
    (e : ∀ a, P a → P' a) : Leaves P' c := by
  induction c with
  | pure a => exact e a h
  | query q k ih => exact fun r => ih r (h r)
  | sample p k ih => exact fun r => ih r (h r)

theorem sane_serve {α} (lim) (A : Env M₀ Unit α) (s) (h : Sane s) :
    Leaves (fun o => Sane o.2) (serve (clear.clients lim) A s) := by
  induction A generalizing s with
  | pure a => exact h
  | query q k ih =>
    rcases q with (q | q) | q
    exacts [q.elim, q.elim, (leaves_bind ..).2
      ((leaves_hon ..).2 (leaves_mono (sane_step lim q s h) fun o ho => ih _ _ ho))]
  | sample p k ih => exact fun r => ih r s h

/-- No accepted output differs from the key's function. -/
theorem clear_verifiable {α} (lim) (A : Env M₀ Unit α) : clear.verifAdv lim A = 0 := by
  rw [verifAdv, run_leaves (b := true)]
  · simp
  refine (leaves_bind ..).2 (leaves_mono (sane_serve lim A {} ⟨by simp, by simp, by simp⟩) fun ⟨_, s⟩ h => ?_)
  have : ∀ l : List Accepted, (∀ a ∈ l, a ∈ s.accepted) → every (l.map (clear.agrees s.valid)) = .pure true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨h1, h2, h3⟩ := h.acc a (hl a (.head _))
      obtain ⟨pk, e⟩ : ∃ pk, s.valid.lookup a.ref = some pk := by
        rw [← Option.isSome_iff_exists, List.lookup_isSome_iff]
        obtain ⟨p, hp, e⟩ := List.mem_map.1 h1
        exact ⟨p, hp, by simp [e]⟩
      obtain ⟨x, ex⟩ := List.length_eq_one_iff.1 h2
      rw [List.map_cons, every_cons, ih fun a m => hl a (.tail _ m)]
      simp [agrees, e, h3, ex, every_cons]
  exact (leaves_hon ..).2 (by rw [this _ fun _ m => m]; rfl)

variable {pd : ℕ → Tok.Bytes}

/-- Makes the calls and goes on. -/
noncomputable def play {G RG α} : List G → M₀.Adv G RG α → M₀.Adv G RG α
  | [], c => c
  | q :: qs, c => call q >>= fun _ => play qs c

def before : List (MQ (lib pd)) :=
  .new (cfg pd) 0 :: .new (cfg pd) 0 :: due ++ fetch ++ [BEvent.bytes [], .flag true, .flag true].map ev

def after : List (MQ (lib pd)) :=
  [.reply 200 (media 0) [], .flag true, .flag true, .flag true, .bytes [], .flag true].map ev ++
  shows 0 ++ due ++ session 0 ++ shows 1

/-- The first header holds the input that the request showed. -/
def Shows (a : Option BAction) (r : Option (Tok.Bytes × Tok.Bytes)) : Prop :=
  ∃ u f body l, a = some (.post u f body l) ∧
    ∃ h ∈ r, ∃ t : Tok.Token, t.WF ∧ t.kind = 0x5303 ∧ h.1 = headerOf t [] ∧ t.input = body.drop 5

open Classical in
noncomputable def ending (a : Option BAction) : Adv pd Bool :=
  (fun r => decide (Shows a r)) <$> call (RG := MQ.Ans Unit) (.pair 0 1)

noncomputable def reader (v : BAction → BAction) : Adv pd Bool :=
  play before (call (RG := MQ.Ans Unit) (.step 0 (.flag true) none) >>= fun r => play after (ending (r.2.map v)))

noncomputable def go (U : ℕ) (b : Bool) (c : Adv pd Bool) (s : BWorld pd × clear.Clients) : M₀.Prog Bool :=
  Prod.fst <$> drive (through (M := M₀) (plain (pd := pd) U k₀ b) fun q s => hon (clear.clients ⊤ q s)) c s

theorem go_call (U b q c s) : go (pd := pd) U b (call q >>= c) s =
    serve (clear.clients ⊤) (plain (M := M₀) (Leak := Unit) U k₀ b q s.1) s.2 >>= fun o => go U b (c o.1.1) (o.1.2, o.2) := by
  rw [go, drive_bind, drive_call, through_serve]; simp [go, Comp.map_def]

theorem go_play (U b q qs c s) : go (pd := pd) U b (play (q :: qs) c) s =
    serve (clear.clients ⊤) (plain (M := M₀) (Leak := Unit) U k₀ b q s.1) s.2 >>= fun o => go U b (play qs c) (o.1.2, o.2) :=
  go_call ..

theorem go_nil (U b c s) : go (pd := pd) U b (play [] c) s = go U b c s := rfl

def body (ν : Tok.Bytes) : Tok.Bytes := Request.enc ⟨k₀, (sha256 key).getD 31 0, (tok ν 0).input, []⟩

theorem input_len {ν} (h : ν.length = 32) : (tok ν 0).input.length = 98 := by
  simp [tok, Token.input, be, h, length_sha256]

theorem body_drop {ν} (h : ν.length = 32) : (body ν).drop 5 = (tok ν 0).input := by
  simp only [body, Request.enc, vecVar, input_len h, List.append_nil, ← List.append_assoc]
  exact List.drop_left' (by simp [be, varint])

open Classical in
theorem go_end (U b u f l) (ν ν' : Tok.Bytes) (h : ν.length = 32) (h' : ν'.length = 32) (w : BWorld pd) (c)
    (e : w.headers = [some (headerOf (tok ν 0) []), some (headerOf (tok ν' 0) [])]) (e' : w.refs = [key]) :
    go U b (ending (some (.post u f (body ν) l))) (w, c) = .pure (decide (b = true → ν' = ν)) := by
  have ha : Pub.Alike w.refs (headerOf (tok ν 0) []) (headerOf (tok ν' 0) []) :=
    ⟨_, _, _, rfl, rfl, tok_wf h 0, tok_wf h' 0, rfl, rfl, rfl, by simp [e']⟩
  rw [go, ending, drive_map, drive_call, through_serve]
  simp only [plain, e, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.join_some, ha, ne_eq, zero_ne_one,
    not_false_eq_true, and_self, if_true]
  refine congrArg Comp.pure (decide_eq_decide.2 ?_)
  cases b
  · exact iff_of_true ⟨_, _, _, _, rfl, _, rfl, _, tok_wf h 0, rfl, rfl, (body_drop h).symm⟩ (by simp)
  · refine ⟨?_, fun e => ⟨_, _, _, _, rfl, _, rfl, _, tok_wf h' 0, rfl, rfl, by rw [body_drop h, e rfl]⟩⟩
    rintro ⟨_, _, _, _, ⟨⟩, _, ⟨⟩, t, ht, hk, e1, e2⟩ -
    rw [← (headerOf_inj (tok_wf h' 0) rfl (.inl rfl) ht (by rw [hk]; rfl) (.inl rfl) e1).1, body_drop h] at e2
    simp only [tok, Token.input, List.append_assoc, List.append_cancel_left_eq] at e2
    exact (List.append_inj e2 (h'.trans h.symm)).1

theorem serve_sample {G σ α β ι : Type} {RG : G → Type} (h : ∀ q, σ → Comp Empty NoR (RG q × σ)) (p : PMF ι)
    (k : ι → M₀.Adv G RG α) (s) (f : α × σ → M₀.Prog β) :
    serve h (.sample p k) s >>= f = .sample p fun r => serve h (k r) s >>= f := rfl

noncomputable abbrev u32 := PMF.uniformOfFintype (Fin 32 → Byte)

attribute [local irreducible] field chal plan goal want text Client.listed inp cfg key entry Client.start sha256 resp media go in
set_option maxHeartbeats 1000000 in
theorem go_eq (U) (hU : 2 ^ 24 ≤ U) (b) (v)
    (hv : ∀ ν l, ν.length = 32 → l ≤ 1000 → v (.post plan.url 0 (body ν) l) = .post plan.url 0 (body ν) l) :
    go (pd := pd) U b (reader v) ({ wallets := fun _ => [] }, {}) =
      .sample u32 fun x => .sample u32 fun y => .pure (!b || decide (y = x)) := by
  simp only [reader, before, after, session, due, fetch, shows, List.map, List.cons_append, List.nil_append, ev]
  have h0 : 1 ≤ U ∧ 10 ≤ U ∧ 32 ≤ U ∧ num(digestBytes + 118) ≤ U := by omega
  have h98 : 98 ≤ U := by omega
  have hl : ∀ x, (resp x).length = num(digestBytes) := length_resp
  have hb : ∀ x : Tok.Bytes, x.length ≤ num(digestBytes + 118) → Pub.ofBytes U (some x) = .bytes x := fun x h => by
    simp [Pub.ofBytes, Option.filter_some, h.trans h0.2.2.2]
  have hi : ∀ x : Fin 32 → Byte, (inp (cfg pd) plan entry (List.ofFn x)).bytes = (tok (List.ofFn x) 0#8).input := by
    intro x; simp [inp, Inp.bytes, Inp.token, tok, Token.input, facts, facts', -List.ofFn_succ]
  have hn : ∀ x : Fin 32 → Byte, (tok (List.ofFn x) 0#8).input.length = 98 := fun x => input_len (List.length_ofFn ..)
  have hr : ∀ x, Client.request (cfg pd) plan entry (tok x 0#8).input = body x := by
    intro x; simp [Client.request, body, facts, facts', lib]
  have hm : 98 ≤ k₀.maxRequest := by decide
  iterate 40
      first | rw [go_play] | rw [go_nil, go_call]
      simp only [plain, List.getElem?_cons_zero, Option.isNone_none, if_true, start_eq, fill_eq]
      simp [performB, Action.bytes, hb, hi, hn, len_empty, len_one, h0, h98, clients, Comp.map_def, Comp.coin_bind,
        Option.filter_some, hl, facts, cfg_ok, -List.ofFn_succ]
      try simp [BEvent.typed, BEvent.wallet, BEvent.plain, BEvent.nonces, maxRecord, dec_nil, dec_empty, len_empty, dec_one, len_one, hl,
        chunks_one, hb, -List.ofFn_succ]
      try simp [Client.step, orStop, orRefund, Event.toWallet, Event.toFlag, Event.toBytes, top, pick_one, listed_eq, others, maxHeld, needKey, haveKey,
        Event.toTimes, keyGet, facts, facts', recent, inputs, blinded, responses, signed, refund, finish, add, maxRecord,
        hn, hr, hm, -List.ofFn_succ]
      try simp [enter, Action.ends, seeB, Pub.redact, Action.bytes, -List.ofFn_succ]
      try (rw [serve_sample]; refine congrArg _ (funext fun _ => ?_); simp only [serve_pure, Comp.pure_bind'])
  rename_i x y
  rw [go_nil, hv _ _ (List.length_ofFn ..) (by decide)]
  refine (go_end U b _ _ _ (List.ofFn x) (List.ofFn y) (List.length_ofFn ..) (List.length_ofFn ..) _ _ ?_ rfl).trans ?_
  · simp [Cred.header, Cred.pair, Inp.token, inp, tok, facts, facts', -List.ofFn_succ]
  · simp [-List.ofFn_succ]

/-! ### The same on the Rust -/
open Aeneas Aeneas.Std sylvanite_tokens Cl

theorem toModel_play {α} (qs : List UQ) (h : ∀ c i, .new c i ∈ qs → val (accept.config_ok c) = some true)
    (c : M₀.Adv UQ (UQ.Ans Unit) α) : toModel (play qs c) = play (qs.map qV) (toModel c) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, play, play, ← ih fun c i m => h c i (.tail _ m)]
    cases q <;> simp only [toModel, wrap_bind, wrap_call, trans, qV]
    case new c i => rw [if_pos (h c i (.head _))]; simp [Comp.map_def]
    all_goals simp [Comp.map_def]

def beforeR : List UQ :=
  .new cfgR 0 :: .new cfgR 0 :: dueR ++ fetchR ++ [machine.Event.Bytes (vec []), .Flag true, .Flag true].map evR

def afterR : List UQ :=
  [.Reply 200#u16 (vec (media 0)) (vec []), .Flag true, .Flag true, .Flag true, .Bytes (vec []), .Flag true].map evR ++
  showsR 0 ++ dueR ++ sessionR 0 ++ showsR 1

open Classical in
/-- Keeps the first request, and looks for it in the first header of the pair. -/
noncomputable def readerR : M₀.Adv UQ (UQ.Ans Unit) Bool :=
  play beforeR (call (RG := UQ.Ans Unit) (.step 0 (.Flag true) none) >>= fun r => play afterR
    ((fun h => decide (Shows (r.2.map actionV) h)) <$> call (RG := UQ.Ans Unit) (.pair 0 1)))

theorem toModel_reader : toModel readerR = reader fun a => actionV (back a) := by
  rw [readerR, toModel_play _ (by simp [beforeR, dueR, fetchR, evR, cfgR_ok]), reader]
  rw [show beforeR.map qV = before by simp [beforeR, dueR, fetchR, due, fetch, before, evR, ev, qV, cfgR_view, eventV, vec_val, sl_val]]
  refine congrArg _ ?_
  rw [toModel, wrap_bind, wrap_call, trans, map_bind, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  refine (toModel_play _ (by simp [afterR, sessionR, showsR, dueR, evR]) _).trans ?_
  rw [show afterR.map qV = after by simp [afterR, after, showsR, dueR, shows, due, sessionR, session, evR, ev, qV, eventV, vec_val, sl_val]]
  simp [toModel, ending, trans]
  rw [Option.map_map]; rfl

theorem back_post {u x : Tok.Bytes} {l} (hu : u.length ≤ 1000) (hx : x.length ≤ 1000) (hl : l ≤ 1000) :
    actionV (back (.post u 0 x l)) = .post u 0 x l :=
  Function.invFun_eq ⟨.Post (vec u hu) 0#u8 (vec x hx) (us l (by omega)), by simp [actionV, vec_val, us]⟩

theorem body_len {ν} (h : ν.length = 32) : (body ν).length ≤ 1000 := by
  have := congrArg List.length (body_drop h)
  rw [List.length_drop, input_len h] at this; omega

theorem reader_eq (b) : clear.withClients ⊤ (Prod.fst <$> wrap (tokenClients k₀ ⊤ b) readerR {}) =
    u32.bind fun x => u32.bind fun y => PMF.pure (!b || decide (y = x)) := by
  rw [rust_eq_plain refined, toModel_reader, withClients, serve_map, serve_wrap, Functor.map_map, Functor.map_map]
  refine (congrArg M₀.run (go_eq _ (by scalar_tac) b _ fun _ _ h hl => back_post (by decide) (body_len h) hl)).trans ?_
  simp only [← Comp.coin_bind, run_coin_bind, run_pure']

theorem same_twice {α} [Fintype α] [Nonempty α] [DecidableEq α] :
    ((PMF.uniformOfFintype α).bind fun x => (PMF.uniformOfFintype α).bind fun y => PMF.pure (!true || decide (y = x))) true =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have : ∀ x : α, ((PMF.uniformOfFintype α).bind fun y => PMF.pure (!true || decide (y = x))) true = (Fintype.card α : ℝ≥0∞)⁻¹ :=
    fun x => by rw [PMF.bind_apply, tsum_eq_single x fun y h => by simp [h]]; simp
  rw [PMF.bind_apply]; simp only [this, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The Rust clients over `clear` are linked unless two nonces are equal, although no output is ever wrong. -/
theorem clear_linked : 1 - 1 / 2 ^ 256 ≤ unlinkAdv clear k₀ ⊤ readerR := by
  rw [unlinkAdv, reader_eq, reader_eq, adv]
  refine le_trans (tsub_le_tsub (by simp only [Bool.not_false, Bool.true_or, PMF.bind_const, PMF.pure_apply, if_true, le_refl])
    (le_of_eq ?_)) le_sup_left
  refine Eq.trans (by convert same_twice (α := Fin 32 → Byte)) ?_
  have : Fintype.card (Fin 32 → Byte) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin,
      show Fintype.card Byte = 2 ^ 8 from (Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _), ← pow_mul]
  rw [this, one_div, Nat.cast_pow, Nat.cast_ofNat]

end Sylvanite.Impl.Tok.Un.Toy
