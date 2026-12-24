import Sylvanite.Witness.Tokens.PrivToy
import Sylvanite.Proof.Impl.Tokens.Hide
import Sylvanite.Witness.Tokens.HideToy
/-! The game `hideAdv` is won against the scheme whose request is the input, in a session that completes. -/
open ENNReal
namespace Sylvanite.Impl.Tok.Un.Toy
open Sylvanite.Tok Sylvanite.Tok.Client Sylvanite.Tok.Hide Final Final.Model Final.Scheme Pub Final.Cl Hd

variable {pd : ℕ → Tok.Bytes}

abbrev cfg' := Hide.Toy.cfg
abbrev text' := Hide.Toy.text
abbrev plan' := Hide.Toy.plan
abbrev dig (b : Bool) := sha256 (Hide.Toy.chal b).enc

def evH (e : BEvent) : MHQ pd := .step 0 e none

def beforeH : List (MHQ pd) := .start 0 1 ([0#8], []) 5 ::
  [BEvent.bytes [], .bytes text', .flag true, .bytes [], .bytes [], .bytes [], .flag true, .bytes [], .flag true, .flag true].map evH

def afterH : List (MHQ pd) := [.reply 200 (media 0) [], .flag true, .flag true, .flag true, .bytes []].map evH

/-- The request holds the second digest, and one token was stored. -/
noncomputable def second (a a' : Option BAction) : Bool := open Classical in
  decide ((∃ u f x l, a = some (.post u f x l) ∧ (x.drop 39).take 32 = dig true) ∧ a' = some (.count 1))

noncomputable def spy (v : BAction → BAction) : MHAdv M₀ Unit pd Bool :=
  call (RG := MHQ.Ans Unit) (.new (cfg' pd false) (cfg' pd true) 0) >>= fun ok => if ok = false then pure false else
  play beforeH (call (RG := MHQ.Ans Unit) (.step 0 (.flag true) none) >>= fun r => play afterH
    (call (RG := MHQ.Ans Unit) (.step 0 (.flag true) none) >>= fun r' => pure (second (r.2.map v) (r'.2.map v))))

noncomputable def goH (U : ℕ) (b : Bool) (c : MHAdv M₀ Unit pd Bool) (s : BWorld pd × clear.Clients) : M₀.Prog Bool :=
  Prod.fst <$> drive (through (M := M₀) (hplain (pd := pd) U k₀ b) fun q s => hon (clear.clients ⊤ q s)) c s

theorem goH_call (U b q c s) : goH (pd := pd) U b (call q >>= c) s =
    serve (clear.clients ⊤) (hplain (M := M₀) (Leak := Unit) U k₀ b q s.1) s.2 >>= fun o =>
      goH U b (c o.1.1) (o.1.2, o.2) := by
  rw [goH, drive_bind, drive_call, through_serve]; simp [goH, Comp.map_def]

theorem goH_play (U b q qs c s) : goH (pd := pd) U b (play (q :: qs) c) s =
    serve (clear.clients ⊤) (hplain (M := M₀) (Leak := Unit) U k₀ b q s.1) s.2 >>= fun o =>
      goH U b (play qs c) (o.1.2, o.2) := goH_call ..

theorem goH_nil (U b c s) : goH (pd := pd) U b (play [] c) s = goH U b c s := rfl
theorem goH_pure (U b a s) : goH (pd := pd) U b (.pure a) s = .pure a := rfl

def inputH (b : Bool) (ν : Tok.Bytes) : Tok.Bytes := be 2 0x5303 ++ ν ++ dig b ++ sha256 key
def bodyH (b : Bool) (ν : Tok.Bytes) : Tok.Bytes := Request.enc ⟨k₀, (sha256 key).getD 31 0, inputH b ν, []⟩

theorem inputH_len (b) {ν} (h : ν.length = 32) : (inputH b ν).length = 98 := by simp [inputH, be, h, length_sha256]

theorem bodyH_drop (b) {ν} (h : ν.length = 32) : (bodyH b ν).drop 5 = inputH b ν := by
  simp only [bodyH, Request.enc, vecVar, inputH_len b h, List.append_nil, ← List.append_assoc]
  exact List.drop_left' (by simp [be, varint])

theorem bodyH_dig (b) {ν} (h : ν.length = 32) : ((bodyH b ν).drop 39).take 32 = dig b := by
  rw [show 39 = 5 + 34 from rfl, ← List.drop_drop, bodyH_drop b h, inputH, List.append_assoc,
    List.drop_left' (by simp [be, h]), List.take_left' (length_sha256 _)]

attribute [local irreducible] sha256 in
theorem factsH (b) : (plan' b).op = 1 ∧ (plan' b).now = 5 ∧ (plan' b).ext = [] ∧ (plan' b).digest = dig b ∧
    (plan' b).key = some entry ∧ (cfg' pd b).kind = k₀ ∧ (cfg' pd b).sealed = false ∧ (cfg' pd b).failures = 1 ∧
    (cfg' pd b).count = 1 ∧ (cfg' pd b).form = 0 ∧ text'.length ≤ maxList :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Hide.Toy.text_len.trans (by decide)⟩

attribute [local irreducible] Hide.Toy.cfg Hide.Toy.text Hide.Toy.goal Client.listed Hide.Toy.plan Hide.Toy.chal key entry Client.start sha256 resp media goH second in
set_option maxHeartbeats 1000000 in
theorem goH_eq (U) (hU : 2 ^ 24 ≤ U) (b) (v) (hc : v (.count 1) = .count 1)
    (hv : ∀ ν l, ν.length = 32 → l ≤ 1000 → v (.post (plan' b).url 0 (bodyH b ν) l) = .post (plan' b).url 0 (bodyH b ν) l) :
    goH (pd := pd) U b (spy v) (Hide.blank, {}) = .sample u32 fun _ => .pure b := by
  simp only [spy, beforeH, afterH, List.map, evH, Hide.blank]
  have hs : (if b then cfg' pd true else cfg' pd false) = cfg' pd b := by cases b <;> rfl
  have h0 : 1 ≤ U ∧ 10 ≤ U ∧ 32 ≤ U ∧ 98 ≤ U := by omega
  have hl : ∀ x, (resp x).length = num(digestBytes) := length_resp
  have hb : ∀ x : Tok.Bytes, x.length ≤ 98 → Pub.ofBytes U (some x) = .bytes x := fun x h => by
    simp [Pub.ofBytes, Option.filter_some, h.trans h0.2.2.2]
  have hi : ∀ x : Fin 32 → Byte, (inp (cfg' pd b) (plan' b) entry (List.ofFn x)).bytes = inputH b (List.ofFn x) := by
    intro x; simp [inp, Inp.bytes, Inp.token, inputH, Token.input, facts', factsH (pd := pd) b, -List.ofFn_succ]
  have hn : ∀ x : Fin 32 → Byte, (inputH b (List.ofFn x)).length = 98 := fun x => inputH_len b (List.length_ofFn ..)
  have hr : ∀ x, Client.request (cfg' pd b) (plan' b) entry (inputH b x) = bodyH b x := by
    intro x; simp [Client.request, bodyH, facts', factsH (pd := pd) b, lib]
  have hm : 98 ≤ k₀.maxRequest := by decide
  rw [goH_call]
  simp only [hplain, Hide.Toy.adm, if_true]
  rw [hs]
  simp [plain, Hide.Toy.cfg_ok, factsH (pd := pd) b]
  iterate 18
      first | rw [goH_play] | rw [goH_nil, goH_call] | rw [goH_call]
      simp only [hplain, plain, hs, Hide.Toy.adm, List.getElem?_cons_zero, Option.isNone_none, if_true]
      simp [performB, Action.bytes, hb, hi, hn, len_empty, h0, clients, Comp.map_def, Comp.coin_bind,
        Option.filter_some, hl, factsH (pd := pd) b, Hide.Toy.cfg_ok, Hide.Toy.adm, Hide.Toy.start_eq, -List.ofFn_succ]
      try simp [BEvent.typed, BEvent.wallet, BEvent.plain, BEvent.nonces, maxRecord, dec_nil, chunks_one, hb,
        -List.ofFn_succ]
      try simp [Client.step, orStop, orRefund, Event.toWallet, Event.toFlag, Event.toBytes, top, haveKey, needKey, Hide.Toy.listed_eq, others,
        Event.toTimes, keyGet, facts', factsH (pd := pd) b, recent, inputs, blinded, responses, signed, refund, finish, add,
        maxRecord, hn, hr, hm, -List.ofFn_succ]
      try simp [enter, Action.ends, seeB, Pub.redact, Action.bytes, -List.ofFn_succ]
      try (rw [serve_sample]; refine congrArg _ (funext fun _ => ?_); simp only [serve_pure, Comp.pure_bind'])
  rename_i x
  rw [goH_pure, hv _ _ (List.length_ofFn ..) (by decide), hc, second]
  refine congrArg Comp.pure ?_
  classical
  cases b
  · refine decide_eq_false ?_
    rintro ⟨⟨_, _, _, _, ⟨⟩, e⟩, -⟩
    exact Hide.Toy.digests_ne ((bodyH_dig false (List.length_ofFn ..)).symm.trans e)
  · exact decide_eq_true ⟨⟨_, _, _, _, rfl, bodyH_dig true (List.length_ofFn ..)⟩, rfl⟩

/-! ### The same on the Rust -/
open Aeneas Aeneas.Std sylvanite_tokens Cl

def cfgH (b : Bool) : accept.Config :=
  { cfgR with cells := .from [⟨vec (Hide.Toy.host b) (by simp [Hide.Toy.host]), vec []⟩] (by scalar_tac) }

theorem cfgH_view (b) : cfgV (cfgH b) = cfg' Cl.pd b := by
  have : kindV (cfgH b).kind = Hide.Toy.k₀ := rfl
  simp only [cfgV, this]
  simp [cfgH, cfgR, Hide.Toy.cfg, vec_val, cellV]

theorem admR : Admitted [] (cfgH false) (cfgH true) := by
  have ok : ∀ b, val (accept.config_ok (cfgH b)) = some true := fun b => by
    rw [config_ok_complete _ (cfgH_view b ▸ Hide.Toy.cfg_ok b)]; rfl
  refine ⟨ok _, ok _, rfl, ?_, ?_⟩
  · simp [cfgH, vec, Hide.Toy.host]
  · simp [digests, cfgH]

def evHR (e : machine.Event) : HQ := .step 0 e none

theorem steps_play (l : List machine.Event) (c : M₀.Adv HQ (HQ.Ans Unit) Bool) (s) :
    Prod.fst <$> wrap transH (play (l.map evHR) c) s =
      play (l.map fun e => evH (eventV e)) (Prod.fst <$> wrap transH c s) := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, List.map_cons, play, play, ← ih]; simp [evHR, evH, transH, Comp.map_def]

noncomputable def spyR : M₀.Adv HQ (HQ.Ans Unit) Bool :=
  call (RG := HQ.Ans Unit) (.new (cfgH false) (cfgH true) 0) >>= fun ok => if ok = false then pure false else
  play [.start 0 1#u8 (sl [0#8]) (sl []) 5#u64] <|
  play ([.Bytes (vec []), .Bytes (vec text' Hide.Toy.text_len), .Flag true, .Bytes (vec []), .Bytes (vec []), .Bytes (vec []), .Flag true, .Bytes (vec []), .Flag true, .Flag true].map evHR) <|
  call (RG := HQ.Ans Unit) (.step 0 (.Flag true) none) >>= fun r =>
  play ([.Reply 200#u16 (vec (media 0)) (vec []), .Flag true, .Flag true, .Flag true, .Bytes (vec [])].map evHR) <|
  call (RG := HQ.Ans Unit) (.step 0 (.Flag true) none) >>= fun r' =>
  pure (second (r.2.map actionV) (r'.2.map actionV))

theorem toModelH_spy : toModelH spyR = spy fun a => actionV (back a) := by
  have e : ∀ (c : List Unit × Option machine.Action → M₀.Adv HQ (HQ.Ans Unit) Bool) s,
      Prod.fst <$> wrap transH (call (RG := HQ.Ans Unit) (.step 0 (.Flag true) none) >>= c) s =
        call (RG := MHQ.Ans Unit) (.step 0 (.flag true) none) >>= fun r =>
          Prod.fst <$> wrap transH (c (r.1, r.2.map back)) s := fun c s => by
    simp [transH, eventV, Comp.map_def]
  rw [toModelH, spyR, wrap_bind, wrap_call, transH, if_pos admR, map_bind, bind_map_left, spy, cfgH_view, cfgH_view]
  refine congrArg _ (funext fun ok => ?_)
  cases ok
  · rfl
  simp only [reduceCtorEq, if_false, if_true, List.nil_append]
  rw [play, play, wrap_bind, wrap_call, transH, if_pos (by decide), map_bind, bind_map_left, beforeH, play, Hd.pairV, sl_val, sl_val]
  refine congrArg _ (funext fun _ => (steps_play ..).trans ?_)
  rw [e]
  simp only [steps_play, e]
  simp only [List.map, eventV, vV_eq, vec_val, afterH, Option.map_map]
  rfl

theorem spy_eq (b) : hideGame clear k₀ b spyR = PMF.pure b := by
  have hb : ∀ {ν}, ν.length = 32 → (bodyH b ν).length ≤ 1000 := fun h => by
    have := congrArg List.length (bodyH_drop b h)
    rw [List.length_drop, inputH_len b h] at this; omega
  rw [hideGame, rust_eq_hplain refined, toModelH_spy, withClients, serve_map, serve_wrap, Functor.map_map,
    Functor.map_map]
  refine (congrArg M₀.run (goH_eq _ (by scalar_tac) b _ (congrArg actionV (back_view (.Count 1#usize)))
    fun _ _ h hl => back_post (by cases b <;> decide) (hb h) hl)).trans ?_
  simp only [← Comp.coin_bind, run_coin_bind, run_pure', PMF.bind_const]

/-- The Rust clients over `clear` give the challenge away with certainty. -/
theorem clear_shows : hideAdv clear k₀ spyR = 1 := by simp [hideAdv, spy_eq, adv]

theorem clear_counted (H) : Counted clear k₀.outputs H := (clear_lawful H).finalize

end Sylvanite.Impl.Tok.Un.Toy
