import Sylvanite.Proof.Math.Tokens.Ends
import Sylvanite.Proof.Impl.Tokens.Unlink
import Sylvanite.Proof.Impl.Tokens.Sha256
import Sylvanite.Proof.Math.Tokens.AuthRound
import Sylvanite.Proof.Math.Final.ClientLim
/-! The unlinkability game can be won against a scheme whose clients take any response of the length of an output as their
output. -/
open ENNReal
namespace Sylvanite.Impl.Tok.Un.Toy
set_option maxRecDepth 8000
open Sylvanite.Tok Sylvanite.Tok.Client Final Final.Model Final.Scheme Pub Final.Cl

abbrev NoR : Empty → Type := Empty.elim

/-- Finalize returns the response if it has the length of an output. -/
noncomputable abbrev echo : Scheme Empty NoR Unit where
  SK := Unit
  CK := Final.Bytes
  St := Unit
  nOut := 1
  out := PMF.pure []
  seed := PMF.pure []
  master := PMF.pure []
  derive _ _ := pure []
  keyGen _ := pure ((), none)
  secret _ := []
  ref _ := []
  blindEval _ _ _ := pure ((), none)
  evaluate _ _ _ := pure ((), none)
  verify _ _ _ _ := pure ((), false)
  upkeep _ := pure ((), none)
  reqId := id
  validate _ r := pure ((), r)
  shorten _ := pure (some [])
  stored _ r := pure ((), some r)
  cref := id
  blind _ _ _ := pure ((), some ([], ()))
  finalize _ resp := pure (((), if resp.length = num(digestBytes) then some [resp] else none), ())
  fn _ _ _ _ := pure none

def k₀ : Kind := kinds.headD ⟨0, 0, false, 0, 0, 0, 0, 0⟩

theorem echo_lawful (H) : Lawful echo k₀ H where
  fn _ _ _ _ := ⟨none, rfl⟩
  validate _ _ _ _ h := Option.some.inj (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h))
  stored _ _ _ _ h := Option.some.inj (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h))
  finalize _ resp _ _ _ h := by
    have := congrArg (·.1.2) ((PMF.mem_support_pure_iff ..).1 h)
    dsimp only at this
    split_ifs at this with c
    cases this; exact ⟨rfl, by simpa using c⟩

noncomputable abbrev M₀ : Model Empty NoR := fixed fun q => q.elim

def key : Tok.Bytes := 3 :: List.replicate num(digestBytes) 0
def entry : Entry := ⟨0x5303, key, 0, 100⟩
def dir : Dir.Consistent := ⟨⟨[47#8], [entry]⟩, 0⟩
def chal : Challenge := ⟨0x5303, [105#8], [], [111#8]⟩
def field : Tok.Bytes := Tok.Offer.text ⟨chal, none, none, []⟩

variable {pd : ℕ → Tok.Bytes}

def cfg (pd) : Config (lib pd) where
  kind := k₀
  issuer := [105#8]
  base := [105#8]
  requestUrl := []
  keyBase := []
  origins := none
  cells := [⟨[111#8], []⟩]
  batch := 1
  window := 0
  period := 1
  failures := 1
  sealed := false

theorem entry_wf : entry.WF := ⟨⟨k₀, by decide, by decide⟩, by decide, by decide, by decide⟩

theorem cfg_ok : ConfigOk (cfg pd) := by
  constructor <;> simp [cfg, show k₀.tagged = false from rfl]
  all_goals decide +kernel

theorem chal_wf : chal.WF := by
  refine ⟨by decide, ⟨by decide, by decide⟩, by decide, by decide, .inr ?_, by decide⟩
  simp only [chal, names]
  rw [show List.splitOn (44 : Byte) [111#8] = [[111#8]] by decide]
  simp only [List.mem_singleton, forall_eq]
  exact ⟨by decide, by decide⟩

theorem read_field : readOffers field = [⟨chal, none, none, []⟩] :=
  readOffers_text ⟨chal_wf, by simp, .inl rfl⟩ (by decide +kernel)

def want : Client.Plan := ⟨0, 6, 0, 8, none, [], sha256 chal.enc, []⟩
def goal : Client.Plan := ⟨1, 5, 0, 7, none, [], sha256 chal.enc, []⟩
def plan : Client.Plan := ⟨1, 5, 0, 7, some entry, [105#8, 47#8], sha256 chal.enc, []⟩

theorem start_eq (l) : (start (cfg pd) ⟨false, l⟩ 0 field [111#8] 6 : Next _ Tok.Bytes Tok.Bytes Tok.Bytes) =
    (⟨true, l⟩, .takeRead want, .readW) := by
  have hb : bare [111#8] = [111#8] := by decide
  have ha : AllowsOrigin [111#8] [111#8] := .inr ⟨[111#8], by decide, rfl⟩
  have hch : choose (cfg pd) [offerOf ⟨chal, none, none, []⟩] [111#8] = .ok 0 := by
    simp [choose, first, fits, serves, List.findIdx_cons, cfg, offerOf, chal, show k₀.value = 0x5303 from rfl,
      show k₀.tagged = false from rfl, lib, hb, ha]
  simp only [start, read_field, List.map, hch]
  simp [till, begun, top, show (cfg pd).period = 1 from rfl, Client.plan, want, digest, show (cfg pd).cells = [⟨[111#8], []⟩] from rfl,
    show (cfg pd).kind.value = 0x5303 from rfl, show (cfg pd).issuer = [105#8] from rfl, chal]

theorem fill_eq (m) : (start (cfg pd) m 1 [0#8] [] 5 : Next _ Tok.Bytes Tok.Bytes Tok.Bytes) =
    (m, .dueRead goal, .read 0) := by
  simp [start, till, begun, top, show (cfg pd).period = 1 from rfl, Client.plan, goal, digest, show (cfg pd).cells = [⟨[111#8], []⟩] from rfl,
    show (cfg pd).kind.value = 0x5303 from rfl, show (cfg pd).issuer = [105#8] from rfl, chal]

def text : Tok.Bytes := be 8 5 ++ dir.listed.json

theorem text_len : text.length ≤ 1000 := by decide +kernel

theorem list_eq : (lib pd).list text 0 5 = .ok dir := by
  have : readDirectory dir.listed.json = some dir.listed := readDirectory_json
    ⟨by decide, by decide, fun e he => List.mem_singleton.1 he ▸ entry_wf⟩ (by decide +kernel)
  have e : Dir.shipped dir.listed 0 = some dir := by decide +kernel
  rw [text, list_dated (by decide) (by decide)]; simp only [this, Option.elim, e, orElse]

theorem listed_eq (m o w) : (listed (cfg pd) m goal o w text : Next _ Tok.Bytes Tok.Bytes Tok.Bytes) =
    (m, .dueSwap plan, .swap 0 o w) := by
  have hc : Dir.current dir 0x5303 5 = some entry := by decide
  have hu : requestUrl (cfg pd) [47#8] = .ok [105#8, 47#8] := by simp [requestUrl, cfg]
  unfold listed
  rw [show (cfg pd).window = 0 from rfl, show goal.now = 5 from rfl, list_eq]
  dsimp only
  rw [show dir.listed.uri = [47#8] from rfl, hu]
  dsimp only
  rw [show lasting (cfg pd) goal dir = some entry from by
    rw [lasting, show begun _ _ = 5 by simp [begun, cfg, goal]]; exact (congrArg _ hc).trans (by simp [goal, entry])]
  rfl

def resp (x : Byte) : Tok.Bytes := List.replicate num(digestBytes) x

def ev (e : BEvent) : MQ (lib pd) := .step 0 e none

/-- From the failure count to the refund. -/
def session (x : Byte) : List (MQ (lib pd)) :=
  [.bytes [], .flag true, .flag true, .flag true, .reply 200 (media 0) (resp x), .flag true, .flag true, .flag true,
    .bytes [], .flag true].map ev

/-- The start of a refill, up to the key. -/
def due : List (MQ (lib pd)) := .start 0 1 [0#8] [] 5 :: [BEvent.bytes [], .bytes text, .flag true].map ev
def fetch : List (MQ (lib pd)) := [BEvent.bytes [], .bytes [], .bytes [], .flag true].map ev
def shows (n : ℕ) : List (MQ (lib pd)) :=
  [.start n 0 field [111#8] 6, .step n (.flag true) none, .step n (.flag true) none]

def moves : List (MQ (lib pd)) :=
  .new (cfg pd) 0 :: .new (cfg pd) 0 :: due ++ fetch ++ session 0 ++ shows 0 ++ due ++ session 1 ++ shows 1

abbrev Adv (pd) := MAdv M₀ Unit pd

open Classical in
/-- Plays the moves, asks for the pair, and tests whether the second response comes first. -/
noncomputable def script : List (MQ (lib pd)) → Adv pd Bool
  | [] => (fun r => decide (∃ h ∈ r, ∃ t : Tok.Token, t.WF ∧ t.kind = 0x5303 ∧ h.1 = headerOf t [] ∧ t.auth = resp 1)) <$>
      call (RG := MQ.Ans Unit) (.pair 0 1)
  | q :: qs => call q >>= fun _ => script qs

noncomputable def g (U : ℕ) (b : Bool) := through (M := M₀) (plain (pd := pd) U k₀ b) fun q s => hon (echo.clients ⊤ q s)

theorem dec_nil : decWallet [] = some ⟨0, []⟩ := by simp [decWallet, Rec.readWallet]
theorem dec_empty (v) (h : v < 10) : decWallet (Wallet.bytes ⟨v, []⟩) = some ⟨v, []⟩ := by
  rw [decWallet, Wallet.bytes, Rec.readWallet_enc (by simp [Rec.WalletOk]; omega)]; rfl
attribute [local irreducible] sha256 in
theorem dec_one (v) (ν a : Tok.Bytes) (h : v < 10) (h1 : ν.length = 32) (h2 : a.length = num(digestBytes)) :
    decWallet (Wallet.bytes ⟨v, [⟨inp (cfg pd) plan entry ν, a, [], 7⟩]⟩) =
      some ⟨v, [⟨inp (cfg pd) plan entry ν, a, [], 7⟩]⟩ := by
  rw [decWallet, Wallet.bytes, Rec.readWallet_enc]
  · rfl
  · refine ⟨show v < _ by omega, by simp, fun x hx => ?_⟩
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨⟨show 0x5303 < _ by decide, h1, length_sha256 _, length_sha256 _, h2⟩, by simp [Cred.row], show 7 < _ by decide⟩
theorem len_one (v) (ν a : Tok.Bytes) (h1 : ν.length = 32) (h2 : a.length = num(digestBytes)) :
    (Wallet.bytes ⟨v, [⟨inp (cfg pd) plan entry ν, a, [], 7⟩]⟩).length = num(digestBytes + 118) := by
  simp [Wallet.bytes, Rec.encWallet, encList, Rec.encHeld, vecN, be, Cred.row, Inp.token, inp, Token.enc, Token.input, h1, h2,
    plan, length_sha256]
theorem pick_one (ν a : Tok.Bytes) : pick 0x5303 want [(⟨inp (cfg pd) plan entry ν, a, [], 7⟩ : Cred _ _)] =
    (some ⟨inp (cfg pd) plan entry ν, a, [], 7⟩, []) := by
  rw [pick, if_neg (not_not.2 ⟨rfl, show 6 < 7 by decide⟩), if_pos ⟨show 7 < 8 by decide, rfl, rfl⟩]; rfl
theorem len_empty (v) : (Wallet.bytes ⟨v, []⟩).length = 10 := by simp [Wallet.bytes, Rec.encWallet, encList, be]

theorem leaves_bind {Q : Type} {R : Q → Type} {α β} (P : β → Prop) (c : Comp Q R α) (f : α → Comp Q R β) :
    Leaves P (c >>= f) ↔ Leaves (fun a => Leaves P (f a)) c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact forall_congr' ih
  | sample p k ih => exact forall_congr' ih

theorem leaves_pure {Q : Type} {R : Q → Type} {α} (P : α → Prop) (a) : Leaves P (.pure a : Comp Q R α) ↔ P a := Iff.rfl
theorem leaves_coin {Q : Type} {R : Q → Type} {α} (P : α → Prop) (p) :
    Leaves P (Comp.coin p : Comp Q R α) ↔ ∀ a, P a := Iff.rfl
theorem leaves_map {Q : Type} {R : Q → Type} {α β} (P : β → Prop) (c : Comp Q R α) (f : α → β) :
    Leaves P (f <$> c) ↔ Leaves (fun a => P (f a)) c := leaves_bind ..

def Rest (U : ℕ) (b : Bool) (qs : List (MQ (lib pd))) (s : BWorld pd × echo.Clients) : Prop :=
  Leaves (·.1 = b) (drive (g U b) (script qs) s)

theorem rest_cons (U b q qs s) : Rest (pd := pd) U b (q :: qs) s ↔ Leaves (fun o => Rest U b qs (o.1.2, o.2))
    (serve (echo.clients ⊤) (plain (M := M₀) (Leak := Unit) U k₀ b q s.1) s.2) := by
  rw [Rest, script, drive_bind, drive_call, leaves_bind, g, through_serve, leaves_map]; rfl

theorem facts : (cfg pd).kind = k₀ ∧ (cfg pd).sealed = false ∧ (cfg pd).failures = 1 ∧
    (cfg pd).count = 1 ∧ (cfg pd).form = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem facts' : k₀.value = 0x5303 ∧ k₀.outputs = 1 ∧ k₀.tagged = false ∧
    k₀.keyLen = num(digestBytes + 1) ∧ plan.op = 1 ∧ plan.now = 5 ∧ plan.key = some entry ∧ plan.ext = [] ∧
    plan.digest = sha256 chal.enc ∧ Dir.entryOk entry = true ∧ entry.kind = 0x5303 ∧ entry.key = key ∧ key ≠ [] ∧
    Rec.readTimes [] = some [] ∧ text.length ≤ maxList ∧ plan.till = 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, by decide, rfl, text_len.trans (by decide), rfl⟩

theorem length_resp (x) : (resp x).length = num(digestBytes) := List.length_replicate

theorem chunks_one (x : Fin 32 → Byte) : chunks (List.ofFn x) = [List.ofFn x] := by
  simp only [chunks, List.length_ofFn]; simp [List.take_of_length_le]

def tok (ν : Tok.Bytes) (x : Byte) : Tok.Token := ⟨0x5303, ν, sha256 chal.enc, sha256 key, resp x⟩

attribute [local irreducible] sha256 in
theorem tok_wf {ν} (h : ν.length = 32) (x) : (tok ν x).WF :=
  ⟨by simp [tok], h, length_sha256 _, length_sha256 _, length_resp _⟩

open Classical in
/-- The pair is shown, and the test tells the order. -/
theorem last (U b) (ν ν' : Tok.Bytes) (h : ν.length = 32) (h' : ν'.length = 32) (w : BWorld pd) (c)
    (e : w.headers = [some (headerOf (tok ν 0) []), some (headerOf (tok ν' 1) [])]) (e' : w.refs = [key]) :
    Rest U b [] (w, c) := by
  have ha : Pub.Alike w.refs (headerOf (tok ν 0) []) (headerOf (tok ν' 1) []) :=
    ⟨_, _, _, rfl, rfl, tok_wf h 0, tok_wf h' 1, rfl, rfl, rfl, by simp [e']⟩
  rw [Rest, script, drive_map, drive_call, leaves_map, g, through_serve, leaves_map]
  simp only [plain, e, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.join_some, ha, ne_eq, zero_ne_one,
    not_false_eq_true, and_self, if_true]
  refine (leaves_pure ..).2 ?_
  cases b
  · refine decide_eq_false ?_
    rintro ⟨_, ⟨⟩, t, ht, hk, e1, e2⟩
    have := (headerOf_inj (tok_wf h 0) rfl (.inl rfl) ht (by rw [hk]; rfl) (.inl rfl) e1).1
    rw [← this] at e2
    exact absurd e2 (show resp 0 ≠ resp 1 by decide)
  · exact decide_eq_true ⟨_, rfl, _, tok_wf h' 1, rfl, rfl, rfl⟩

attribute [local irreducible] field chal plan goal want text Client.listed inp cfg key entry Client.start sha256 resp media Rest in
set_option maxHeartbeats 1000000 in
theorem wins (U) (hU : 2 ^ 24 ≤ U) (b) : Rest (pd := pd) U b moves ({ wallets := fun _ => [] }, {}) := by
  simp only [moves, session, due, fetch, shows, List.map, List.cons_append, List.nil_append, ev]
  have h0 : 1 ≤ U ∧ 32 ≤ U ∧ num(digestBytes + 118) ≤ U := by omega
  have hl : ∀ x, (resp x).length = num(digestBytes) := length_resp
  have hb : ∀ x : Tok.Bytes, x.length ≤ num(digestBytes + 118) → Pub.ofBytes U (some x) = .bytes x := fun x h => by
    simp [Pub.ofBytes, Option.filter_some, h.trans h0.2.2]
  iterate 40
      rw [rest_cons]
      simp only [plain, List.getElem?_cons_zero, Option.isNone_none, if_true, start_eq, fill_eq]
      simp [performB, Action.bytes, hb, len_empty, len_one, leaves_pure, leaves_coin, leaves_map, leaves_bind, h0, clients,
        Option.filter_some, hl, facts, facts', cfg_ok, -List.ofFn_succ]
      (try intro _)
      try simp [BEvent.typed, BEvent.wallet, BEvent.plain, BEvent.nonces, maxRecord, dec_nil, dec_empty, len_empty, dec_one, len_one, hl,
        chunks_one, -List.ofFn_succ]
      try simp [Client.step, orStop, orRefund, Event.toWallet, Event.toFlag, Event.toBytes, top, pick_one, listed_eq, others, maxHeld, needKey, haveKey,
        Event.toTimes, keyGet, facts, facts', recent, inputs, blinded, responses, signed, refund, finish, add, maxRecord,
        -List.ofFn_succ]
      try simp [enter, Action.ends, -List.ofFn_succ]
  rename_i x y
  refine last U b (List.ofFn x) (List.ofFn y) (List.length_ofFn ..) (List.length_ofFn ..) _ _ ?_ rfl
  simp [Cred.header, Cred.pair, Inp.token, inp, tok, facts, facts', -List.ofFn_succ]

theorem run_leaves {b : Bool} {c : M₀.Prog Bool} (h : Leaves (· = b) c) : M₀.run c = PMF.pure b := by
  induction c with
  | pure a => cases h; exact run_pure' _
  | query q k _ => rcases q with q | q <;> exact q.elim
  | sample p k ih =>
    rw [← Comp.coin_bind, run_coin_bind, funext fun a => ih a (h a)]; exact PMF.bind_const ..

theorem plain_eq (U) (hU : 2 ^ 24 ≤ U) (b) : echo.withClients ⊤ (Prod.fst <$>
    wrap (plain (pd := pd) U k₀ b) (script moves) { wallets := fun _ => [] }) = PMF.pure b := by
  refine run_leaves ?_
  rw [serve_map, serve_wrap, leaves_map, leaves_map, leaves_map]
  exact wins U hU b

/-! ### The same on the Rust -/
open Aeneas Aeneas.Std sylvanite_tokens Cl

def sl (b : Tok.Bytes) (h : b.length ≤ 1000 := by decide +kernel) : Slice U8 :=
  .from (b.map fun x => ⟨x⟩) (by simp; scalar_tac)
def vec (b : Tok.Bytes) (h : b.length ≤ 1000 := by decide +kernel) : V := .from (b.map fun x => ⟨x⟩) (by simp; scalar_tac)
theorem sl_val (b h) : bytesV (sl b h).val = b := by simpa [sl] using bytesV_from b
theorem vec_val (b h) : bytesV (vec b h).val = b := by simpa [vec] using bytesV_from b
theorem vec_len (b h) : (vec b h).val.length = b.length := by simp [vec]

def us (n : ℕ) (h : n < 2 ^ 32 := by decide) : Usize := .ofNatCore n (by scalar_tac)

def cfgR : accept.Config where
  kind := ⟨0x5303#u16, 1#usize, false, num(digestBytes + 1)#usize, us k₀.maxPublicKey, us k₀.minRequest, us k₀.maxRequest, us k₀.response⟩
  issuer := vec [105#8]
  base := vec [105#8]
  request_url := vec []
  key_base := vec []
  origins := none
  cells := .from [⟨vec [111#8], vec []⟩] (by scalar_tac)
  batch := 1#usize
  window := 0#u64
  period := 1#u64
  failures := 1#usize
  sealed := false

theorem cfgR_view : cfgV cfgR = cfg Cl.pd := by
  have : kindV cfgR.kind = k₀ := rfl
  simp only [cfgV, this]
  simp [cfgR, cfg, vec_val, vsV, cellV]

theorem cfgR_ok : val (accept.config_ok cfgR) = some true := by
  rw [config_ok_complete cfgR (cfgR_view ▸ cfg_ok)]; rfl

def evR (e : machine.Event) : UQ := .step 0 e none

def sessionR (x : Byte) : List UQ :=
  [.Bytes (vec []), .Flag true, .Flag true, .Flag true,
    .Reply 200#u16 (vec (media 0)) (vec (resp x) (by simp [resp])), .Flag true, .Flag true, .Flag true,
    .Bytes (vec []), .Flag true].map evR

def dueR : List UQ := .start 0 1#u8 (sl [0#8]) (sl []) 5#u64 ::
  [machine.Event.Bytes (vec []), .Bytes (vec text text_len), .Flag true].map evR
def fetchR : List UQ := [machine.Event.Bytes (vec []), .Bytes (vec []), .Bytes (vec []), .Flag true].map evR
def showsR (n : ℕ) : List UQ :=
  [.start n 0#u8 (sl field) (sl [111#8]) 6#u64, .step n (.Flag true) none, .step n (.Flag true) none]

def movesR : List UQ :=
  .new cfgR 0 :: .new cfgR 0 :: dueR ++ fetchR ++ sessionR 0 ++ showsR 0 ++ dueR ++ sessionR 1 ++ showsR 1

open Classical in
noncomputable def scriptR : List UQ → M₀.Adv UQ (UQ.Ans Unit) Bool
  | [] => (fun r => decide (∃ h ∈ r, ∃ t : Tok.Token, t.WF ∧ t.kind = 0x5303 ∧ h.1 = headerOf t [] ∧ t.auth = resp 1)) <$>
      call (RG := UQ.Ans Unit) (.pair 0 1)
  | q :: qs => call q >>= fun _ => scriptR qs

noncomputable def qV : UQ → MQ L
  | .new c i => .new (cfgV c) i
  | .start n op f o t => .start n op.val (bytesV f.val) (bytesV o.val) t.val
  | .step n e f => .step n (eventV e) f
  | .reveal j => .reveal j
  | .pair j j' => .pair j j'

theorem toModel_script (qs : List UQ) (h : ∀ c i, .new c i ∈ qs → val (accept.config_ok c) = some true) :
    toModel (scriptR qs) = script (qs.map qV) := by
  induction qs with
  | nil => simp [toModel, scriptR, script, trans]
  | cons q qs ih =>
    rw [List.map_cons, script, ← ih fun c i m => h c i (.tail _ m)]
    cases q <;> simp only [toModel, scriptR, wrap_bind, wrap_call, trans, qV]
    case new c i => rw [if_pos (h c i (.head _))]; simp [Comp.map_def]
    all_goals simp [Comp.map_def]

theorem toModel_moves : toModel (scriptR movesR) = script moves := by
  rw [toModel_script _ (by simp [movesR, sessionR, dueR, fetchR, showsR, evR, cfgR_ok])]
  simp [movesR, sessionR, dueR, fetchR, showsR, due, fetch, shows, moves, session, evR, ev, qV, cfgR_view, eventV, vec_val, sl_val]

/-- The Rust clients over `echo` are linked with certainty; on the way, a pair is shown. -/
theorem echo_linked : unlinkAdv echo k₀ ⊤ (scriptR movesR) = 1 := by
  rw [unlinkAdv, rust_eq_plain refined, rust_eq_plain refined, toModel_moves,
    plain_eq _ (by scalar_tac), plain_eq _ (by scalar_tac)]
  simp [adv]

/-- So real and ideal tokens differ for `echo`. -/
theorem echo_not_ideal : ∃ b, echo.withClients ⊤ (realTokens k₀ ⊤ b (scriptR movesR)) ≠
    echo.withClients ⊤ (idealTokens echo k₀ ⊤ (scriptR movesR)) := by
  by_contra h
  push Not at h
  have := echo_linked
  rw [unlinkAdv, ← realTokens, ← realTokens, h, h] at this
  simp [adv] at this

end Sylvanite.Impl.Tok.Un.Toy
