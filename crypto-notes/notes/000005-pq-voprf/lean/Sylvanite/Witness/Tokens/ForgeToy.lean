import Sylvanite.Proof.Impl.Tokens.Forge
import Sylvanite.Proof.Impl.Tokens.Redeem
/-! The forging game is won against an OPRF that accepts every output, a token is spent twice if the store forgets,
and it is accepted again once its key's not-after time is raised. -/
open Aeneas Aeneas.Std sylvanite_tokens ENNReal
namespace Sylvanite.Impl.Tok.Toy
set_option maxRecDepth 8000
open Sylvanite.Tok
open Sylvanite.Comp hiding pure
open Final hiding Bytes
open Final.Model

def ref8 : List U8 := 3#u8 :: List.replicate num(digestBytes) 0#u8

def k₀ : Kind := kinds.head (by decide)

/-- `verify` accepts everything, and every request is answered with zeros. -/
noncomputable abbrev weak : Scheme Empty (fun _ => Unit) Unit where
  SK := Unit
  CK := Unit
  St := Unit
  nOut := 1
  out := .pure []
  seed := .pure []
  master := .pure []
  derive _ _ := pure []
  keyGen _ := pure ((), some ((), []))
  secret _ := []
  ref _ := bytesV ref8
  blindEval _ _ _ := pure ((), some (List.replicate k₀.response 0))
  evaluate _ _ _ := pure ((), none)
  verify _ _ _ _ := pure ((), true)
  upkeep _ := pure ((), none)
  reqId := id
  validate _ _ := pure ((), none)
  shorten _ := pure none
  stored _ _ := pure ((), none)
  cref _ := []
  blind _ _ _ := pure ((), none)
  finalize _ _ := pure (((), none), ())
  fn _ _ _ _ := pure none

variable {M₀ : Model Empty fun _ => Unit} {m : M₀.σ}

def size (n : ℕ) (h : n ≤ UScalar.cMax .Usize := by decide) : Usize := Usize.ofNat n h
@[simp] theorem size_val (n h) : (size n h).val = n := by simp [size]
def rk : kind.Kind := ⟨0x5303#u16, 1#usize, false, num(digestBytes + 1)#usize, size k₀.maxPublicKey, size k₀.minRequest,
  size k₀.maxRequest, size k₀.response⟩
theorem rk_v : kindV rk = k₀ := by simp only [kindV, rk, size_val]; decide
theorem k₀_mem : k₀ ∈ kinds := List.head_mem _
theorem k₀_value : k₀.value = 0x5303 := rfl
def entry (na : U64) : directory.Entry := ⟨0x5303#u16, .from ref8 (by simp [ref8]; scalar_tac), 0#u64, na⟩
def site (na : U64) : origin.Origin := ⟨rk, .from [97#u8] (by simp; scalar_tac), .new _,
  .from [entry na] (by simp; scalar_tac), .new _, 0#u64, .repeat _ 0#u8⟩
def chal : Challenge := ⟨0x5303, [97], [], []⟩
def tok : Token := ⟨0x5303, List.replicate 32 0, sha256 chal.enc, sha256 (bytesV ref8), List.replicate num(digestBytes) 0⟩
def zero : Nonce := .repeat _ 0#u8

attribute [local irreducible] sha256

theorem tok_wf : tok.WF := ⟨by decide, rfl, length_sha256 _, length_sha256 _, rfl⟩

theorem field_len : ((headerOf tok []).map fun x => (⟨x⟩ : U8)).length ≤ Usize.max := by
  have := b64_length_le tok.enc
  simp [headerOf, extText, ascii, tok_wf.length_enc] at this ⊢; scalar_tac

def field : Slice U8 := .from _ field_len

variable {𝒪 : Bytes → Block} [Hashing 𝒪]

theorem site_v (na) : originV (site na) = ⟨k₀, [97], [], [⟨0x5303, bytesV ref8, 0, na.val⟩], [], 0,
    keyed (bytesV zero.val)⟩ := by
  simp [originV, site, entry, entryV, rk_v, zero]

theorem site_wf {na : U64} (h : 0 < na.val) : (originV (site na)).WF := by
  rw [site_v]
  have c : chal.WF := ⟨by decide, ⟨by decide, by decide +kernel⟩, by decide, .inl rfl, .inl rfl, by decide⟩
  have k : kind 0x5303 = some k₀ ∧ (bytesV ref8).head? = some (BitVec.ofNat 8 (0x5303 % 16)) := by decide +kernel
  refine ⟨c, by simp, ?_, rfl, length_keyed _⟩
  simpa using ⟨⟨k₀, k.1, rfl⟩, k.2, h, na.hBounds⟩

theorem site_claim {na now : U64} (h : now.val < na.val) : ∃ c, claim (site na) field now = some (.Ok c) ∧
    c.key = 0#usize ∧ c.nonce = zero ∧ c.expires = na ∧ bytesV c.info.val = [] ∧ bytesV c.input.val = tok.input := by
  obtain ⟨c, c0, c1, c2, c3, -, c5, -⟩ := redeem_correct (site na) field now (site_wf (by omega))
    (rk_v ▸ k₀_mem : kindV rk ∈ kinds) tok_wf (ext := []) (i := 0) (by rw [field, Slice.from_val]; exact bytesV_mk _)
    (by rw [site_v]; exact ⟨rfl, rfl, _, rfl, ⟨rfl, ⟨Nat.zero_le _, h⟩, rfl⟩, 0, by omega, rfl, rfl⟩)
  rw [site_v] at c1
  obtain ⟨-, -, e, he, -, back, -, -, ex⟩ := c1
  have k0 : c.key.val = 0 := by simpa using (List.getElem?_eq_some_iff.1 he).1
  rw [k0] at he
  obtain rfl : _ = e := Option.some.inj he
  have hna : na.val < 2 ^ 64 := na.hBounds
  refine ⟨c, c0, UScalar.eq_of_val_eq k0, ?_, UScalar.eq_of_val_eq ?_, c2, c3⟩
  · rw [Array.eq_iff, ← bytesV_inj, c5]; rfl
  · rw [ex]; simp [Origin.endAt]; omega

abbrev srv₁ (m : M₀.σ) : weak.Servers × M₀.σ := ({ keys := [some ((), [])] }, m)

omit [Hashing 𝒪] in
theorem run_ask' {q t r t'} (h : srvH weak M₀ (.inr q) t = PMF.pure (r, t')) (s : Ledger) :
    (ask (M := M₀) weak q s).run (srvH weak M₀) t = PMF.pure ((r, { s with book := weak.note s.book q r }), t') := by
  simp [Sylvanite.Tok.ask, Scheme.noted, call, h, PMF.pure_map]

omit [Hashing 𝒪] in
theorem srv_check {t x y} : srvH weak M₀ (.inr (.check 0 t x y)) (srv₁ m) = PMF.pure (([()], true), (srv₁ m)) := by
  simp [srvH, Scheme.servers, Scheme.onKey, weak, PMF.pure_map]

omit [Hashing 𝒪] in
theorem srv_key : srvH weak M₀ (.inr (.key none)) ({}, m) = PMF.pure (([()], some ([], bytesV ref8)), (srv₁ m)) := by
  simp [srvH, Scheme.servers, Scheme.newSeed, weak, PMF.pure_map]

omit [Hashing 𝒪] in
theorem wrap_call {σ α} (k : ∀ q : FQ, σ → M₀.Adv Srv (Srv.Ans Unit) (q.Ans Unit × σ)) (q f s) :
    wrap (α := α) k (call q >>= f) s = k q s >>= fun o => wrap k (f o.1) o.2 := by
  simp [wrap, call]

theorem run_redeem {na now : U64} (h : now.val < na.val) (s : Ledger) (hr : s.refs = [some (bytesV ref8)]) {st}
    (hs : (s.stores 0).insert zero na now [] = some (.Ok (), st)) :
    ∃ b a ch, ∀ m : M₀.σ, b.cnt = s.book.cnt ∧ b.corrupt = s.book.corrupt ∧ b.given = s.book.given ∧
    (tokenServers (M := M₀) weak k₀ (fun _ => 0) (.redeem (site na) field now [] false) s).run (srvH weak M₀) (srv₁ m) =
      PMF.pure ((([()], none), { s with
        book := b, stores := Function.update s.stores 0 st, challenges := ch
        redeemed := ⟨0, 0, [], tok.input, a, na.val, na.val⟩ :: s.redeemed }), (srv₁ m)) := by
  obtain ⟨c, c0, c1, c2, c3, c4, c5⟩ := site_claim h
  obtain ⟨b, b1, b2⟩ := val_of_spec (origin_ok_spec (site na))
  obtain rfl := b2.2 (site_wf (by omega))
  have k1 : kindV (site na).kind ∈ kinds := (rk_v ▸ k₀_mem : kindV rk ∈ kinds)
  have ke : (site na).keys.val[c.key.val]? = some (entry na) := by simp [c1, site]
  have ow (b) : Ledger.owner { s with book := b } k₀ (entry na) = some 0 := by simp [Ledger.owner, entry, k₀_value, hr]
  refine ⟨weak.note s.book (.check 0 [] tok.input (bytesV c.auth.val)) ([()], true), bytesV c.auth.val,
    inForce (site na) now ++ s.challenges, fun m => ⟨rfl, rfl, rfl, ?_⟩⟩
  simp only [tokenServers, b1, k1, c0, ke, Option.bind_some, ow s.book, verdict, c2, c3, c4, c5]
  rw [if_neg (by simp), run_bind, c4, c5, run_ask' srv_check]
  simp [hs, ow]
  rfl

def boot : Restart := ⟨zero, [], fun _ _ => 0#u8⟩
def st₀ : Store := ⟨some ⟨zero, 0#u64, .new _⟩, {}⟩

/-- A key, an open store, and then `B`. -/
noncomputable def start (B : M₀.Adv FQ (FQ.Ans Unit) Unit) : M₀.Adv FQ (FQ.Ans Unit) Unit := do
  let _ ← call (RG := FQ.Ans Unit) (.srv (.key none))
  let _ ← call (RG := FQ.Ans Unit) (.restart 0 boot)
  B

noncomputable def spend (na now : U64) : M₀.Adv FQ (FQ.Ans Unit) Unit := do
  let _ ← call (RG := FQ.Ans Unit) (.redeem (site na) field now [] false)

noncomputable def led₁ : Ledger :=
  { book := { keys := 1 }, refs := [some (bytesV ref8)], stores := Function.update (fun _ => Store.empty) 0 st₀ }

theorem real_start (B : M₀.Adv FQ (FQ.Ans Unit) Unit)
    (h : ∀ q : FQ, Ledger → M₀.Adv Srv (Srv.Ans Unit) (q.Ans Unit × Ledger) := tokenServers weak k₀ fun _ => 0)
    (h1 : h (.srv (.key none)) = tokenServers weak k₀ (fun _ => 0) _ := by rfl)
    (h2 : h (.restart 0 boot) = tokenServers weak k₀ (fun _ => 0) _ := by rfl) :
    weak.real (Prod.snd <$> wrap h (start B) {}) =
    M₀.init.bind fun m => ((wrap h B led₁).run (srvH weak M₀) (srv₁ m)).map (·.1.2) := by
  have : Store.empty.restart boot = some st₀ := by
    simp [Store.restart, Store.empty, boot, spent.new, val_ok, Disk.loadAll, st₀, Disk.crash]
  rw [real_eq]
  congr 1; funext m
  rw [start, wrap_call, run_map, run_bind, h1]
  simp only [tokenServers, run_map, run_ask' srv_key, PMF.pure_map, PMF.pure_bind]
  rw [wrap_call, run_bind, h2]
  simp only [tokenServers, this, pure_def, run_pure, PMF.pure_bind, PMF.map_comp]
  rfl

omit [Hashing 𝒪] in
theorem two_inserts : ∃ st₁ st₂, st₀.insert zero 100#u64 1#u64 [] = some (.Ok (), st₁) ∧
    st₁.insert zero 10000#u64 5000#u64 [] = some (.Ok (), st₂) := by
  obtain ⟨⟨r, m, d⟩, a, b, -, -, c, -, e⟩ := val_of_spec (insert_spec ⟨zero, 0#u64, .new _⟩ ({}, []) zero 100#u64 1#u64
    ⟨by simp, by simp, .inl rfl⟩)
  obtain rfl : r = .Ok () := e rfl ⟨by simp, by simp⟩ (by simp [Unspent]) (by simp) (by simp)
  obtain ⟨-, -, -, g, -⟩ := c rfl
  obtain ⟨⟨r', m', d'⟩, a', -, -, -, -, -, e'⟩ := val_of_spec (insert_spec m (d.1, []) zero 10000#u64 5000#u64 b)
  obtain rfl : r' = .Ok () := by
    refine e' rfl ⟨by have := g.len; simp at this; omega, fun l hl => ?_⟩ (fun l hl h => ?_) ?_ (by simp)
    · have := g.size 0 (by simp) l hl; omega
    · rcases g.items l hl _ h with h | ⟨-, h⟩
      · simp [Held] at h
      · simp [h]
    · rcases g.dropped with h | h
      · simp [h]
      · simp [U64.max_eq] at h
  exact ⟨⟨some m, d.1⟩, ⟨some m', d'.1⟩, by simp [Store.insert, st₀, a], by simp [Store.insert, a']⟩

theorem weak_forged : forgeAdv (M := M₀) weak k₀ (fun _ => 0) (start (spend 100#u64 1#u64)) = 1 := by
  obtain ⟨st₁, -, h, -⟩ := two_inserts
  obtain ⟨b, a, ch, e⟩ := run_redeem (M₀ := M₀) (na := 100#u64) (now := 1#u64) (by simp) led₁ rfl
    (st := st₁) (by simpa [led₁] using h)
  rw [forgeAdv, ledger, real_start, pr_bind_ex, ex_congr _ (g := fun _ => 1), ex_const]
  intro m _
  obtain ⟨b1, b2, b3, e⟩ := e m
  simp only [spend, wrap, call, sim_bind, sim_ask, run_bind, e, PMF.pure_bind, sim_pure, pure_def, run_pure,
    PMF.pure_map, pr_eq_ex, ex_pure]
  refine if_pos (Or.inr (.inl ⟨0, [], ?_⟩))
  simp [Ledger.honest, b1, b2, b3, led₁, List.pwFilter]

theorem again_if_raised : Pr (ledger (M := M₀) weak k₀ (fun _ => 0)
    (start (do spend 100#u64 1#u64; spend 10000#u64 5000#u64))) (·.redeemed.map (·.input) = [tok.input, tok.input]) = 1 := by
  obtain ⟨st₁, st₂, h, h'⟩ := two_inserts
  obtain ⟨b, a, ch, e⟩ := run_redeem (M₀ := M₀) (na := 100#u64) (now := 1#u64) (by simp) led₁ rfl
    (st := st₁) (by simpa [led₁] using h)
  obtain ⟨b', a', ch', e'⟩ := run_redeem (M₀ := M₀) (na := 10000#u64) (now := 5000#u64) (by simp)
    { led₁ with book := b, stores := Function.update led₁.stores 0 st₁, challenges := ch
                redeemed := ⟨0, 0, [], tok.input, a, (100#u64).val, (100#u64).val⟩ :: led₁.redeemed } rfl (st := st₂) (by simpa using h')
  rw [ledger, real_start, pr_bind_ex, ex_congr _ (g := fun _ => 1), ex_const]
  intro m _
  obtain ⟨-, -, -, e⟩ := e m
  obtain ⟨-, -, -, e'⟩ := e' m
  simp only [spend, wrap, call, sim_bind, sim_ask, run_bind, e, e', PMF.pure_bind, sim_pure, pure_def, run_pure,
    PMF.pure_map, pr_eq_ex, ex_pure]
  exact if_pos (by simp [led₁])

/-- The servers with a store that forgets each token. -/
noncomputable def forgetful : ∀ q : FQ, Ledger → M₀.Adv Srv (Srv.Ans Unit) (q.Ans Unit × Ledger)
  | .redeem o f now fs b, s => (fun r => (r.1, { r.2 with stores := s.stores })) <$>
      tokenServers weak k₀ (fun _ => 0) (.redeem o f now fs b) s
  | q, s => tokenServers weak k₀ (fun _ => 0) q s

theorem twice_if_forgetful : Pr (weak.real (M := M₀) (Prod.snd <$> wrap forgetful
    (start (do spend 100#u64 1#u64; spend 100#u64 1#u64)) {})) Ledger.Twice = 1 := by
  obtain ⟨st₁, -, h, -⟩ := two_inserts
  obtain ⟨b, a, ch, e⟩ := run_redeem (M₀ := M₀) (na := 100#u64) (now := 1#u64) (by simp) led₁ rfl
    (st := st₁) (by simpa [led₁] using h)
  obtain ⟨b', a', ch', e'⟩ := run_redeem (M₀ := M₀) (na := 100#u64) (now := 1#u64) (by simp)
    { led₁ with book := b, challenges := ch
                redeemed := ⟨0, 0, [], tok.input, a, (100#u64).val, (100#u64).val⟩ :: led₁.redeemed } rfl (st := st₁)
    (by simpa [led₁] using h)
  rw [real_start _ forgetful, pr_bind_ex, ex_congr _ (g := fun _ => 1), ex_const]
  intro m _
  obtain ⟨-, -, -, e⟩ := e m
  obtain ⟨-, -, -, e'⟩ := e' m
  simp only [spend, wrap, call, sim_bind, sim_ask, run_bind, forgetful, run_map, e, e', PMF.pure_bind, sim_pure,
    pure_def, run_pure, PMF.pure_map, pr_eq_ex, ex_pure]
  exact if_pos (by simp [Ledger.Twice])

/-- The token was charged to nobody. -/
theorem weak_uncharged : Pr (ledger (M := M₀) weak k₀ (fun _ => 0) (start (spend 100#u64 1#u64)))
    (fun s => s.charged < s.honest.length) = 1 := by
  obtain ⟨st₁, -, h, -⟩ := two_inserts
  obtain ⟨b, a, ch, e⟩ := run_redeem (M₀ := M₀) (na := 100#u64) (now := 1#u64) (by simp) led₁ rfl
    (st := st₁) (by simpa [led₁] using h)
  rw [ledger, real_start, pr_bind_ex, ex_congr _ (g := fun _ => 1), ex_const]
  intro m _
  obtain ⟨b1, b2, b3, e⟩ := e m
  simp only [spend, wrap, call, sim_bind, sim_ask, run_bind, e, PMF.pure_bind, sim_pure, pure_def, run_pure,
    PMF.pure_map, pr_eq_ex, ex_pure]
  exact if_pos (by simp [Ledger.honest, b2, b3, led₁, List.pwFilter])

/-! ### A request that is answered -/

variable (z : Bytes) (hz : z.length = k₀.minRequest)

def req : Request := ⟨k₀, (sha256 (bytesV ref8))[31]'(by simp [length_sha256]), z, []⟩

omit [Hashing 𝒪] in
include hz in
theorem req_wf : (req z).WF := ⟨k₀_mem, hz.ge, hz.le.trans (by decide : k₀.minRequest ≤ k₀.maxRequest), rfl⟩

omit [Hashing 𝒪] in
include hz in
theorem body_len : ((req z).enc.map fun x => (⟨x⟩ : U8)).length ≤ Usize.max := by
  have : k₀.minRequest < 2 ^ 20 := by decide
  have : (varint k₀.minRequest).length ≤ 8 := by decide
  have : (be 2 k₀.value).length = 2 := by decide
  simp only [Request.enc, req, vecVar, List.length_map, List.length_append, hz,
    List.length_singleton, List.length_nil]
  scalar_tac

def post : FQ := .issue (.from [entry 100#u64] (by simp; scalar_tac)) (.new _) 0#u8 (.from _ (body_len z hz)) 1#u64
  (fun _ => none) (fun _ => false) true

omit [Hashing 𝒪] in
theorem srv_eval {t x} : srvH weak M₀ (.inr (.eval 0 t x)) (srv₁ m) =
    PMF.pure (([()], some (List.replicate k₀.response 0)), (srv₁ m)) := by
  simp [srvH, Scheme.servers, Scheme.onKey, weak, PMF.pure_map]

noncomputable def led₂ : Ledger :=
  { led₁ with charged := 1, book := led₁.book.answer (0, [], z) }

theorem run_post : (tokenServers (M := M₀) weak k₀ (fun _ => 0) (post z hz) led₁).run (srvH weak M₀) (srv₁ m) =
    PMF.pure ((([()], 200, List.replicate k₀.response 0), led₂ z), srv₁ m) := by
  have wf : ∀ e ∈ entriesV [entry 100#u64], e.WF := by simpa [originV, site] using (site_wf (na := 100#u64) (by simp)).keys
  obtain ⟨b, b1, b2⟩ := val_of_spec (keys_ok_spec (.from [entry 100#u64] (by simp; scalar_tac)))
  obtain rfl := b2.2 ⟨wf, rfl, by simp [entriesV]⟩
  have sh : Short (Slice.from [entry 100#u64] (by simp; scalar_tac)).val := short_of_ok wf
  have bv : bytesV (Slice.from _ (body_len z hz)).val = (req z).enc := by rw [Slice.from_val]; exact bytesV_mk _
  obtain ⟨p, p1, p2⟩ := (plan_iff _ (.new _) 0#u8 (.from _ (body_len z hz)) 1#u64 sh (by simp) 0).2
    ⟨req z, req_wf z hz, bv, rfl, rfl, ⟨_, rfl, rfl, by simp [Entry.ValidAt, entryV, entry], by simp [req, entryV, entry]⟩, by simp⟩
  obtain ⟨_, q1, q2⟩ := val_of_spec (plan_spec _ (.new _) 0#u8 (.from _ (body_len z hz)) 1#u64 sh)
  obtain rfl := Option.some.inj (p1.symm.trans q1)
  have c := q2.parsed
  rw [if_neg (by simp)] at c
  obtain ⟨r, i, c1, c2, c3, c4, -⟩ := c
  have rq : requestV r = req z := request_inj c3 (req_wf z hz) (c4.symm.trans bv)
  have i0 : i.val = 0 := by simpa [c2, keysV] using p2
  have ch : p.charge.val = 1 := by rw [q2.charged]; simp [c1, c2, keysV, charge, rq, req]; rfl
  have rl : k₀.response ≤ Usize.max := by have : k₀.response < 2 ^ 20 := by decide
                                          scalar_tac
  have rr : r.kind.response.val = k₀.response := congrArg (·.kind.response) rq
  have tv : toVec (List.replicate k₀.response 0) = some (.from
      ((List.replicate k₀.response (0 : Byte)).map fun x => ⟨x⟩) (by simpa using rl)) := dif_pos (by simpa using rl)
  obtain ⟨⟨x, y⟩, y1, y2⟩ := val_of_spec (reply_spec p (.from [.Done (.from
    ((List.replicate k₀.response (0 : Byte)).map fun x => ⟨x⟩) (by simpa using rl))] (by simp; scalar_tac)) q2 (by simp [c1]))
  rw [Slice.from_val, reply_done q2 (by simp) _ (by simp [c1, rr])] at y2
  have ex : bytesV r.extensions.val = [] := congrArg (·.ext) rq
  have bl : bytesV r.blinded.val = z := congrArg (·.blinded) rq
  have ow (s : Ledger) (h : s.refs = led₁.refs) : s.owner k₀ (entry 100#u64) = some 0 := by
    simp [Ledger.owner, entry, k₀_value, h, led₁]
  have one : 1 ≤ Usize.max := by scalar_tac
  simp only [post, tokenServers, b1, p1, c1, c2, List.zip_cons_cons, List.zip_nil_right, answers, Option.bind_some, i0,
    Slice.from_val, List.getElem?_cons_zero, ch]
  rw [if_neg (by simp), if_neg (by simp), ow _ (by rfl), ex, bl]
  simp only [run_bind, run_ask' srv_eval, PMF.pure_bind, pure_def, run_pure, toAnswer, tv, toSlice,
    Option.elim_some, Bool.false_eq_true, if_false, List.length_singleton, one, dif_pos, Option.bind_some, y1]
  obtain ⟨z1, z2⟩ : x.val = 200 ∧ bytesV y.val = _ := Prod.mk.inj y2
  rw [z1, z2, alloc.vec.Vec.from_val, bytesV_mk]
  simp [led₂, led₁, Scheme.note]

/-- Any request of the least length is answered with status 200, one token is accepted, and nothing is won. -/
theorem issued_accepted : Pr (ledger (M := M₀) weak k₀ (fun _ => 0)
    (start (do let r ← call (RG := FQ.Ans Unit) (post z hz); if r.2.1 = 200 then spend 100#u64 1#u64)))
    (fun s => s.charged = 1 ∧ s.honest.length = 1 ∧ ¬ (s.panicked ∨ s.Over k₀ ∨ s.Twice)) = 1 := by
  obtain ⟨st₁, -, h, -⟩ := two_inserts
  obtain ⟨b, a, ch, e⟩ := run_redeem (M₀ := M₀) (na := 100#u64) (now := 1#u64) (by simp) (led₂ z) rfl
    (st := st₁) (by simpa [led₂, led₁] using h)
  rw [ledger, real_start, pr_bind_ex, ex_congr _ (g := fun _ => 1), ex_const]
  intro m _
  obtain ⟨b1, b2, b3, e⟩ := e m
  rw [wrap_call, run_bind, run_post]
  erw [PMF.pure_bind]
  simp only [spend, wrap, call, sim_bind, sim_ask, run_bind, e, PMF.pure_bind, sim_pure, pure_def, run_pure,
    PMF.pure_map, pr_eq_ex, ex_pure, if_true]
  refine if_pos ?_
  have t : k₀.tagged = false ∧ k₀.outputs = 1 := by decide
  simp [Ledger.honest, Ledger.Over, Ledger.Twice, b1, b2, b3, led₂, led₁, List.pwFilter, Book.answer, t,
    List.countP_cons]

end Sylvanite.Impl.Tok.Toy
