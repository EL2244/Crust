import Sylvanite.Proof.Impl.Tokens.Hosted
import Sylvanite.Witness.Tokens.WholeToy
/-! The game `hosted` of the claim, with engine.rs, the host's rules on time at `slack` 300 and `skew` 3600 and the real MAC,
is won against an interface whose clients take any response of the length of an output as their output. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
set_option linter.unusedSimpArgs false
namespace Sylvanite.Impl.Tok.Wh.Toy
open Sylvanite.Tok Sylvanite.Tok.Client Sylvanite.Tok.Whole Final Final.Model Final.Scheme Pub Final.Cl Un Un.Toy Cl

/-- The calls of `echo` as a Rust interface. -/
def echoI : sylvanite_core.scheme.Scheme Unit Unit Unit Unit Unit where
  validate _ _ _ := .ok (.Ok ())
  shorten _ _ := .ok (.Ok (.new _))
  from_short _ _ _ := .ok (.Ok ())
  blind_coins _ := .ok 0#usize
  blind _ _ _ _ := .ok (.Ok (.new _, ()))
  finalize _ s resp := .ok (if h : resp.val.length = (56#usize).val then .Ok (.from [.make _ resp.val h] (by simp; scalar_tac)) else .Err .Verify, s)
  generate_coins _ := .ok 0#usize
  generate _ _ := .fail .panic
  load _ _ := .fail .panic
  secret_ref _ := .fail .panic
  secret_bytes _ := .fail .panic
  evaluation_key _ := .fail .panic
  blind_evaluate _ _ _ := .fail .panic
  evaluator _ _ := .fail .panic
  eval_ref _ := .fail .panic
  evaluate _ _ _ := .fail .panic
  verify _ _ _ _ := .fail .panic

def echoRuns : Engine.Runs echoI 3#u8 echo fun q => q.elim where
  ck _ _ := True
  st _ _ _ := True
  sk _ _ := False
  ev _ _ := False
  validate _ _ := ⟨_, rfl, fun o h => by cases (PMF.mem_support_pure_iff ..).1 h; exact .some trivial⟩
  stored _ _ := ⟨_, rfl, fun o h => by cases (PMF.mem_support_pure_iff ..).1 h; exact .some trivial⟩
  blind _ _ _ _ _ := ⟨_, rfl, (Engine.draw 0#usize).map (·, ((), some ([], ()))), by rw [PMF.map_comp]; exact PMF.map_id _, by
      rw [PMF.map_comp]; exact PMF.map_const .., fun x h => by
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact ⟨_, rfl, .some ⟨rfl, trivial⟩⟩⟩
  finalize _ _ _ resp _ := ⟨_, _, rfl, fun o h => by
    cases (PMF.mem_support_pure_iff ..).1 h
    by_cases c : resp.val.length = 56 <;> simp [c, Engine.okOf, Engine.bv, bytesV]⟩
  answer _ _ _ _ := nofun
  verify _ _ _ _ _ := nofun

def short₀ (_ : Tok.Bytes) : Comp Empty NoR (Option Tok.Bytes) := pure (some [])
/-- Two stores, one failure a day, one day, an hour. -/
def bounds : Gate.Limits := ⟨2, 1, 0, 1, 3600⟩

/-- The clock stands at the start of the operation. -/
def timed : U64 → List UQ → List Engine.Timed
  | _, [] => []
  | _, .start n op f o t :: qs => (.start n op f o t, t) :: timed t qs
  | t, q :: qs => (q, t) :: timed t qs

open Classical in
noncomputable def scriptT : List Engine.Timed → M₀.Adv Engine.Timed (Engine.Timed.Ans Unit) Bool
  | [] => (fun r : Option (Tok.Bytes × Tok.Bytes) =>
      decide (∃ h ∈ r, ∃ t : Tok.Token, t.WF ∧ t.kind = 0x5303 ∧ h.1 = headerOf t [] ∧ t.auth = resp 1)) <$>
      call (RG := Engine.Timed.Ans Unit) (.pair 0 1, 6#u64)
  | q :: qs => call q >>= fun _ => scriptT qs

variable (mac : Tok.Bytes → Tok.Bytes → Comp Empty NoR Tok.Bytes) (keys : Keys Unit)

def Rest' (b : Bool) (qs : List Engine.Timed) (f : Engine.Host × List (Bool × U64)) (v : View Unit) (s : Gate.Keeper) (w : BWorld Cl.pd)
    (c : echo.Clients) : Prop :=
  Leaves (·.1.1.1.1.1.1 = b) (serve (free echo) (wrap (plain (pd := Cl.pd) Usize.max k₀ b) (wrap Un.trans
    (wrap (Gate.keeper bounds false) (wrap (sealings mac (fun _ => ()) keys)
      (wrap (Engine.front 300 3#u8 mac short₀ k₀) (scriptT qs) f) v) s) ()) w) c)

theorem rest_cons' (b q qs f v s w c) : Rest' mac keys b (q :: qs) f v s w c ↔
    Leaves (fun o => Rest' mac keys b qs o.1.1.1.1.1.2 o.1.1.1.1.2 o.1.1.1.2 o.1.2 o.2)
      (serve (free echo) (wrap (plain (pd := Cl.pd) Usize.max k₀ b) (wrap Un.trans
        (wrap (Gate.keeper bounds false) (wrap (sealings (M := M₀) (Leak := Unit) mac (fun _ => ()) keys)
          (Engine.front 300 3#u8 mac short₀ k₀ q f) v) s) ()) w) c) := by
  simp only [Rest', scriptT, wrap_bind, wrap_call, serve_bind, leaves_bind]

open Classical in
theorem rest_nil' (b f v s) (ν ν' : Tok.Bytes) (h : ν.length = 32) (h' : ν'.length = 32) (w : BWorld Cl.pd) (c)
    (e : w.headers = [some (headerOf (tok ν 0) []), some (headerOf (tok ν' 1) [])]) (e' : w.refs = [key, key]) :
    Rest' mac keys b [] f v s w c := by
  have := left_nil mac keys b v s ν ν' h h' w c e e'
  simp only [Left, scriptR, wrap_map, wrap_call, serve_map, leaves_map, sealings, Shown.fill, UQ.put, pure_bind, wrap_bind, Gate.keeper] at this
  simp only [Rest', scriptT, Engine.front, wrap_map, wrap_call, serve_map, leaves_map, sealings, Shown.fill, UQ.put, pure_bind, wrap_bind,
    Gate.keeper]
  exact this

theorem cfgR_admitted : Engine.admitted 3#u8 k₀ cfgR = some cfgR := by
  obtain ⟨r, er, q⟩ := WP.spec_imp_exists (kind_spec 0x5303#u16)
  obtain ⟨x, rfl, hx⟩ := Option.map_eq_some_iff.1 (q.symm.trans (show kind _ = some k₀ by decide))
  have e : { cfgR with kind := x } = cfgR := by
    have : x = cfgR.kind := by
      have : kindV x = kindV cfgR.kind := hx
      cases x; simp only [kindV, Kind.mk.injEq, ← UScalar.eq_equiv] at this; simp only [cfgR, kind.Kind.mk.injEq] at this ⊢; exact this
    rw [this]
  have w : val (kind.kind cfgR.kind.value) = some (some x) := by simp [cfgR, er, val]
  rw [Engine.admitted, w, Option.join_some, Option.bind_some, e, if_pos ⟨rfl, cfgR_ok, hx⟩]

attribute [local irreducible] field chal Un.Toy.plan goal want Un.Toy.text Client.listed inp cfg key entry Client.start sha256 resp media Rest' cfgR back vz uz in
set_option maxHeartbeats 8000000 in
theorem wins' (b) : Rest' mac keys b (timed 0#u64 (visit 0 0 ++ visit 1 1)) ({}, []) ([], []) {} { wallets := fun _ => [] } {} := by
  simp only [visit, showsR, List.map, List.cons_append, List.nil_append, timed]
  have h0 : 1 ≤ Usize.max ∧ 32 ≤ Usize.max ∧ num(digestBytes + 118) ≤ Usize.max := by scalar_tac
  have hl : ∀ x, (resp x).length = num(digestBytes) := length_resp
  have hb : ∀ x : Tok.Bytes, x.length ≤ num(digestBytes + 118) → Pub.ofBytes Usize.max (some x) = .bytes x := fun x h => by
    simp [Pub.ofBytes, Option.filter_some, h.trans h0.2.2]
  have hf : cfgR.failures.val = 1 ∧ cfgR.sealed = false := by unfold cfgR; exact ⟨rfl, rfl⟩
  have hk : key.length = num(digestBytes + 1) := by unfold key; rfl
  have hu : Un.Toy.plan.url = [105#8, 47#8] := by unfold Un.Toy.plan; rfl
  have hc : ConfigOk (cfgV cfgR) ∧ (cfgV cfgR).kind = k₀ := cfgR_view ▸ ⟨Un.Toy.cfg_ok, facts.1⟩
  have ho : Tok.ofBytes (some []) = .Bytes (vec []) := by simp [Tok.ofBytes, toVec, vec]
  iterate 42
      rw [rest_cons']
      simp [Engine.front, cfgR_admitted, Engine.ended, Engine.Timely, Engine.counts, Engine.offer, Engine.supply, short₀, Engine.Stale, hon, alone, ho,
        -wrap_map, -wrap_call]
      simp only [sealings, Shown.fill, UQ.put, List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind, wrap_bind, wrap_call, wrap_map,
        Gate.keeper, Gate.answer]
      simp [bounds, hf, Un.trans, cfgR_ok, ho, vz_val, sizes, show bytesV [] = [] from rfl]
      simp only [plain, if_pos hc, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.isNone_none, if_true]
      try simp only [cfgR_view, sl_val, start_eq, fill_eq, ofBytes_view, hb, List.length_nil, Nat.zero_le]
      try simp [ho, show bytesV [] = [] from rfl]
      try simp only [eventV, vec_val, errV]
      try simp [vec_val, vec_len, start_eq, fill_eq, performB, Action.bytes, hb, len_empty, len_one, leaves_pure, leaves_coin, leaves_map, leaves_bind, h0, clients, free,
        Option.filter_some, hl, facts, facts', Un.Toy.cfg_ok, -List.ofFn_succ]
      (try intro _)
      try simp [BEvent.typed, BEvent.wallet, BEvent.plain, BEvent.nonces, maxRecord, dec_nil, dec_empty, len_empty, dec_one, len_one, hl,
        chunks_one, -List.ofFn_succ]
      try simp [Client.step, orStop, orRefund, Event.toWallet, Event.toFlag, Event.toBytes, top, pick_one, listed_eq, others, maxHeld, needKey, haveKey,
        Event.toTimes, keyGet, facts, facts', recent, inputs, blinded, responses, signed, refund, finish, add, maxRecord,
        -List.ofFn_succ]
      try simp [enter, Action.ends, seeB, Pub.redact, Action.bytes, View.note, Shown.note, back_read0, back_list, back_count, back_swap0, back_read1, back_read2, back_read3,
        back_swap1, back_swap2, back_random, back_blind, back_header, back_swap3, back_get, back_validate, back_post, back_finalize, hf, hk, hl, hu, sizes, leaves_pure,
        Engine.Host.saw, Engine.asks, -List.ofFn_succ]
  rename_i x y
  refine rest_nil' mac keys b _ _ _ (List.ofFn x) (List.ofFn y) (List.length_ofFn ..) (List.length_ofFn ..) _ _ ?_ rfl
  simp [Cred.header, Cred.pair, Inp.token, inp, tok, facts, facts']

/-- Two clients at their own stores are linked with certainty, within the limits that the claim allows. -/
theorem echo_linked_hosted {O} [Hashing O] : (3000 + 2 * 300 ≤ bounds.skew ∧ bounds.skew ≤ 3600) ∧ ∀ b,
    Engine.hosted (M := M₀) (Leak := Unit) bounds 300 echoI 3#u8 (fun _ => ()) k₀ b (scriptT (timed 0#u64 (visit 0 0 ++ visit 1 1))) = PMF.pure b :=
  ⟨by decide, fun b => by
    rw [Engine.joins (S := echo) (H := fun q => q.elim) (mac := fun k m => pure (macWith O k m)) (short := short₀) (fun q => q.elim) ⟨echoRuns⟩
      (fun _ _ _ _ => ⟨_, rfl, rfl⟩) (fun _ _ => rfl) (by decide), game, rust_eq_plain refined]
    refine run_leaves ?_
    simp only [toModel, armed, Gate.kept, Engine.fronted, wrap_bind, wrap_map, wrap_coin, serve_bind, serve_map, serve_coin, leaves_map,
      leaves_bind, leaves_coin]
    exact fun keys => wins' _ keys b⟩

end Sylvanite.Impl.Tok.Wh.Toy
