import Sylvanite.Proof.Impl.Tokens.WholeSwap
import Sylvanite.Witness.Tokens.UnlinkToy
/-! The ungated game can be won against the scheme `echo`: the keeper and the MAC layer let two sessions through. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
set_option linter.unusedSimpArgs false
namespace Sylvanite.Impl.Tok.Wh.Toy
open Sylvanite.Tok Sylvanite.Tok.Client Sylvanite.Tok.Whole Final Final.Model Final.Scheme Pub Final.Cl Un Un.Toy Cl

def vz (b : Tok.Bytes) : V := (toVec b).getD (.new _)
def uz (n : ℕ) : Usize := if h : n < 2 ^ 32 then us n h else 0#usize
theorem vz_val {b : Tok.Bytes} (h : b.length < 2 ^ 32) : bytesV (vz b).val = b := by
  rw [vz, toVec, dif_pos (by scalar_tac)]; simpa using bytesV_from b
theorem uz_val {n} (h : n < 2 ^ 32) : (uz n).val = n := by rw [uz, dif_pos h]; rfl

variable {u x y : Tok.Bytes} {n : ℕ}
theorem back_of {a z} (h : actionV a = z) : back z = a := h ▸ back_view a
theorem back_read0 : back (.read 0) = .Read 0#u8 := back_of rfl
theorem back_list : back .list = .List := back_of rfl
theorem back_count : back (.count 1) = .Count 1#usize := back_of rfl
theorem back_swap0 (h : x.length < 2 ^ 32) : back (.swap 0 [] x) = .Swap 0#u8 (.new _) (vz x) :=
  back_of (by simp [actionV, vz_val h])
theorem back_read1 : back (.read 1) = .Read 1#u8 := back_of rfl
theorem back_read2 : back (.read 2) = .Read 2#u8 := back_of rfl
theorem back_read3 : back (.read 3) = .Read 3#u8 := back_of rfl
theorem back_swap1 : back (.swap 1 [] []) = .Swap 1#u8 (.new _) (.new _) := back_of rfl
theorem back_swap2 : back (.swap 2 [] []) = .Swap 2#u8 (.new _) (.new _) := back_of rfl
theorem back_swap3 (h : x.length < 2 ^ 32) : back (.swap 3 [] x) = .Swap 3#u8 (.new _) (vz x) :=
  back_of (by simp [actionV, vz_val h])
theorem back_get (h : u.length < 2 ^ 32) (h' : n < 2 ^ 32) : back (.get u n) = .Get (vz u) (uz n) :=
  back_of (by simp [actionV, vz_val h, uz_val h'])
theorem back_validate (h : x.length < 2 ^ 32) : back (.validate x []) = .Validate (vz x) (.new _) :=
  back_of (by simp [actionV, vz_val h])
theorem back_random : back (.random 32) = .Random 32#usize := back_of rfl
theorem back_blind : back (.blind [] []) = .Blind (.new _) (.new _) := back_of rfl
theorem back_post (h : u.length < 2 ^ 32) (hx : x.length < 2 ^ 32) (h' : n < 2 ^ 32) :
    back (.post u 0 x n) = .Post (vz u) 0#u8 (vz x) (uz n) := back_of (by simp [actionV, vz_val h, vz_val hx, uz_val h'])
theorem back_finalize (h : x.length < 2 ^ 32) : back (.finalize x) = .Finalize (vz x) :=
  back_of (by simp [actionV, vz_val h])
theorem back_header : back (.header []) = .Header (.new _) := back_of rfl

/-- One object at its own store; the refund is made to fail. -/
def visit (n : ℕ) (x : Byte) : List UQ :=
  .new cfgR (3 * n) :: .start n 1#u8 (sl [0#8]) (sl []) 5#u64 ::
    [machine.Event.Bytes (vec []), .Bytes (vec Un.Toy.text text_len), .Flag true, .Bytes (vec []), .Bytes (vec []), .Bytes (vec []), .Flag true, .Flag true,
      .Flag true, .Flag true, .Flag true, .Reply 200#u16 (vec (media 0)) (vec (resp x) (by simp [resp])), .Flag true,
      .Flag true, .Flag true].map (.step n · none) ++ .step n (.Flag true) (some false) :: showsR n

def limits : Gate.Limits := ⟨2, 1, 0, 1, 0⟩

variable (mac : Tok.Bytes → Tok.Bytes → Comp Empty NoR Tok.Bytes) (keys : Keys Unit)

def Left (b : Bool) (qs : List UQ) (v : View Unit) (s : Gate.Keeper) (w : BWorld Cl.pd) (c : echo.Clients) : Prop :=
  Leaves (·.1.1.1.1.1 = b) (serve (free echo) (wrap (plain (pd := Cl.pd) Usize.max k₀ b) (wrap Un.trans
    (wrap (Gate.keeper limits false) (wrap (sealings mac (fun _ => ()) keys) (scriptR qs) v) s) ()) w) c)

theorem left_cons (b q qs v s w c) : Left mac keys b (q :: qs) v s w c ↔
    Leaves (fun o => Left mac keys b qs o.1.1.1.1.2 o.1.1.1.2 o.1.2 o.2)
      (serve (free echo) (wrap (plain (pd := Cl.pd) Usize.max k₀ b) (wrap Un.trans
        (wrap (Gate.keeper limits false) (sealings (M := M₀) (Leak := Unit) mac (fun _ => ()) keys q v) s) ()) w) c) := by
  simp only [Left, scriptR, wrap_bind, wrap_call, serve_bind, leaves_bind]

open Classical in
theorem left_nil (b v s) (ν ν' : Tok.Bytes) (h : ν.length = 32) (h' : ν'.length = 32) (w : BWorld Cl.pd) (c)
    (e : w.headers = [some (headerOf (tok ν 0) []), some (headerOf (tok ν' 1) [])]) (e' : w.refs = [key, key]) :
    Left mac keys b [] v s w c := by
  have ha : Pub.Alike w.refs (headerOf (tok ν 0) []) (headerOf (tok ν' 1) []) :=
    ⟨_, _, _, rfl, rfl, tok_wf h 0, tok_wf h' 1, rfl, rfl, rfl, by simp [e']⟩
  simp only [Left, scriptR, wrap_map, wrap_call, sealings, Shown.fill, UQ.put, pure_bind, wrap_bind, Gate.keeper, Un.trans,
    plain, e, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.join_some, ha, ne_eq, zero_ne_one,
    not_false_eq_true, and_self, if_true]
  refine (leaves_pure ..).2 ?_
  cases b
  · refine decide_eq_false ?_
    rintro ⟨_, ⟨⟩, t, ht, hk, e1, e2⟩
    have := (headerOf_inj (tok_wf h 0) rfl (.inl rfl) ht (by rw [hk]; rfl) (.inl rfl) e1).1
    rw [← this] at e2
    exact absurd e2 (show resp 0 ≠ resp 1 by decide)
  · exact decide_eq_true ⟨_, rfl, _, tok_wf h' 1, rfl, rfl, rfl⟩

theorem sizes : (keyUrl (cfg Cl.pd) entry).length < 4294967296 ∧ k₀.maxPublicKey < 4294967296 ∧
    (request (cfg Cl.pd) Un.Toy.plan entry []).length < 4294967296 ∧ k₀.response + 3 + 8 < 4294967296 ∧
    (Rec.encTimes [5]).length < 4294967296 ∧
    (Rec.encTimes (marked [] (cfg Cl.pd).cells.length goal.cell (tick (cfg Cl.pd) goal.now))).length < 4294967296 :=
  ⟨show ([105#8] ++ Dir.keyPath hex entry).length < _ by decide +kernel, by decide,
    by simp [Client.request, show (cfg Cl.pd).kind = k₀ from rfl, Request.enc, vecVar, varint, be, Un.Toy.plan], by decide, by decide,
    show (Rec.encTimes [6]).length < _ by decide⟩

attribute [local irreducible] field chal Un.Toy.plan goal want Un.Toy.text Client.listed inp cfg key entry Client.start sha256 resp media Left cfgR back vz uz in
set_option maxHeartbeats 4000000 in
theorem wins (b) : Left mac keys b (visit 0 0 ++ visit 1 1) ([], []) {} { wallets := fun _ => [] } {} := by
  simp only [visit, showsR, List.map, List.cons_append, List.nil_append]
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
      rw [left_cons]
      simp only [sealings, Shown.fill, UQ.put, List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind, wrap_bind, wrap_call,
        Gate.keeper, Gate.answer]
      simp [limits, hf, Un.trans, cfgR_ok, ho, vz_val, sizes, show bytesV [] = [] from rfl]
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
        back_swap1, back_swap2, back_random, back_blind, back_header, back_swap3, back_get, back_validate, back_post, back_finalize, hf, hk, hl, hu, sizes, leaves_pure, -List.ofFn_succ]
  rename_i x y
  refine left_nil mac keys b _ _ (List.ofFn x) (List.ofFn y) (List.length_ofFn ..) (List.length_ofFn ..) _ _ ?_ rfl
  simp [Cred.header, Cred.pair, Inp.token, inp, tok, facts, facts']

/-- Two clients at their own stores are linked with certainty, whatever the MAC. -/
theorem echo_linked_whole :
    wholeAdv echo mac (fun _ => ()) limits k₀ (scriptR (visit 0 0 ++ visit 1 1)) = 1 := by
  have e : ∀ b, game echo mac (fun _ => ()) limits k₀ b (scriptR (visit 0 0 ++ visit 1 1)) = PMF.pure b := fun b => by
    rw [game, rust_eq_plain refined]
    refine run_leaves ?_
    simp only [toModel, armed, Gate.kept, wrap_bind, wrap_map, wrap_coin, serve_bind, serve_map, serve_coin, leaves_map,
      leaves_bind, leaves_coin]
    exact fun keys => wins mac keys b
  rw [wholeAdv, e, e]
  simp [adv]

end Sylvanite.Impl.Tok.Wh.Toy
