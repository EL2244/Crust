import Sylvanite.Witness.Tokens.HostedToy
import Sylvanite.Witness.Tokens.HideCode
/-! The game on hidden origin_info in the form of the claim (`hosted` behind `timedSide`) is won against an interface
whose request is its input. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
set_option linter.unusedSimpArgs false
namespace Sylvanite.Impl.Tok.Wh.Toy
open Sylvanite.Tok Sylvanite.Tok.Client Sylvanite.Tok.Whole Final Final.Model Final.Scheme Pub Final.Cl Un Un.Toy Cl

/-- The calls of `clear` as a Rust interface. -/
def clearI : sylvanite_core.scheme.Scheme Unit Unit Unit Unit Unit :=
  { echoI with
    blind := fun _ xs _ _ => .ok (match xs.val with | [x] => .Ok (x, ()) | _ => .Err .InvalidKey)
    finalize := fun _ s _ => .ok (.Ok (.from [.repeat _ 0#u8] (by simp; scalar_tac)), s) }

def clearRuns : Engine.Runs clearI 3#u8 clear fun q => q.elim :=
  { echoRuns with
    blind := fun _ c xs info _ => ⟨_, rfl, (Engine.draw 0#usize).map (·, ((), if xs.val.length = 1 then
        some ((xs.val.map (bytesV ·.val)).flatten, ()) else none)), by rw [PMF.map_comp]; exact PMF.map_id _, by
        rw [PMF.map_comp]; exact (PMF.map_const ..).trans (by simp), fun x h => by
      obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      refine ⟨_, rfl, ?_⟩
      rcases xs.val with _ | ⟨x, _ | _⟩ <;> simp [Engine.okOf, echoRuns]⟩
    finalize := fun _ _ _ _ _ => ⟨_, _, rfl, fun o h => by
      cases (PMF.mem_support_pure_iff ..).1 h; simp [Engine.okOf, resp, bytesV]⟩ }

def movesH : List HQ := .new (cfgH false) (cfgH true) 0 :: .start 0 1#u8 (sl [0#8]) (sl []) 5#u64 ::
  [.Bytes (vec []), .Bytes (vec text' Hide.Toy.text_len), .Flag true, .Bytes (vec []), .Bytes (vec []), .Flag true, .Flag true,
    .Flag true, .Flag true, .Flag true].map evHR

/-- The action is a request that holds the second digest. -/
noncomputable def tells (a : Option machine.Action) : Bool := open Classical in
  decide (∃ u f x l, a = some (.Post u f x l) ∧ ((bytesV x.val).drop 39).take 32 = dig true)

noncomputable def scriptH : List HQ → M₀.Adv Engine.TimedH (Engine.TimedH.Ans Unit) Bool
  | [] => (fun r : List Unit × Option machine.Action => tells r.2) <$> call (RG := Engine.TimedH.Ans Unit) (.step 0 (.Flag true) none, 5#u64)
  | q :: qs => call (RG := Engine.TimedH.Ans Unit) (q, 5#u64) >>= fun _ => scriptH qs

variable (mac : Tok.Bytes → Tok.Bytes → Comp Empty NoR Tok.Bytes) (keys : Keys Unit)

noncomputable abbrev stackH {α} (b : Bool) (A : M₀.Adv Engine.TimedH (Engine.TimedH.Ans Unit) α) (d : List (Tok.Bytes × Tok.Bytes))
    (f : Engine.Host × List (Bool × U64)) (v : View Unit) (s : Gate.Keeper) (w : BWorld Cl.pd) (c : clear.Clients) :=
  serve (free clear) (wrap (plain (pd := Cl.pd) Usize.max k₀ false) (wrap Un.trans
    (wrap (Gate.keeper bounds false) (wrap (sealings mac (fun _ => ()) keys)
      (wrap (Engine.front 300 3#u8 mac short₀ k₀) (wrap (Engine.timedSide b) A d) f) v) s) ()) w) c

def RestH (b : Bool) (qs : List HQ) (d : List (Tok.Bytes × Tok.Bytes)) (f : Engine.Host × List (Bool × U64)) (v : View Unit) (s : Gate.Keeper)
    (w : BWorld Cl.pd) (c : clear.Clients) : Prop :=
  Leaves (·.1.1.1.1.1.1.1 = b) (stackH mac keys b (scriptH qs) d f v s w c)

theorem restH_cons (b q qs d f v s w c) : RestH mac keys b (q :: qs) d f v s w c ↔
    Leaves (fun o => RestH mac keys b qs o.1.1.1.1.1.1.2 o.1.1.1.1.1.2 o.1.1.1.1.2 o.1.1.1.2 o.1.2 o.2)
      (stackH mac keys b (call (RG := Engine.TimedH.Ans Unit) (q, 5#u64)) d f v s w c) := by
  simp only [RestH, stackH, scriptH, wrap_bind, serve_bind, leaves_bind]

theorem cfgH_ok (b) : val (accept.config_ok (cfgH b)) = some true := by
  rw [config_ok_complete _ (cfgH_view b ▸ Hide.Toy.cfg_ok b)]; rfl

theorem cfgH_admitted (b) : Engine.admitted 3#u8 k₀ (cfgH b) = some (cfgH b) ∧ Engine.completed (cfgH b) = cfgH b := by
  have a := cfgR_admitted
  unfold Engine.admitted at a ⊢; unfold Engine.completed
  rw [show (cfgH b).kind = cfgR.kind from rfl]
  rcases e : (val (kind.kind cfgR.kind.value)).join with _ | x <;> rw [e] at a
  · cases a
  simp only [Option.bind_some] at a ⊢
  split at a
  swap; · cases a
  rename_i h
  obtain rfl : x = cfgR.kind := congrArg (·.kind) (Option.some.inj a)
  exact ⟨if_pos ⟨h.1, cfgH_ok b, h.2.2⟩, rfl⟩

attribute [local irreducible] Hide.Toy.cfg Hide.Toy.text Hide.Toy.goal Client.listed Hide.Toy.plan Hide.Toy.chal key entry Client.start sha256 RestH tells cfgH back vz uz in
set_option maxHeartbeats 4000000 in
theorem winsH (b) : RestH mac keys b movesH [] ({}, []) ([], []) {} { wallets := fun _ => [] } {} := by
  simp only [movesH, List.map, evHR]
  have hs : (if b then cfgH true else cfgH false) = cfgH b := by cases b <;> rfl
  have h0 : 1 ≤ Usize.max ∧ 32 ≤ Usize.max ∧ 98 ≤ Usize.max := by scalar_tac
  have hb : ∀ x : Tok.Bytes, x.length ≤ 98 → Pub.ofBytes Usize.max (some x) = .bytes x := fun x h => by
    simp [Pub.ofBytes, Option.filter_some, h.trans h0.2.2]
  have hf : (cfgH b).failures.val = 1 ∧ (cfgH b).sealed = false := by unfold cfgH; exact ⟨rfl, rfl⟩
  have hk : key.length = num(digestBytes + 1) := by unfold key; rfl
  have hc : ConfigOk (cfgV (cfgH b)) ∧ (cfgV (cfgH b)).kind = k₀ := cfgH_view b ▸ ⟨Hide.Toy.cfg_ok b, (factsH b).2.2.2.2.2.1⟩
  have ho : Tok.ofBytes (some []) = .Bytes (vec []) := by simp [Tok.ofBytes, toVec, vec]
  have ha : cfgH true = { cfgH false with cells := (cfgH true).cells } ∧ Admitted [] (Engine.completed (cfgH false)) (Engine.completed (cfgH true)) := by
    rw [(cfgH_admitted _).2, (cfgH_admitted _).2]; exact ⟨admR.2.2.1, admR⟩
  have hi : ∀ x : Fin 32 → Byte, (inp (cfg' pd b) (plan' b) entry (List.ofFn x)).bytes = inputH b (List.ofFn x) := by
    intro x; simp [inp, Inp.bytes, Inp.token, inputH, Token.input, facts', factsH (pd := pd) b, -List.ofFn_succ]
  have hn : ∀ x : Fin 32 → Byte, (inputH b (List.ofFn x)).length = 98 := fun x => inputH_len b (List.length_ofFn ..)
  have hr : ∀ x, Client.request (cfg' pd b) (plan' b) entry (inputH b x) = bodyH b x := by
    intro x; simp [Client.request, bodyH, facts', factsH (pd := pd) b, lib]
  have hm : 98 ≤ k₀.maxRequest := by decide
  have z : (keyUrl (cfg' pd b) entry).length < 4294967296 ∧ (Rec.encTimes (marked [] (cfg' pd b).cells.length (Hide.Toy.goal b).cell
      (tick (cfg' pd b) (Hide.Toy.goal b).now))).length < 4294967296 ∧ (plan' b).url.length < 4294967296 := by
    refine ⟨?_, ?_, ?_⟩
    · with_unfolding_all exact (show ([105#8] ++ Dir.keyPath hex entry).length < _ from sizes.1)
    · with_unfolding_all exact (show (Rec.encTimes [6]).length < _ by decide)
    · with_unfolding_all exact (show 2 < _ by decide)
  iterate 13
      first | rw [restH_cons] | rw [RestH, scriptH]
      simp only [stackH, wrap_call, wrap_map, serve_map, leaves_map, Engine.timedSide, if_pos ha, hs, if_pos (show 1#u8 ≠ 0#u8 by decide)]
      simp [Engine.front, hs, cfgH_admitted, Engine.ended, Engine.Timely, Engine.counts, Engine.offer, Engine.supply, short₀, Engine.Stale, hon, alone, ho,
        -wrap_map, -wrap_call, -List.ofFn_succ]
      simp only [sealings, Shown.fill, UQ.put, List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind, wrap_bind, wrap_call, wrap_map,
        Gate.keeper, Gate.answer]
      simp [bounds, hf, Un.trans, cfgH_ok, ho, vz_val, sizes, z, show bytesV [] = [] from rfl, -List.ofFn_succ]
      simp only [plain, if_pos hc, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.isNone_none, if_true]
      try simp only [cfgH_view, sl_val, Hide.Toy.start_eq, ofBytes_view, hb, List.length_nil, Nat.zero_le]
      try simp [ho, show bytesV [] = [] from rfl, -List.ofFn_succ]
      try simp only [eventV, vec_val, errV]
      try simp [vec_val, vec_len, Hide.Toy.start_eq, performB, Action.bytes, hb, hi, hn, leaves_pure, leaves_coin, leaves_map, leaves_bind, h0, clients, free,
        Option.filter_some, factsH (pd := pd) b, facts', Hide.Toy.cfg_ok, -List.ofFn_succ]
      (try intro _)
      try simp [BEvent.typed, BEvent.wallet, BEvent.plain, BEvent.nonces, maxRecord, chunks_one, hb, hn, -List.ofFn_succ]
      try simp [Client.step, orStop, orRefund, Event.toWallet, Event.toFlag, Event.toBytes, top, Hide.Toy.listed_eq, needKey, haveKey,
        Event.toTimes, keyGet, factsH (pd := pd) b, facts', recent, inputs, blinded, maxRecord, hn, hr, hm, -List.ofFn_succ]
      try simp [enter, Action.ends, seeB, Pub.redact, Action.bytes, View.note, Shown.note, back_read0, back_list, back_swap0, back_read1, back_read3,
        back_swap1, back_random, back_blind, back_swap3, back_get, back_validate, hf, hk, sizes, z, leaves_pure,
        Engine.Host.saw, Engine.asks, -List.ofFn_succ]
  rename_i x
  have l : (bodyH b (List.ofFn x)).length < 2 ^ 32 := by
    have := congrArg List.length (bodyH_drop b (ν := List.ofFn x) (List.length_ofFn ..))
    rw [List.length_drop, hn] at this; omega
  rw [Wh.Toy.back_post z.2.2 l (by decide), tells]
  classical
  cases b
  · refine decide_eq_false ?_
    rintro ⟨_, _, _, _, ⟨⟩, e⟩
    rw [vz_val l, bodyH_dig false (List.length_ofFn ..)] at e
    exact Hide.Toy.digests_ne e
  · exact decide_eq_true ⟨_, _, _, _, rfl, by rw [vz_val l, bodyH_dig true (List.length_ofFn ..)]⟩

/-- The request gives the cell away with certainty, within the limits that the claim allows. -/
theorem clear_shows_hosted {O} [Hashing O] (b) :
    Engine.hosted (M := M₀) (Leak := Unit) bounds 300 clearI 3#u8 (fun _ => ()) k₀ false
      (Prod.fst <$> wrap (Engine.timedSide b) (scriptH movesH) []) = PMF.pure b := by
  rw [Engine.joins (S := clear) (H := fun q => q.elim) (mac := fun k m => pure (macWith O k m)) (short := short₀) (fun q => q.elim) ⟨clearRuns⟩
    (fun _ _ _ _ => ⟨_, rfl, rfl⟩) (fun _ _ => rfl) (by decide), game, rust_eq_plain refined]
  refine run_leaves ?_
  simp only [toModel, armed, Gate.kept, Engine.fronted, wrap_bind, wrap_map, wrap_coin, serve_bind, serve_map, serve_coin, leaves_map,
    leaves_bind, leaves_coin]
  exact fun keys => by simpa only [RestH, stackH] using winsH _ keys b

end Sylvanite.Impl.Tok.Wh.Toy
