import Sylvanite.Proof.Impl.Tokens.MachineDir
/-! machine.rs: the key, the wallet, the failure count and the session. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

variable (c : accept.Config) (hc : ConfigOk (cfgV c)) (m : machine.Memory)

theorem ok2 {p : machine.Plan} {e : directory.Entry} (h : (planV p).ext.length ≤ 256 ∧ (entryV e).key.length ≤ 128) :
    p.extensions.length ≤ 256 ∧ e.key.length ≤ 128 := by simpa [planV, entryV] using h

include hc in
theorem key_get_spec (p e old) (h : (planV p).ext.length ≤ 256 ∧ (entryV e).key.length ≤ 128) :
    machine.key_get c p e old ⦃ r => Sim c r m (keyGet (cfgV c) (memV m) (planV p) (entryV e) (vV old)) ⦄ := by
  unfold machine.key_get
  have he : e.key.length ≤ 128 := by simpa [entryV] using h.2
  step as ⟨v, hv⟩
  exact ⟨rfl, rfl, by simp only [actionV, hv]; rfl, h⟩

include hc in
theorem key_read_spec (p e ev) (h : (atV (.KeyRead p e)).Inv (cfgV c)) :
    machine.key_read c p e ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.KeyRead p e)) (ev₀ ev)) ⦄ := by
  unfold machine.key_read sylvanite_core.params.DIGEST_BYTES
  obtain ⟨h1, h2⟩ := ok2 h
  step as ⟨n, hn⟩
  step as ⟨r, hr, hl⟩
  simp only [atV, step, ← hn, ← hr]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok old =>
    simp only [resV, orStop, clone_vec, bind_tc_ok]
    split
    · rw [if_pos (by simp; scalar_tac)]; exact key_get_spec c hc m p e old h
    · rw [if_neg (show ¬ (vV old).length < num(digestBytes) by simp; scalar_tac)]
      split
      · rw [if_pos (show (cfgV c).sealed = true by assumption)]
        step*
        refine ⟨rfl, rfl, ?_, h⟩
        simp only [actionV, Action.bytes, v_post]
        rw [vV_eq v1, tag_eq (v := old) (n := i4.val) (by scalar_tac) (v1_post.trans s_post)]
      · rw [if_neg (show ¬ (cfgV c).sealed = true by assumption)]
        simp only [WP.spec_ok]; exact ⟨rfl, rfl, rfl, h⟩

include hc in
theorem key_check_spec (p e old ev) (h : (atV (.KeyCheck p e old)).Inv (cfgV c)) :
    machine.key_check c p e old ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.KeyCheck p e old)) (ev₀ ev)) ⦄ := by
  unfold machine.key_check sylvanite_core.params.DIGEST_BYTES
  step as ⟨r, hr⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok b =>
    simp only [resV, orStop, clone_vec, bind_tc_ok, id]
    have z := key_get_spec c hc m p e old h
    split
    · split
      · rw [if_pos ⟨‹_›, by simp; scalar_tac⟩]
        step*
        refine ⟨rfl, rfl, ?_, h⟩
        simp only [actionV, Action.bytes]
        rw [vV_eq v1, v1_post, body_eq (v := old) (n := i3.val) (by scalar_tac) (by simpa [List.slice] using s_post)]; rfl
      · rw [if_neg fun h => by have := h.2; simp at this; scalar_tac]; exact z
    · rw [if_neg fun h => ‹¬ b = true› h.1]; exact z

include hc in
theorem key_old_spec (p e old ev) (h : (atV (.KeyOld p e old)).Inv (cfgV c)) :
    machine.key_old c m p e old ev ⦃ r m' => Sim c r m' (step (cfgV c) (memV m) (atV (.KeyOld p e old)) (ev₀ ev)) ⦄ := by
  unfold machine.key_old
  obtain ⟨h1, h2⟩ := ok2 h
  have z := key_get_spec c hc m p e old h
  rcases ev with _ | (_ | _) | _ | _ | _ <;>
    simp only [bind_tc_ok, clone_vec, if_true, Bool.false_eq_true, if_false]
  case Bytes => step as ⟨r, hr⟩; exact hr c { m with loaded := e.key }
  case Flag.true => step as ⟨r, hr⟩; exact hr c { m with loaded := e.key }
  all_goals step with z as ⟨r, hr⟩; exact hr

theorem key_fetched_spec (p e old ev) (h : (atV (.KeyGet p e old)).Inv (cfgV c)) :
    machine.key_fetched c p e old ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.KeyGet p e old)) (ev₀ ev)) ⦄ := by
  unfold machine.key_fetched
  step as ⟨r, hr, hl⟩
  simp only [atV, step, show (ev₀ ev).toBytes (cfgV c).kind.maxPublicKey = _ from hr.symm]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok b => simp only [resV, orStop, clone_vec, bind_tc_ok, WP.spec_ok]; exact ⟨rfl, rfl, rfl, h⟩

include hc in
theorem key_new_spec (p e old pk ev) (h : (atV (.KeyNew p e old pk)).Inv (cfgV c)) :
    machine.key_new c m p e old pk ev ⦃ r m' => Sim c r m' (step (cfgV c) (memV m) (atV (.KeyNew p e old pk)) (ev₀ ev)) ⦄ := by
  unfold machine.key_new
  obtain ⟨h1, h2⟩ := ok2 h
  step as ⟨r, hr, hl⟩
  simp only [atV, step, show (ev₀ ev).toBytes (cfgV c).kind.maxPublicKey = _ from hr.symm]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok b =>
    have hl := (hl _ rfl).1
    have : c.kind.max_public_key.val ≤ num(maxKeyB192) := (kinds_bounds _ hc.kind).2.2.2.2.2.1
    simp only [resV, orStop, clone_vec, bind_tc_ok]
    split
    · rw [if_pos (show (cfgV c).sealed = true by assumption)]
      step as ⟨v, hv⟩
      exact ⟨rfl, rfl, by simp only [actionV, hv]; rfl, h.1, h.2, by simp; scalar_tac⟩
    · rw [if_neg (show ¬ (cfgV c).sealed = true by assumption)]
      simp only [WP.spec_ok]; exact ⟨rfl, rfl, by simp [actionV, Action.bytes], h⟩

theorem key_seal_spec (p e old s ev) (h : (atV (.KeySeal p e old s)).Inv (cfgV c)) :
    machine.key_seal p e old s ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.KeySeal p e old s)) (ev₀ ev)) ⦄ := by
  unfold machine.key_seal sylvanite_core.params.DIGEST_BYTES
  step as ⟨r, hr, hl⟩
  simp only [atV, step, show (ev₀ ev).toBytes num(digestBytes) = _ from hr.symm]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok x =>
    have hl := (hl _ rfl).1
    have : s.val.length ≤ 2 ^ 20 := by simpa using h.2.2
    simp only [resV, orStop]
    step as ⟨v, hv⟩
    exact ⟨rfl, rfl, by simp only [actionV, hv]; simp [Action.bytes], h.1, h.2.1⟩

theorem key_swap_spec (p e ev) (h : (atV (.KeySwap p e)).Inv (cfgV c)) :
    machine.key_swap p e ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.KeySwap p e)) (ev₀ ev)) ⦄ := by
  unfold machine.key_swap
  obtain ⟨h1, h2⟩ := ok2 h
  step as ⟨r, hr⟩
  simp only [atV, step, ← hr]
  cases r <;> simp only [resV, orStop] <;> step as ⟨r, hr⟩ <;> exact hr ..

/-! ### The wallet -/

abbrev evW (ev : machine.Event) : Event Bytes Bytes Bytes := (eventV ev).wallet

theorem dec_ok {b} {w : record.Wallet} (h : some (walletV w) = decWallet b) :
    w.held.length ≤ 1024 ∧ ∀ x ∈ w.held.val.map credV, x.ext.length ≤ 256 := by
  obtain ⟨y, e, q⟩ := Option.map_eq_some_iff.1 h.symm
  obtain ⟨-, a, b⟩ := Rec.readWallet_ok e
  have q : y.2.map credOf = w.held.val.map credV := congrArg Wallet.held q
  refine ⟨by simpa [q] using (List.length_map credOf).trans_le a, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (q ▸ hx)
  exact (b z hz).2.1

theorem evW_bytes {ev} {r : core.result.Result V RErr} (hr : resV vV r = (ev₀ ev).toBytes maxRecord) :
    match r with
    | .Ok b => evW ev = .wallet (vV b) (decWallet (vV b))
    | .Err e => (evW ev).err = errV e ∧ ∀ o w, evW ev ≠ .wallet o w := by
  cases ev
  case Bytes b =>
    simp only [ev₀, evW, eventV, BEvent.plain, BEvent.wallet, Event.toBytes] at hr ⊢
    split_ifs at hr ⊢ <;> cases r <;> simp_all [resV, Event.err]
  all_goals cases r <;> first | exact ⟨(Except.error.inj hr).symm, nofun⟩ | cases hr

theorem write_wallet' (w : record.Wallet) (h : w.held.length ≤ 1024) (hx : ∀ x ∈ w.held.val.map credV, x.ext.length ≤ 256) :
    record.write_wallet w ⦃ r => vV r = (walletV w).bytes ⦄ :=
  c_write_wallet w h fun x a => by simpa [credV, credOf] using hx _ (List.mem_map_of_mem a)

theorem wallet_spec (ev) : machine.wallet ev ⦃ r => resV (Prod.map vV walletV) r = (evW ev).toWallet ∧
    ∀ x, r = .Ok x → x.2.version.val < top ∧ x.2.held.length ≤ 1024 ∧ ∀ y ∈ x.2.held.val.map credV, y.ext.length ≤ 256 ⦄ := by
  unfold machine.wallet
  step as ⟨n, hn⟩
  step as ⟨r, hr, hl⟩
  have := evW_bytes (hn ▸ hr)
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
      WP.spec_ok, resV, ← this.1]
    refine ⟨?_, nofun⟩
    cases q : evW ev <;> first | rfl | exact absurd q (this.2 _ _)
  | Ok b =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨o, ho⟩
    rw [deref_val', ← vV_eq] at ho
    rw [this, ← ho]
    cases o with
    | none => simp only [WP.spec_ok]; exact ⟨rfl, nofun⟩
    | some w =>
      have t : w.version < core.num.U64.MAX ↔ (walletV w).version < top := by
        have : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
        simp only [walletV, top]; scalar_tac
      simp only [Option.map_some, Event.toWallet, t]
      split <;> simp only [WP.spec_ok]
      · refine ⟨rfl, ?_⟩; rintro _ ⟨⟩; exact ⟨‹_›, dec_ok ho⟩
      · exact ⟨rfl, nofun⟩

theorem take_read_spec (p ev) :
    machine.take_read c p ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.TakeRead p)) (evW ev)) ⦄ := by
  unfold machine.take_read
  apply WP.spec_bind (wallet_spec ev)
  rintro r ⟨hr, hl⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok x =>
    obtain ⟨old, w⟩ := x
    obtain ⟨h1, h2, h3⟩ := hl _ rfl
    simp only [resV, orStop, Prod.map, top] at h1 h2 h3 ⊢
    apply WP.spec_bind (pick_spec c p _)
    rintro ⟨f, rest⟩ hp
    rw [deref_val'] at hp
    have e : pick (cfgV c).kind.value (planV p) (walletV w).held = (f.map credV, rest.val.map credV) := hp.symm
    have s := pick_mem c.kind.value.val (planV p) (w.held.val.map credV)
    rw [← hp] at s
    rw [e]
    cases f with
    | none => exact WP.spec_mono (fail_spec _) fun r hr => hr ..
    | some x =>
      simp only [uncurry]
      step as ⟨v, hv⟩
      have := s.2.length_le
      apply WP.spec_bind (write_wallet' ⟨v, rest⟩ (by simpa using this.trans (by simpa using h2)) fun y hy => h3 y (s.2.subset hy))
      intro new hn
      simp only [WP.spec_ok]
      exact ⟨rfl, rfl, by simp only [actionV, hn, walletV, hv, k_wallet]; rfl, h3 _ (s.1 _ rfl)⟩

theorem retry_spec (n : U8) {α} (a : U8 → α) (b : Result α) (P : α → Next L Bytes Bytes Bytes → Prop) (x y)
    (ha : ∀ j : U8, j.val = n.val + 1 → P (a j) x) (hb : b ⦃ r => P r y ⦄) :
    (if n < machine.TRIES then (do let i ← n + 1#u8; .ok (a i)) else b) ⦃ r => P r (retry n.val x y) ⦄ := by
  unfold retry
  split
  · rw [if_pos (by scalar_tac)]; step as ⟨j, hj⟩; exact ha j hj
  · rw [if_neg (by scalar_tac)]; exact hb

theorem take_swap_spec (x ev) (h : (atV (.TakeSwap x)).Inv (cfgV c)) :
    machine.take_swap x ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.TakeSwap x)) (ev₀ ev)) ⦄ := by
  unfold machine.take_swap
  step as ⟨r, hr⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok b =>
    simp only [resV, orStop, id]
    split
    · exact WP.spec_mono (finish_spec (.Show x) h) fun r hr => hr ..
    · exact WP.spec_mono (fail_spec _) fun r hr => hr ..

theorem forget_read_spec (ev) :
    machine.forget_read ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV .ForgetRead) (evW ev)) ⦄ := by
  unfold machine.forget_read
  step as ⟨k, hk⟩
  step as ⟨r, hr, hl⟩
  have := evW_bytes (hk ▸ hr)
  cases r with
  | Err e =>
    step as ⟨r, hr⟩
    have hr := hr c m
    rw [← this.1] at hr
    cases q : evW ev <;> first | exact absurd q (this.2 _ _) | (rw [q] at hr; exact hr)
  | Ok b =>
    dsimp only
    step as ⟨o, ho⟩
    rw [deref_val', ← vV_eq] at ho
    rw [this, ← ho]
    have go (v : U64) : (do
        let new ← record.write_wallet ⟨v, .new _⟩
        .ok (machine.At.ForgetSwap, machine.Action.Swap machine.WALLET b new)) ⦃ r =>
        Sim c r m (memV m, .forgetSwap, .swapW (vV b) ⟨v.val, []⟩) ⦄ := by
      apply WP.spec_bind (write_wallet' _ (by simp) (by simp)); intro new hn
      simp only [WP.spec_ok]; refine ⟨rfl, rfl, ?_, trivial⟩
      simp only [actionV, hn, walletV, k_wallet]; rfl
    cases o <;> simp only [bind_tc_ok]
    · exact go _
    · refine WP.spec_mono (go _) fun r hr => ?_
      rw [sat_add] at hr; exact hr

theorem forget_swap_spec (ev) :
    machine.forget_swap ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV .ForgetSwap) (ev₀ ev)) ⦄ := by
  unfold machine.forget_swap
  step as ⟨r, hr⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok b =>
    simp only [resV, orStop, id]
    split
    · simp only [WP.spec_ok]; exact ⟨rfl, rfl, rfl, trivial⟩
    · apply WP.spec_mono (fail_spec _); intro r hr; exact hr ..

/-! ### The failure count and the session -/

theorem times_spec (ev) : machine.times ev ⦃ r => resV (Prod.map vV fun l => nV l.val) r = (ev₀ ev).toTimes L ∧
    ∀ x, r = .Ok x → x.2.length ≤ 1024 ⦄ := by
  unfold machine.times Event.toTimes
  step as ⟨n, hn⟩
  step as ⟨r, hr, hl⟩
  rw [← hn, ← hr]
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
      WP.spec_ok, resV]
    exact ⟨trivial, nofun⟩
  | Ok b =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, resV]
    step as ⟨o, ho⟩
    rw [deref_val', ← vV_eq] at ho
    rw [← ho]
    cases o <;> simp only [WP.spec_ok]
    · exact ⟨rfl, nofun⟩
    · refine ⟨rfl, ?_⟩; rintro _ ⟨⟩; simpa using (Rec.readTimes_ok ho.symm).1

include hc in
theorem due_read_spec (p ev) (h : (atV (.DueRead p)).Inv (cfgV c)) :
    machine.due_read c p ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.DueRead p)) (ev₀ ev)) ⦄ := by
  unfold machine.due_read
  apply WP.spec_bind (times_spec ev)
  rintro r ⟨hr, -⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok x =>
    obtain ⟨old, w⟩ := x
    have hp : 0 < c.period.val := hc.period
    have l : c.cells.val.length ≤ 16 := by simpa [cfgV] using hc.cells.1
    simp only [resV, orStop, Prod.map, uncurry]
    step with begun_spec c hc as ⟨j, hj⟩
    have t : (core.num.U64.saturating_add j 1#u64).val = tick (cfgV c) (planV p).now := by rw [sat_add, hj]; rfl
    generalize core.num.U64.saturating_add j 1#u64 = n at t
    simp only [lift, bind_tc_ok]
    generalize e : UScalar.cast .Usize p.cell = k
    have hk : k.val = (planV p).cell := by rw [← e]; simp only [planV]; scalar_tac
    rw [← t, ← hk]
    have go : (nV w.val)[k.val]? ≠ some n.val → (do
        let v ← machine.marked w.deref c.cells.len k n
        let new ← record.write_times v.deref
        .ok (machine.At.List p old new, machine.Action.List)) ⦃ r => Sim c r m
          (if (nV w.val)[k.val]? = some n.val then (memV m, .idle, .count 0) else
          (memV m, .list (planV p) (vV old) (L.writeTimes (marked (nV w.val) (cfgV c).cells.length k.val n.val)), .list)) ⦄ := by
      intro ne
      rw [if_neg ne]
      step as ⟨v, hv⟩
      have : v.deref.val.length ≤ 1024 := by
        have := congrArg List.length hv
        simp [marked] at this; simp [this]; scalar_tac
      step as ⟨new, hn⟩
      refine ⟨rfl, ?_, rfl, h.1⟩
      simp only [atV, hn, deref_val', hv, cfgV, List.length_map]; rfl
    split
    · have lt : k.val < w.val.length := by scalar_tac
      step as ⟨y, hy⟩
      have g : (nV w.val)[k.val]? = some y.val := by simp [hy, lt]
      split
      · rw [if_pos (by rw [g, ‹y = n›])]; simp only [WP.spec_ok]; exact ⟨rfl, rfl, rfl, trivial⟩
      · exact go (by rw [g]; simp; scalar_tac)
    · exact go (by rw [List.getElem?_eq_none (by simp; scalar_tac)]; nofun)

include hc in
theorem begin_read_spec (p e n ev) (h : (atV (.BeginRead p e n)).Inv (cfgV c)) :
    machine.begin_read c p e n ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.BeginRead p e n)) (ev₀ ev)) ⦄ := by
  unfold machine.begin_read
  apply WP.spec_bind (times_spec ev)
  rintro r ⟨hr, -⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok x =>
    obtain ⟨old, w⟩ := x
    simp only [resV, orStop, Prod.map]
    step as ⟨o, ho⟩
    have hf : c.failures.val ≤ 1024 := hc.failures
    rw [deref_val'] at ho
    rw [show recent (nV w.val) (planV p).now = _ from ho.symm]
    split
    · rw [if_pos (by simp [cfgV]; scalar_tac)]; apply WP.spec_mono (fail_spec _); intro r hr; exact hr ..
    · rw [if_neg (by simp [cfgV]; scalar_tac)]
      step as ⟨o2, h2⟩
      have : o2.deref.val.length ≤ 1024 := by simp [h2]; scalar_tac
      step as ⟨v, hv⟩
      exact ⟨rfl, rfl, by simp only [actionV, hv, deref_val', h2, k_fail, List.map_append]; rfl, h⟩

include hc in
@[step] theorem count_spec : machine.count c ⦃ r => r.val = (cfgV c).count ∧ 1 ≤ r.val ∧ r.val ≤ 16 ⦄ := by
  have := hc.batch
  unfold machine.count Config.count
  split
  · rw [if_pos (by simp only [cfgV, kindV]; scalar_tac)]; simp
  · rw [if_neg (by simp only [cfgV, kindV]; scalar_tac)]; simp only [WP.spec_ok]; exact ⟨rfl, this⟩

include hc in
theorem outs : 1 ≤ c.kind.outputs.val ∧ c.kind.outputs.val ≤ 31 ∧ c.kind.max_request.val ≤ num(maxReqB192) ∧
    c.kind.response.val ≤ num(31 * fpBytes + digestBytes) :=
  have := kinds_bounds _ hc.kind
  ⟨this.2.1, this.2.2.1, this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1⟩

include hc in
theorem size_spec {β} (k : Usize → Result β) (P : β → Prop)
    (h : ∀ n : Usize, n.val = 32 * ((cfgV c).kind.outputs * (cfgV c).count) → k n ⦃ P ⦄) :
    (do let i ← 32#usize * c.kind.outputs; let i1 ← machine.count c; let n ← i * i1; k n) ⦃ P ⦄ := by
  have := outs c hc
  step as ⟨i, hi⟩
  step as ⟨j, hj, h1, h2⟩
  have : i.val * j.val ≤ 992 * 16 := Nat.mul_le_mul (by omega) h2
  step as ⟨n, hn⟩
  exact h n (by rw [hn, hi, hj, mul_assoc]; rfl)

include hc in
theorem begin_swap_spec (p e n ev) (h : (atV (.BeginSwap p e n)).Inv (cfgV c)) :
    machine.begin_swap c p e n ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.BeginSwap p e n)) (ev₀ ev)) ⦄ := by
  unfold machine.begin_swap
  step as ⟨r, hr⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok b =>
    simp only [resV, orStop, id]
    split
    · apply size_spec c hc
      intro k hk
      simp only [WP.spec_ok]; exact ⟨rfl, rfl, by simp only [actionV, hk]; rfl, h⟩
    · apply retry_spec n _ _ fun r x => Sim c r m x
      · intro j hj; exact ⟨rfl, by simp only [atV, hj], by simp [actionV, Action.bytes], h⟩
      · apply WP.spec_mono (fail_spec _); intro r hr; exact hr ..

theorem refund_read_spec (t e n ev) (h : (atV (.RefundRead t e n)).Inv (cfgV c)) :
    machine.refund_read t e n ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.RefundRead t e n)) (ev₀ ev)) ⦄ := by
  unfold machine.refund_read
  apply WP.spec_bind (times_spec ev)
  rintro r ⟨hr, hl⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err x => apply WP.spec_mono (finish_spec e h); intro r hr; exact hr ..
  | Ok x =>
    obtain ⟨old, w⟩ := x
    have hl := hl _ rfl
    simp only [resV, Prod.map] at hl ⊢
    step as ⟨o, ho⟩
    have : o.val.length ≤ 1024 := by
      have := List.length_erase_le (a := t.val) (l := nV w.deref.val)
      rw [← ho] at this; simp at this; scalar_tac
    step as ⟨v, hv⟩
    simp only [deref_val'] at ho hv
    exact ⟨rfl, rfl, by simp only [actionV, hv, k_fail, ← ho]; rfl, h⟩

theorem refund_swap_spec (t e n ev) (h : (atV (.RefundSwap t e n)).Inv (cfgV c)) :
    machine.refund_swap t e n ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.RefundSwap t e n)) (ev₀ ev)) ⦄ := by
  unfold machine.refund_swap
  have z : machine.finish e ⦃ r => Sim c r m (finish (memV m) (endV e)) ⦄ := WP.spec_mono (finish_spec e h) fun r hr => hr ..
  rcases ev with _ | (_ | _) | _ | _ | _ <;>
    simp only [machine.flag, machine.error, bind_tc_ok, if_true, Bool.false_eq_true, if_false]
  case Flag.false =>
    apply retry_spec n _ _ (fun r x => Sim c r m x) _ _ _ z
    intro j hj; exact ⟨rfl, by simp only [atV, hj], by simp [actionV, Action.bytes], h⟩
  all_goals exact z

end Sylvanite.Impl.Tok.Cl
