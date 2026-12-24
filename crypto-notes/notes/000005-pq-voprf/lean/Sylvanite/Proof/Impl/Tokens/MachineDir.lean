import Sylvanite.Proof.Impl.Tokens.MachineLoops
import Sylvanite.Proof.Math.Tokens.DirRules
import Sylvanite.Proof.Math.Tokens.JsonRound
/-! machine.rs: events, the start of an operation, the directory and the key. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

@[simp, scalar_tac_simps] theorem k_dir : machine.DONE.val = 0 := by unfold machine.DONE; rfl
@[simp, scalar_tac_simps] theorem k_key : machine.KEY.val = 1 := by unfold machine.KEY; rfl
@[simp, scalar_tac_simps] theorem k_wallet : machine.WALLET.val = 2 := by unfold machine.WALLET; rfl
@[simp, scalar_tac_simps] theorem k_fail : machine.FAILURES.val = 3 := by unfold machine.FAILURES; rfl
@[simp, scalar_tac_simps] theorem k_auth : machine.SHOW.val = 0 := by unfold machine.SHOW; rfl
@[simp, scalar_tac_simps] theorem k_refill : machine.REFILL.val = 1 := by unfold machine.REFILL; rfl
@[simp, scalar_tac_simps] theorem k_forget : machine.FORGET.val = 3 := by unfold machine.FORGET; rfl
@[simp, scalar_tac_simps] theorem k_tries : machine.TRIES.val = 8 := by unfold machine.TRIES; rfl
@[simp, scalar_tac_simps] theorem k_generic : kind.GENERIC.val = 2 := by unfold kind.GENERIC; rfl
@[step] theorem max_record : machine.MAX_RECORD ⦃ r => r.val = maxRecord ⦄ := by
  unfold machine.MAX_RECORD maxRecord
  step as ⟨r, hr⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  · rw [hr]; rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]

abbrev ev₀ (ev : machine.Event) : Event Bytes Bytes Bytes := (eventV ev).plain

@[step] theorem fail_spec (e : RErr) : machine.fail e ⦃ r => ∀ c m, Sim c r m (stop (memV m) (errV e)) ⦄ := by
  simp [machine.fail, Sim, stop, atV, actionV, Action.bytes, At.Inv]

@[step] theorem finish_spec (e : machine.End) (h : (endV e).Ok) :
    machine.finish e ⦃ r => ∀ c m, Sim c r m (finish (memV m) (endV e)) ⦄ := by
  cases e with
  | Show x =>
    have : x.extensions.length ≤ 256 := by simpa [endV, End.Ok, credV, credOf] using h
    unfold machine.finish; step as ⟨v, hv⟩
    exact fun _ _ => ⟨rfl, rfl, congrArg BAction.header hv, trivial⟩
  | Count n => simp [machine.finish, Sim, finish, endV, atV, actionV, Action.bytes, At.Inv]
  | Fail x => exact fail_spec x

@[step] theorem refund_spec (t : U64) (e : machine.End) (h : (endV e).Ok) :
    machine.refund t e ⦃ r => ∀ c m, Sim c r m (refund (memV m) t.val (endV e)) ⦄ := by
  simp [machine.refund, Sim, refund, atV, actionV, Action.bytes, At.Inv, h]

@[step] theorem bytes_spec (ev) (n : Usize) :
    machine.bytes ev n ⦃ r => resV vV r = (ev₀ ev).toBytes n.val ∧ ∀ b, r = .Ok b → b.length ≤ n.val ∧ ev = .Bytes b ⦄ := by
  cases ev
  case Bytes b =>
    simp only [machine.bytes, ev₀, eventV, BEvent.plain, Event.toBytes, vV_eq, len_bytesV]
    split
    · rw [if_pos (by scalar_tac)]; simp [resV]; scalar_tac
    · rw [if_neg (by scalar_tac)]; simp [resV, errV]
  all_goals simp only [machine.bytes, machine.error, bind_tc_ok, WP.spec_ok]; exact ⟨rfl, nofun⟩

@[step] theorem flag_spec (ev) : machine.flag ev ⦃ r => resV id r = (ev₀ ev).toFlag ⦄ := by
  cases ev <;> simp only [machine.flag, machine.error, bind_tc_ok, WP.spec_ok] <;> rfl

variable (c : accept.Config) (hc : ConfigOk (cfgV c)) (m : machine.Memory)

@[step] theorem have_key_spec (p e) (hp : p.extensions.length ≤ 256) (he : e.key.length ≤ 128) :
    machine.have_key p e ⦃ r => ∀ c m, Sim c r m (haveKey (memV m) (planV p) (entryV e)) ⦄ := by
  unfold machine.have_key haveKey
  simp [Sim, atV, actionV, Action.bytes, At.Inv, planV, entryV, *]

@[step] theorem need_key_spec (p) (hp : p.extensions.length ≤ 256) :
    machine.need_key c m p ⦃ r m' => Sim c r m' (needKey (cfgV c) (memV m) (planV p)) ⦄ := by
  unfold machine.need_key needKey
  cases e : p.key with
  | none => simp only [planV, e, Option.map_none]; step as ⟨r, hr⟩; exact hr ..
  | some y =>
    have e' : (planV p).key = some (entryV y) := by simp [planV, e]
    simp only [e', clone_entry, bind_tc_ok]
    step as ⟨b, hb⟩
    have k : (entryV y).kind = (cfgV c).kind.value ↔ y.kind = c.kind.value := by
      simp only [entryV, cfgV, kindV]; scalar_tac
    have l : L.entryOk (entryV y) = b := hb.symm
    by_cases cb : b = true
    · have hl : y.key.length ≤ 128 := by simpa [entryV] using (Rec.entry_bounds (entryOk_wf (hb ▸ cb))).2.2
      rw [if_pos cb]
      by_cases ck : y.kind = c.kind.value
      · rw [if_neg (by simp [ck]), if_neg (not_not.2 ⟨l.trans cb, k.2 ck⟩)]
        have n : (entryV y).key ≠ [] ↔ y.key.len > 0#usize := by simp only [entryV, ne_eq, bytesV_nil]; scalar_tac
        have z : Sim c (.KeyRead p y, .Read machine.KEY) { m with loaded := alloc.vec.Vec.new U8 }
            ({ memV m with loaded := [] }, .keyRead (planV p) (entryV y), .read 1) := by
          simp [Sim, memV, atV, actionV, Action.bytes, At.Inv, planV, entryV, bytesV, *]
        by_cases cn : y.key.len > 0#usize
        · rw [if_pos cn]
          step as ⟨q, hq⟩
          simp only [deref_val'] at hq
          by_cases cq : q = true
          · rw [if_pos cq, if_pos ⟨n.2 cn, hq.1 cq⟩]; step as ⟨r, hr⟩; exact hr ..
          · rw [if_neg cq, if_neg fun h => cq (hq.2 h.2)]; simpa using z
        · rw [if_neg cn, if_neg fun h => cn (n.1 h.1)]; simpa using z
      · rw [if_pos (by simp [ck]), if_pos fun h => ck (k.1 h.2)]; step as ⟨r, hr⟩; exact hr ..
    · rw [if_neg cb, if_pos fun h => cb (l.symm.trans h.1)]; step as ⟨r, hr⟩; exact hr ..

theorem first_lt {c : Config L} {o l e i} (h : first c o l e = .ok i) : i < c.cells.length := by
  induction l generalizing e with
  | nil => cases h
  | cons y ys ih =>
    rw [first] at h
    split at h
    · rename_i z hz
      cases h
      unfold fits at hz
      dsimp only at hz
      split_ifs at hz
      cases hz; assumption
    · exact ih h

include hc in
theorem begun_spec (now : U64) : machine.begun c now ⦃ r => r.val = begun (cfgV c) now.val ⦄ := by
  have hp : 0 < c.period.val := hc.period
  unfold machine.begun
  step as ⟨i, hi⟩
  have := Nat.mod_le now.val c.period.val
  step as ⟨j, hj⟩
  rw [hj, hi]; rfl

include hc in
theorem plan_spec (op : U8) (i : Usize) (now : U64) (h : i.val < c.cells.length) : machine.plan c op i now ⦃ p =>
    planV p = plan (cfgV c) op.val i.val now.val ∧ (planV p).ext.length ≤ 256 ∧ (planV p).cell < (cfgV c).cells.length ⦄ := by
  have l : c.cells.val.length ≤ 16 := by simpa [cfgV] using hc.cells.1
  unfold machine.plan
  step as ⟨x, hx⟩
  obtain rfl : x = c.cells.val[i.val] := by simp [hx]
  have ok := hc.cells.2 _ (List.mem_map_of_mem (f := cellV) (List.getElem_mem h))
  step with begun_spec c hc as ⟨b, hb⟩
  have t : (core.num.U64.saturating_add (core.num.U64.saturating_add b c.period) c.period).val = till (cfgV c) now.val := by
    rw [sat_add, sat_add, hb, till, show (cfgV c).period = c.period.val from rfl]; omega
  iterate 2 rw [lift, bind_tc_ok]
  step as ⟨j, hj⟩
  have hj : j.val = i.val := by scalar_tac
  step with digest_spec c _ (by simpa [cfgV] using hc.issuer) (by simpa [cellV] using ok.1) as ⟨a, ha⟩
  step as ⟨v, hv⟩
  have g : (cfgV c).cells.getD i.val ⟨[], []⟩ = cellV c.cells.val[i.val] := by simp [cfgV, h]
  refine ⟨by simp only [planV, plan, g, ha, hj, hv, t]; rfl, ?_, by simpa [planV, hj, cfgV] using h⟩
  have := ok.2
  simp only [planV, hv]
  split at this
  · exact this.length.2
  · exact (congrArg List.length this).trans_le (by simp)

include hc in
theorem start_spec (op : U8) (field origin : S) (now : U64) :
    machine.start c m op field origin now ⦃ r m' =>
      Sim c r m' (start (cfgV c) (memV m) op.val (bytesV field.val) (bytesV origin.val) now.val) ⦄ := by
  unfold machine.start start
  have o3 : op = machine.FORGET ↔ op.val = 3 := by scalar_tac
  have o1 : op = machine.REFILL ↔ op.val = 1 := by scalar_tac
  have o0 : op = machine.SHOW ↔ op.val = 0 := by scalar_tac
  have l : c.cells.val.length ≤ 16 := by simpa [cfgV] using hc.cells.1
  have l' : (cfgV c).cells.length = c.cells.val.length := List.length_map _
  simp only [o3, o0, o1]
  split
  · simp [Sim, atV, actionV, Action.bytes, At.Inv]
  split
  · unfold machine.show
    step as ⟨os, hos⟩
    apply WP.spec_bind (choose_spec c os.deref origin fun o ho => by
      have : offerV o ∈ L.readOffers (bytesV field.val) := by
        rw [← show _ = L.readOffers _ from hos]; exact List.mem_map_of_mem (by simpa using ho)
      obtain ⟨x, hx, e⟩ := List.mem_map.1 this
      have e : x.challenge = challengeV o.challenge := congrArg Client.Offer.challenge e
      exact e ▸ (readOffers_wf hx).1)
    intro r hr
    simp only [deref_val', hos] at hr
    rw [← hr]
    cases r with
    | Err e => simp only [resV]; step as ⟨r, hr⟩; exact hr ..
    | Ok i =>
      have lt : i.val < c.cells.val.length := by
        unfold choose at hr
        split at hr
        · cases hr
        · exact l' ▸ first_lt hr.symm
      simp only [resV, pairV]
      split
      · rw [if_pos (show (memV m).shown = true by assumption)]; step as ⟨r, hr⟩; exact hr ..
      rw [if_neg (show ¬ (memV m).shown = true by assumption)]
      step with plan_spec c hc _ i now lt as ⟨p, h1, h2, h3⟩
      exact ⟨rfl, by simp only [atV, h1, k_auth], by simp [actionV, Action.bytes], k_auth ▸ h1 ▸ h2⟩
  have bad : ¬ (op.val = 1 ∧ (bytesV field.val).length = 1 ∧ ((bytesV field.val).headD 0).toNat < (cfgV c).cells.length) →
      (do let p ← machine.fail .Malformed; .ok (p, m)) ⦃ r m' => Sim c r m' (if op.val = 1 ∧ (bytesV field.val).length = 1 ∧
        ((bytesV field.val).headD 0).toNat < (cfgV c).cells.length then
        (memV m, .dueRead (plan (cfgV c) 1 ((bytesV field.val).headD 0).toNat now.val), .read 0) else stop (memV m) .malformed) ⦄ := by
    intro n; rw [if_neg n]; step as ⟨r, hr⟩; exact hr ..
  split
  swap; · exact bad fun h => ‹¬ _› h.1
  split
  swap; · exact bad fun h => by have := h.2.1; rw [len_bytesV] at this; scalar_tac
  step as ⟨x, hx⟩
  have hd : ((bytesV field.val).headD 0).toNat = x.val := by
    obtain ⟨y, e⟩ := List.length_eq_one_iff.1 (show field.val.length = 1 by scalar_tac)
    simp [hx, e, bytesV]
  step as ⟨i, hi⟩
  have hi : i.val = x.val := by scalar_tac
  split
  swap; · exact bad fun h => by have := h.2.2; rw [hd, l'] at this; scalar_tac
  rw [if_pos ⟨‹_›, by rw [len_bytesV]; scalar_tac, by rw [hd, l']; scalar_tac⟩, hd]
  step as ⟨j, hj⟩
  have hj : j.val = x.val := by scalar_tac
  step with plan_spec c hc _ j now (by scalar_tac) as ⟨p, h1, h2, h3⟩
  rw [k_refill, hj] at h1
  exact ⟨rfl, by simp only [atV, h1], by simp [actionV, Action.bytes], h1 ▸ ⟨h2, h3⟩⟩

include hc in
theorem lasting_spec (p d) : machine.lasting c p d ⦃ r => r.map entryV = lasting (cfgV c) (planV p) (consV d) ⦄ := by
  unfold machine.lasting lasting
  step with begun_spec c hc as ⟨b, hb⟩
  step as ⟨o, ho⟩
  rw [hb] at ho
  erw [← ho]
  cases o with
  | none => exact (WP.spec_ok _).2 rfl
  | some e =>
    have : e.not_after < p.till ↔ ¬ (planV p).till ≤ (entryV e).na := by simp only [planV, entryV]; scalar_tac
    dsimp only
    split
    · exact (WP.spec_ok _).2 (Option.filter_eq_none_iff.2 (by rintro _ ⟨⟩; simpa using this.1 ‹_›)).symm
    · exact (WP.spec_ok _).2 (Option.filter_eq_some_iff.2 ⟨rfl, by exact decide_eq_true (not_not.1 (mt this.2 ‹_›))⟩).symm

include hc in
theorem listed_spec (p old new ev) (h : (atV (.List p old new)).Inv (cfgV c)) :
    machine.listed c p old new ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.List p old new)) (ev₀ ev)) ⦄ := by
  unfold machine.listed
  step as ⟨r, hr, hl⟩
  rw [show json.MAX_LEN.val = maxList by unfold json.MAX_LEN; rfl] at hr
  simp only [atV, step, ← hr]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok t =>
    simp only [resV, orStop, listed]
    step as ⟨r, hr⟩
    rw [deref_val'] at hr
    erw [← hr]
    cases r with
    | Err e => simp only [resV]; step as ⟨r, hr⟩; exact hr ..
    | Ok d =>
      simp only [resV]
      step as ⟨u, hu⟩
      rw [deref_val'] at hu
      change _ = requestUrl _ (consV d).listed.uri at hu
      rw [← hu]
      cases u with
      | Err e => simp only [resV]; step as ⟨r, hr⟩; exact hr ..
      | Ok u =>
        simp only [resV]
        step with lasting_spec c hc as ⟨key, hkey⟩
        rw [← hkey]
        exact ⟨rfl, rfl, by simp [actionV, Action.bytes], h⟩

theorem due_swap_spec (p ev) (h : (atV (.DueSwap p)).Inv (cfgV c)) :
    machine.due_swap c m p ev ⦃ r m' => Sim c r m' (step (cfgV c) (memV m) (atV (.DueSwap p)) (ev₀ ev)) ⦄ := by
  unfold machine.due_swap
  step as ⟨r, hr⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err e => simp only [resV, orStop]; step as ⟨r, hr⟩; exact hr ..
  | Ok b =>
    simp only [resV, orStop, id]
    split
    · exact need_key_spec c m p (by simpa [planV, atV, At.Inv] using h)
    · step as ⟨r, hr⟩; exact hr ..

theorem body_eq {v : V} {s : S} {n : ℕ} (hn : n = v.length - num(digestBytes)) (h : s.val = v.val.take n) :
    bytesV s.val = body (vV v) := by simp [body, h, hn, bytesV, List.map_take]
theorem tag_eq {v : V} {l : List U8} {n : ℕ} (hn : n = v.length - num(digestBytes)) (h : l = v.val.drop n) :
    bytesV l = tagOf (vV v) := by simp [tagOf, h, hn, bytesV, List.map_drop]

end Sylvanite.Impl.Tok.Cl
