import Sylvanite.Proof.Impl.Tokens.MachineRun
/-! machine.rs computes its model, and does not panic. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

variable (c : accept.Config) (hc : ConfigOk (cfgV c)) (m : machine.Memory)

theorem refund_fail (t : U64) (e : RErr) :
    machine.refund t (.Fail e) ⦃ r => Sim c r m (refund (memV m) t.val (.fail (errV e))) ⦄ :=
  WP.spec_mono (refund_spec t (.Fail e) trivial) fun _ hr => hr ..

theorem bind_ok_eta {α} (x : Result α) : (do let v ← x; .ok v) = x := bind_pure x
theorem len_asV {n} (l : List (Array U8 n)) : (asV l).length = l.length := List.length_map _
theorem len_vsV (l : List V) : (vsV l).length = l.length := List.length_map _

include hc in
theorem drawn_spec (p e ev) (h : (atV (.Nonces p e)).Inv (cfgV c)) :
    machine.drawn c p e ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.Nonces p e)) (eventV ev).nonces) ⦄ := by
  unfold machine.drawn
  obtain ⟨h1, h2⟩ := ok2 h
  apply size_spec c hc
  intro n hn
  have pos : 1 ≤ (cfgV c).count := by
    have := hc.batch; unfold Config.count; split <;> omega
  cases ev
  case Bytes b =>
    have bad : ¬ b.length = n.val → machine.refund p.now (.Fail .Malformed) ⦃ r =>
        Sim c r m (step (cfgV c) (memV m) (atV (.Nonces p e)) (eventV (.Bytes b)).nonces) ⦄ := by
      intro q
      simp only [atV, eventV, BEvent.nonces]
      split_ifs with d
      · simp only [step]
        rw [if_neg (by simp [chunks] at d ⊢; scalar_tac)]; exact refund_fail c m _ _
      · exact refund_fail c m _ _
    simp only [machine.bytes]
    split
    · simp only [bind_tc_ok]
      split
      · exact bad (by scalar_tac)
      · have q : b.val.length = n.val := by scalar_tac
        step as ⟨ns, hns⟩
        rw [deref_val'] at hns
        have l : (chunks (bytesV b.val)).length = (cfgV c).kind.outputs * (cfgV c).count := by
          simp only [chunks, List.length_map, List.length_range, len_bytesV]; omega
        have l' : ns.val.length = c.kind.outputs.val * (cfgV c).count := by rw [← len_asV, hns, l]; rfl
        step with inputs_spec c p e ns.deref 0#usize h2 (by
          simp only [Slice.length, deref_val', l']; simpa using Nat.le_mul_of_pos_right _ pos) as ⟨v, hv⟩
        simp only [clone_vec, bind_tc_ok, WP.spec_ok, atV, eventV, BEvent.nonces, vV_eq, len_bytesV]
        rw [if_pos (by omega)]
        simp only [step]
        rw [if_pos l, ← hns]
        exact ⟨rfl, rfl, by simp only [actionV, hv, deref_val']; rfl, h.1, h.2, hns ▸ l, pos, nofun⟩
    · simp only [bind_tc_ok]; exact bad (by scalar_tac)
  all_goals simp only [machine.bytes, machine.error, bind_tc_ok]; exact refund_fail c m _ _

include hc in
@[step] theorem form_spec : machine.session_form c ⦃ r => r.val = (cfgV c).form ⦄ := by
  unfold machine.session_form Config.form
  step as ⟨i, hi, h1, h2⟩
  split
  · rw [if_pos (by scalar_tac)]; simp
  · rw [if_neg (by scalar_tac)]; exact c_form c.kind

include hc in
theorem blinded_spec (p e ns rs ev) (h : (atV (.Blind p e ns rs)).Inv (cfgV c)) :
    machine.blinded c p e ns rs ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.Blind p e ns rs)) (ev₀ ev)) ⦄ := by
  unfold machine.blinded
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨h1, h2⟩ := ok2 ⟨a1, a2⟩
  have := outs c hc
  step as ⟨r, hr, hl⟩
  simp only [atV, step, show (ev₀ ev).toBytes (cfgV c).kind.maxRequest = _ from hr.symm]
  cases r with
  | Err e => simp only [resV, orStop]; apply WP.spec_mono (fail_spec _); intro r hr; exact hr ..
  | Ok b =>
    have hl := (hl _ rfl).1
    simp only [resV, orStop, clone_vec, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨i, hi⟩
    step as ⟨v, hv⟩
    have e1 : vV v = request (cfgV c) (planV p) (entryV e) (vV b) := by
      rw [hv, request, Request.enc, L_sha, ← ha, hi]
      simp [cfgV, kindV, planV, bytesV]
    have lv : (vV v).length ≤ 2 ^ 18 := by
      rw [e1]; refine (Request.length_enc_le _).trans ?_; simp only [vV_eq, len_bytesV]; scalar_tac
    have a4' : rs.val.length < (cfgV c).count := len_vsV _ ▸ a4
    have cn := (WP.spec_imp_exists (count_spec c hc)).choose_spec.2
    step as ⟨rs1, hrs⟩
    step as ⟨k, hk, k1, k2⟩
    have e2 : vsV rs1.val = vsV rs.val ++ [request (cfgV c) (planV p) (entryV e) (vV b)] := by
      rw [hrs, ← e1]; simp [vsV]
    have a6 : ∀ r ∈ vsV rs1.val, r.length ≤ 2 ^ 18 := by
      rw [e2, ← e1]; intro r hr
      rcases List.mem_append.1 hr with q | q
      · exact a5 r q
      · rw [List.mem_singleton.1 q]; exact lv
    rw [← e2, blinded, len_vsV, ← hk]
    split
    · rw [if_pos (by scalar_tac)]
      step with inputs_spec c p e ns.deref rs1.len h2 (by
        simp only [Slice.length, deref_val']
        rw [← len_asV, a3, ← hk, mul_comm]; exact Nat.mul_le_mul_left _ (by scalar_tac)) as ⟨x, hx⟩
      exact ⟨rfl, rfl, by simp only [actionV, hx, deref_val']; rfl, a1, a2, a3, by rw [len_vsV]; scalar_tac, a6⟩
    · rw [if_neg (show ¬ rs1.val.length < k.val by scalar_tac)]
      have body : (if k > 1#usize then message.join_requests rs1.deref else rs1.index_usize 0#usize) ⦃ r => vV r = if 1 < k.val then encRequests (vsV rs1.val) else (vsV rs1.val).headD [] ⦄ := by
        split
        · rw [if_pos (by scalar_tac)]
          simpa only [deref_val'] using c_join_requests rs1.deref (by scalar_tac) fun r hr => by
            simpa using a6 (vV r) (List.mem_map_of_mem (by simpa using hr))
        · rw [if_neg (by scalar_tac)]
          step as ⟨y, hy⟩
          obtain ⟨z, zs, q⟩ := List.exists_cons_of_length_pos (l := rs1.val) (by scalar_tac)
          simp [hy, q, vsV]
      simp only [alloc.vec.Vec.index_slice_index, bind_ok_eta]
      apply WP.spec_bind body
      intro bd hbd
      step as ⟨f, hf⟩
      step as ⟨i4, h4⟩
      have : k.val * i4.val ≤ 16 * 8545 := Nat.mul_le_mul k2 (by omega)
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      exact ⟨rfl, rfl, by simp only [actionV, hbd, hf, h6, h5, h4]; rfl, a1, a2, a3⟩

theorem allParts_length {l r} (h : allParts l = .ok r) : r.length = l.length := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases x with
    | none => cases h
    | some t =>
      rw [allParts] at h
      cases q : allParts xs <;> rw [q] at h <;> cases h
      simp [ih q]

include hc in
theorem responses_spec (ev) : machine.responses c ev ⦃ r => resV (fun l => vsV l.val) r = responses (cfgV c) (ev₀ ev) ∧
    ∀ l, r = .Ok l → l.length = (cfgV c).count ⦄ := by
  cases ev
  case Reply st md b =>
    simp only [machine.responses, ev₀, eventV, BEvent.plain, responses]
    split
    · rw [if_pos (by scalar_tac)]; simp only [WP.spec_ok]; exact ⟨rfl, nofun⟩
    rw [if_neg (by scalar_tac)]
    step as ⟨f, hf⟩
    step as ⟨v, hv⟩
    step as ⟨q, hq⟩
    rw [deref_val', deref_val', ← vV_eq v, hv, hf, ← vV_eq md] at hq
    split
    · rw [if_neg (show ¬ vV md ≠ _ from not_not.2 (hq.1 ‹_›))]
      step as ⟨k, hk, k1, k2⟩
      split
      · rw [if_pos (by scalar_tac)]
        step as ⟨j, hj, j1, j2⟩
        step with alloc.vec.from_elem_spec kind.Kind.Insts.CoreCloneClone c.kind j rfl as ⟨ks, hks, hks'⟩
        apply WP.spec_bind (c_split b.deref ks.deref)
        intro r hr
        simp only [deref_val', hks, List.map_replicate, hj] at hr
        rw [show orElse .malformed (readResponses (List.replicate (cfgV c).count (cfgV c).kind) (vV b)) = _ from hr.symm]
        cases r with
        | Err x =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
            WP.spec_ok]
          exact ⟨rfl, nofun⟩
        | Ok x =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          apply WP.spec_mono (all_parts_spec _)
          intro y hy
          rw [deref_val'] at hy
          refine ⟨hy, ?_⟩
          rintro l rfl
          have l1 := allParts_length hy.symm
          have : readResponses (List.replicate (cfgV c).count (kindV c.kind)) (bytesV b.val) = some (x.val.map (Option.map vV)) := by
            cases q : readResponses (List.replicate (cfgV c).count (kindV c.kind)) (bytesV b.val) <;> rw [q] at hr <;> cases hr
            rfl
          have l2 := (((readResponses_iff (by intro k hk; rw [List.eq_of_mem_replicate hk]; exact hc.kind)
            (by simp; omega) _ _).1 this).1).length_eq
          rw [len_vsV] at l1
          simp only [List.length_replicate] at l2
          exact l1.trans l2.symm
      · rw [if_neg (by scalar_tac)]
        step as ⟨o, ho⟩
        refine ⟨by simp [resV, ho, vsV], ?_⟩
        rintro _ ⟨⟩
        have : o.val.length = 1 := by simp [ho]
        scalar_tac
    · rw [if_pos (show vV md ≠ _ from mt hq.2 ‹_›)]; simp only [WP.spec_ok]; exact ⟨rfl, nofun⟩
  all_goals simp only [machine.responses, machine.error, bind_tc_ok, WP.spec_ok]; exact ⟨rfl, nofun⟩

include hc in
theorem posted_spec (p e ns ev) (h : (atV (.Post p e ns)).Inv (cfgV c)) :
    machine.posted c p e ns ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.Post p e ns)) (ev₀ ev)) ⦄ := by
  unfold machine.posted
  apply WP.spec_bind (responses_spec c hc ev)
  rintro r ⟨hr, hl⟩
  simp only [atV, step, ← hr]
  have cn := (WP.spec_imp_exists (count_spec c hc)).choose_spec.2
  cases r with
  | Err x => exact refund_fail c m _ _
  | Ok l =>
    have hl := hl _ rfl
    simp only [resV, orRefund, clone_vec, bind_tc_ok]
    step as ⟨y, hy⟩
    obtain ⟨z, zs, q⟩ := List.exists_cons_of_length_pos (l := l.val) (by scalar_tac)
    exact ⟨rfl, rfl, by simp [actionV, Action.bytes, hy, q, vsV], h.1, h.2.1, h.2.2, by rw [len_vsV]; exact hl,
      by omega, by simp⟩

include hc in
theorem finalized_spec (p e ns ys ps i ev) (h : (atV (.Finalize p e ns ys ps i)).Inv (cfgV c)) :
    machine.finalized c p e ns ys ps i ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.Finalize p e ns ys ps i)) (ev₀ ev)) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨h1, h2⟩ := ok2 ⟨a1, a2⟩
  have o := outs c hc
  have cn := (WP.spec_imp_exists (count_spec c hc)).choose_spec.2
  cases ev
  case Outputs out =>
    simp only [machine.finalized, atV, step, ev₀, eventV, BEvent.plain, len_asV, len_vsV] at a3 a4 a6 ⊢
    change _ = i.val * c.kind.outputs.val at a6
    split
    · rw [if_pos (by simp only [cfgV, kindV]; scalar_tac)]; apply WP.spec_mono (fail_spec _); intro r hr; exact hr ..
    rw [if_neg (by simp only [cfgV, kindV]; scalar_tac)]
    have : i.val * c.kind.outputs.val ≤ 16 * 31 := Nat.mul_le_mul (by omega) o.2.1
    apply WP.spec_bind (extend_spec _ ys out.deref (fun x _ => by
      obtain ⟨y, e, rfl⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 x fun _ _ => rfl)
      exact e) (by scalar_tac))
    intro zs hz
    have ez : asV ys.val ++ asV out.val = asV zs.val := by simp [hz, asV]
    have lz : zs.val.length = (i.val + 1) * c.kind.outputs.val := by rw [hz, add_mul]; simp; scalar_tac
    step as ⟨j, hj⟩
    rw [ez, ← hj]
    split
    · rw [if_pos (by scalar_tac)]
      simp only [clone_vec, bind_tc_ok]
      step as ⟨y, hy⟩
      exact ⟨rfl, rfl, by simp [actionV, Action.bytes, hy, vsV, show j.val < ps.val.length by scalar_tac], a1, a2,
        by rwa [len_asV], by rwa [len_vsV], by scalar_tac, by rw [len_asV, lz, hj]; rfl⟩
    · rw [if_neg (by scalar_tac)]
      step as ⟨got, hg⟩
      simp only [deref_val'] at hg
      refine ⟨rfl, by simp only [atV, hg], by simp [actionV, Action.bytes], ?_, ?_⟩
      · refine ⟨List.ne_nil_of_length_pos ?_, by
          have : (cfgV c).kind.outputs * (cfgV c).count ≤ 31 * 16 := Nat.mul_le_mul o.2.1 (by omega)
          simp only [signed, List.length_zipWith, len_asV]; omega⟩
        have : 0 < (cfgV c).kind.outputs * (cfgV c).count := Nat.mul_pos o.1 (by omega)
        have : 0 < (i.val + 1) * c.kind.outputs.val := Nat.mul_pos (by omega) o.1
        simp only [signed, List.length_zipWith, len_asV]; omega
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        simpa [signed] using a1
  all_goals simp only [machine.finalized, machine.error, bind_tc_ok]; apply WP.spec_mono (fail_spec _); intro r hr; exact hr ..

theorem add_read_spec (p got ev) (h : (atV (.AddRead p got)).Inv (cfgV c)) :
    machine.add_read c p got ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.AddRead p got)) (evW ev)) ⦄ := by
  unfold machine.add_read
  apply WP.spec_bind (wallet_spec ev)
  rintro r ⟨hr, hl⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err x => exact refund_fail c m _ _
  | Ok x =>
    obtain ⟨old, w⟩ := x
    obtain ⟨h1, h2, h3⟩ := hl _ rfl
    simp only [resV, orRefund, Prod.map, top, uncurry] at h1 h2 h3 ⊢
    step with others_spec as ⟨o, ho⟩
    rw [deref_val'] at ho
    have sub : (o.val.map credV).Sublist (w.held.val.map credV) := ho ▸ List.filter_sublist
    have : o.length ≤ 1024 := by have := sub.length_le; simp at this; scalar_tac
    have : got.deref.length ≤ 1024 := by simpa using h.1.2
    step as ⟨held, hh⟩
    step as ⟨v, hv⟩
    have e : held.val.map credV = add (others (cfgV c).kind.value (planV p) (walletV w).held) (got.val.map credV) := by
      rw [show others (cfgV c).kind.value (planV p) (walletV w).held = _ from ho.symm]
      simp [hh, add, maxHeld, List.map_drop]
    apply WP.spec_bind (write_wallet' ⟨v, held⟩ (by simp [hh]; scalar_tac) (by
      rw [e]; intro y hy
      rcases List.mem_append.1 (List.mem_of_mem_drop hy) with q | q
      · exact h3 y (List.mem_of_mem_filter q)
      · exact h.2 y q))
    intro new hn
    simp only [WP.spec_ok, ← e]
    exact ⟨rfl, rfl, by simp only [actionV, hn, walletV, hv, k_wallet]; rfl, h⟩

theorem add_swap_spec (p got ev) :
    machine.add_swap p got ev ⦃ r => Sim c r m (step (cfgV c) (memV m) (atV (.AddSwap p got)) (ev₀ ev)) ⦄ := by
  unfold machine.add_swap
  step as ⟨r, hr⟩
  simp only [atV, step, ← hr]
  cases r with
  | Err x => exact refund_fail c m _ _
  | Ok b =>
    simp only [resV, orRefund, id]
    split
    · rw [List.length_map]
      apply WP.spec_mono (refund_spec _ (.Count _) trivial)
      intro r hr; exact hr c m
    · exact refund_fail c m _ _

include hc in
/-- For every event, `step` returns what the model returns, and the invariant is kept. -/
theorem step_spec (a : machine.At) (ev : machine.Event) (h : (atV a).Inv (cfgV c)) :
    machine.step c m a ev ⦃ r => Sim c r.1 r.2 (step (cfgV c) (memV m) (atV a) ((eventV ev).typed (atV a))) ⦄ := by
  have w : ∀ {x : Result (machine.At × machine.Action)} {y}, x ⦃ r => Sim c r m y ⦄ →
      (do let p ← x; .ok (p, m)) ⦃ r => Sim c r.1 r.2 y ⦄ := fun hx => WP.spec_bind hx fun r hr => by simpa using hr
  cases a <;> unfold machine.step
  case Idle => exact w (WP.spec_mono (fail_spec _) fun r hr => hr ..)
  case DueRead => exact w (due_read_spec c hc m _ ev h)
  case List => exact w (listed_spec c hc m _ _ _ ev h)
  case DueSwap => exact due_swap_spec c m _ ev h
  case TakeRead => exact w (take_read_spec c m _ ev)
  case TakeSwap => exact w (take_swap_spec c m _ ev h)
  case KeyRead => exact w (key_read_spec c hc m _ _ ev h)
  case KeyCheck => exact w (key_check_spec c hc m _ _ _ ev h)
  case KeyOld => exact key_old_spec c hc m _ _ _ ev h
  case KeyGet => exact w (key_fetched_spec c m _ _ _ ev h)
  case KeyNew => exact key_new_spec c hc m _ _ _ _ ev h
  case KeySeal => exact w (key_seal_spec c m _ _ _ _ ev h)
  case KeySwap => exact w (key_swap_spec c m _ _ ev h)
  case BeginRead => exact w (begin_read_spec c hc m _ _ _ ev h)
  case BeginSwap => exact w (begin_swap_spec c hc m _ _ _ ev h)
  case Nonces => exact w (drawn_spec c hc m _ _ ev h)
  case Blind => exact w (blinded_spec c hc m _ _ _ _ ev h)
  case Post => exact w (posted_spec c hc m _ _ _ ev h)
  case Finalize => exact w (finalized_spec c hc m _ _ _ _ _ _ ev h)
  case AddRead => exact w (add_read_spec c m _ _ ev h)
  case AddSwap => exact w (add_swap_spec c m _ _ ev)
  case RefundRead => exact w (refund_read_spec c m _ _ _ ev h)
  case RefundSwap => exact w (refund_swap_spec c m _ _ _ ev h)
  case ForgetRead => exact w (forget_read_spec c m ev)
  case ForgetSwap => exact w (forget_swap_spec c m ev)

theorem memory_spec : machine.memory ⦃ r => memV r = {} ⦄ := by simp [machine.memory, memV, bytesV]

end Sylvanite.Impl.Tok.Cl
