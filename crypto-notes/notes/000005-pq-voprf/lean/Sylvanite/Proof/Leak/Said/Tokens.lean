import Sylvanite.Proof.Leak.Said.Wallet
import Sylvanite.Proof.Impl.Tokens.MachineDir
/-! What the other calls of code/tokens declassify. -/
open Aeneas Aeneas.Std Result sylvanite_tokens sylvanite_core.Shipped
namespace Sylvanite.Leak.Said
open Of.sylvanite_tokens Impl LeakCode LeakCode.Tokens Says.Tokens Plain
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem ct_eq_eq (a b : Slice U8) : bytes.ct_eq a b = ok (decide (a.val = b.val)) := by
  obtain ⟨r, e, rfl⟩ := WP.spec_imp_exists (Tok.ct_eq_spec a b)
  simp only [e, Tok.bytesV_inj]
theorem eq_eq (a b : Slice U8) : bytes.eq a b = ok (decide (a.val = b.val)) := by
  obtain ⟨r, e, rfl⟩ := WP.spec_imp_exists (Tok.eq_spec a b)
  simp only [e, Tok.bytesV_inj]

theorem mac_mac (k m) : pubs (mac.mac.tr Of.shake.tr k m) = [] := by read_marks []; rfl
theorem sha256 (m) : pubs (sha256.sha256.tr m) = [] := by read_marks []; rfl
theorem encode (m) : pubs (b64.encode.tr m) = [] := by read_marks []; rfl
theorem offer (o now) : pubs (origin.offer.tr Of.shake.tr o now) = [] := by read_marks []; rfl
theorem write_credential (c) : pubs (auth.write_credential.tr c) = [] := by read_marks []; rfl
theorem write_wallet (w) : pubs (record.write_wallet.tr w) = [] := by read_marks []; rfl
theorem token_input (t) : pubs (message.token_input.tr t) = [] := by read_marks []; rfl
theorem write_request (k i b x) : pubs (message.write_request.tr k i b x) = [] := by read_marks []; rfl

theorem origin_open_end (o d now) : pubs (origin.open_end.tr Of.shake.tr o d now) = openEnd o d now := by
  read_marks []; simp only [openEnd, ct_eq_eq, given_ok, Array.val_to_slice, decide_eq_true_eq]
theorem origin_check (o c now) : pubs (origin.check.tr Of.shake.tr o c now) = originCheck o c now := by read_marks []; rfl

theorem machine_pick (c p l) : pubs (machine.pick.tr c p l) = pick c p l := by
  read_marks []
  unfold pick; congr 1; funext ⟨found, rest, i⟩
  simp only [fit, eq_eq, given_ok, Array.val_to_slice, deref_val, core.option.Option.is_none]
  congr 2; funext x; congr 1; funext b
  by_cases b <;> by_cases found.isNone <;> by_cases x.ends < p.till <;> simp [*]
theorem machine_others (c p l) : pubs (machine.others.tr c p l) = others c p l := by
  read_marks []
  unfold others; congr 1; funext ⟨out, i⟩
  simp only [fit, eq_eq, given_ok, Array.val_to_slice, deref_val]
  congr 2; funext x; congr 1; funext b
  by_cases b <;> by_cases x.ends < p.till <;> simp [*]
theorem wallet_eq (w : Slice record.Held → Pubs) (ev) :
    (given machine.MAX_RECORD fun n => givenOk (machine.bytes ev n) fun b => readWallet b.deref) ++
      givenOk (machine.wallet ev) (fun x => w x.2.held.deref) = wallet w ev := by
  obtain ⟨n, e, h⟩ := WP.spec_imp_exists Tok.Cl.max_record
  have h : n.val = 2 ^ 24 := h
  cases ev <;> simp only [machine.wallet, e, machine.bytes, machine.error, wallet, givenOk, givenSome, given_bind, given_ok,
    core.result.Result.Insts.CoreOpsTry.branch, residual] <;> try rfl
  split
  · rw [if_pos (by scalar_tac)]
    simp only [given_ok, given_bind]
    congr 2; funext o; cases o
    · rfl
    · dsimp only [Option.elim]; split <;> rfl
  · rw [if_neg (by scalar_tac)]; simp only [given_ok, residual]; rfl
theorem machine_step (c m a ev) : pubs (machine.step.tr c m a ev) = step c a ev := by
  read_marks [machine.times machine.list machine.responses]
  cases a <;> first | rfl | exact wallet_eq .. | skip
  simp only [step, ← wallet_eq]
  exact (List.append_nil _).symm.trans (congrArg _ (((given_nil _).symm.trans (by congr 1; funext r; cases r <;> rfl))))

theorem engine_perform (e a x) : pubs (engine.perform.tr Of.shake.tr inst traces e a x) = perform e a x := by
  read_marks []
  cases a <;> try rfl
  simp only [perform]
  split
  · rw [List.getElem?_eq_none (by scalar_tac)]; cases e.key <;> rfl
  obtain ⟨i, hi, -⟩ := WP.spec_imp_exists (Usize.add_spec (x := e.next) (y := 1#usize) (by scalar_tac))
  obtain ⟨⟨s, back⟩, hs, h, -⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec e.states e.next (by scalar_tac))
  rw [List.getElem?_eq_getElem (by scalar_tac), ← h]
  simp only [hi, alloc.vec.Vec.index_mut_slice_index, hs, given_ok]; rfl
theorem engine_resume (c : engine.Client Key State) (ev now) : pubs (engine.resume.tr c ev now) = resume c ev := by
  read_marks []; rfl
theorem engine_begin (c : engine.Client Key State) (op f o now) : pubs (engine.begin.tr c op f o now) = begin c op f o now := by
  read_marks [machine.start]; rfl
theorem engine_new (c s) : pubs (engine.new.tr inst traces c s) = Says.Tokens.new c := by read_marks [accept.config_ok]; rfl
theorem engine_coins (c a) : pubs (engine.coins.tr inst traces c a) = [] := by read_marks []; rfl
/-- In the states whose step declassifies nothing. -/
theorem inner (c a x now) (h : ∀ ev, step c.config c.at ev = []) :
    pubs (engine.inner.tr Of.shake.tr inst traces c a x now) = x.elim [] (perform c.engine a) := by
  read_marks []
  cases a <;> simp only [given_ok, resume, h, given_nil, List.append_nil] <;> rfl

theorem inner_nil (c a x now) (h : ∀ ev, step c.config c.at ev = []) (k : ∀ y, perform c.engine a y = []) :
    pubs (engine.inner.tr Of.shake.tr inst traces c a x now) = [] := by
  rw [inner c a x now h]; cases x
  exacts [rfl, k _]

theorem desk_open (c k op s) : pubs (desk.open.tr inst traces c k op s) = deskOpen c op := by
  read_marks []
  unfold deskOpen; congr 1; funext b
  by_cases b <;> by_cases op = machine.SHOW <;> by_cases op = machine.REFILL <;> by_cases op = machine.FORGET <;> simp [*]
theorem desk_answers (d : desk.Desk Key State) (st r u n s) : pubs (desk.answers.tr d st r u n s) = [] := by read_marks []; rfl
theorem desk_start (d f now) : pubs (desk.start.tr inst traces d f now) = deskStart d f now := by read_marks []; rfl
theorem desk_resume (d ev now) : pubs (desk.resume.tr inst traces d ev now) = deskResume d ev now := by
  read_marks []
  unfold deskResume; congr 1; funext ⟨h, _⟩; cases h <;> rfl
theorem desk_inner (d x now) (h : ∀ ev, step d.client.config d.client.at ev = []) :
    pubs (desk.inner.tr Of.shake.tr inst traces d x now) = x.elim [] (perform d.client.engine d.todo) := by
  read_marks [engine.inner]; exact inner _ _ _ _ h

theorem desk_inner_nil (d x now) (h : ∀ ev, step d.client.config d.client.at ev = []) (k : ∀ y, perform d.client.engine d.todo y = []) :
    pubs (desk.inner.tr Of.shake.tr inst traces d x now) = [] := by
  rw [desk_inner d x now h]; cases x
  exacts [rfl, k _]
theorem desk_pass (c s) (k : desk.Clerk) (w ev now) :
    pubs (desk.resume.tr inst traces ⟨c, s, { k with stage := desk.PASS }, w⟩ ev now) = if k.last < now then [] else resume c ev := by
  rw [desk_resume, deskResume, desk.heard]
  by_cases h : k.last < now <;> simp [h, desk.PASS, desk.IDLE, desk.WORK]

theorem serve_admit (o keys field now) :
    pubs (serve.admit.tr Of.shake.tr inst traces o keys field now) = admits o keys field now := by
  read_marks [auth.read_credential]
  unfold admits; congr 2; funext c; congr 2; funext x
  split
  · rw [List.getElem?_eq_getElem (by scalar_tac)]
    exact given_spec (Slice.index_usize_spec keys x.key (by scalar_tac)) fun _ h => h ▸ rfl
  · rw [List.getElem?_eq_none (by scalar_tac)]; rfl

theorem one_eq (keys p) (i : Usize) (h1 : i.val < p.keys.length) (h2 : i.val < p.requests.length) :
    pubs (serve.one.tr inst traces keys p i) = one keys p i.val := by
  read_marks []
  obtain ⟨o, e1, ho⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec p.keys i h1)
  obtain ⟨r, e2, hr⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec p.requests i h2)
  simp only [one, givenSome, alloc.vec.Vec.index_slice_index, e1, e2, given_ok, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, ← ho, ← hr, Option.join_some]
  rcases o with _ | k
  · rfl
  simp only [Option.elim, Option.bind_some]
  split
  · rw [List.getElem?_eq_getElem (by scalar_tac)]
    exact given_spec (Slice.index_usize_spec keys k (by scalar_tac)) fun _ h => h ▸ rfl
  · rw [List.getElem?_eq_none (by scalar_tac)]

theorem answer_loop {keys} {p : issuer.Plan} {x xs y} (h1 : p.keys.length = p.requests.length)
    (h : Iter (fun (a, i) => serve.answer_loop.body inst keys p.form p.requests p.keys p.charge a i) x xs y) :
    (xs.flatMap fun s => if s.2 < p.requests.len then pubs (serve.one.tr inst traces keys p s.2) else []) =
      (List.range' x.2.val (p.requests.length - x.2.val)).flatMap (one keys p) := by
  induction h with
  | @done x y e =>
    obtain ⟨a, i⟩ := x
    simp only [serve.answer_loop.body] at e
    split at e
    · obtain ⟨_, _, e⟩ := bind_eq_ok e
      obtain ⟨_, _, e⟩ := bind_eq_ok e
      obtain ⟨_, _, e⟩ := bind_eq_ok e
      cases Result.ok_injective e
    · rw [show p.requests.length - (a, i).2.val = 0 by simp only; scalar_tac]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, if_neg ‹_›]; rfl
  | @cont x x' xs y e _ ih =>
    obtain ⟨a, i⟩ := x
    simp only [serve.answer_loop.body] at e
    split at e
    · obtain ⟨_, g1, e⟩ := bind_eq_ok e
      obtain ⟨_, g2, e⟩ := bind_eq_ok e
      obtain ⟨j, g3, e⟩ := bind_eq_ok e
      cases Result.ok_injective e
      obtain ⟨j', g4, hj⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      obtain rfl := Result.ok_injective (g4.symm.trans g3)
      have hj : j'.val = i.val + 1 := by scalar_tac
      rw [List.flatMap_cons, ih, show p.requests.length - i.val = (p.requests.length - j'.val) + 1 by scalar_tac,
        List.range'_succ, List.flatMap_cons, hj, if_pos ‹_›, one_eq keys p i (by scalar_tac) (by scalar_tac)]
    · cases Result.ok_injective e

theorem answer_eq (keys p r) (e : serve.answer inst keys p = ok r) : pubs (serve.answer.tr inst traces keys p) = answer keys p := by
  read_marks [serve.one]
  unfold serve.answer at e
  unfold answer
  dsimp only at e
  split
  · rw [if_neg (by scalar_tac)]
  rw [if_neg ‹_›] at e
  obtain ⟨a, h, -⟩ := bind_eq_ok e
  obtain ⟨xs, it⟩ := Iter.of_ok h
  rw [if_pos (by scalar_tac), each_iter it, List.range_eq_range']
  exact answer_loop (by scalar_tac) it

end Sylvanite.Leak.Said
