import Refine.Yedoma.Proof.Party.Runs
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]
open Sign (Script)

theorem open_request {h : Holder} {r places f} (e : h.open r places = some (.ok f)) : f.request = r := by
  unfold Holder.open at e
  split at e
  · cases e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_ | sp, -, e⟩ := e
    · cases e
    · obtain ⟨_ | u, -, e⟩ := Option.map_eq_some_iff.1 e <;> cases e
      rfl

theorem ask_spec (B : Further) {c h} (H : IsHolder c h) (F : h.Fixed) (f : party.Flight) (small : f.request.online.val < 2 ^ h.p.n) :
    party.Party.ask c f ⦃ v c' => bytes v.val = (if f.request.approvers.val.testBit h.me then macsFrom h.keys f.name f.request.online
      else []) ∧ IsHolder c' { h with flight := some (.of f) } ⦄ := by
  obtain ⟨valid, me, kme, kn, -⟩ := fixed_facts F
  unfold party.Party.ask
  have me' := H.me
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have bit : j = 1#u32 ↔ f.request.approvers.val.testBit h.me := by
    rw [← me', UScalar.eq_equiv, hj]
    simp [hi, Nat.testBit, Nat.and_comm]
  have H' : IsHolder { c with flight := some f } { h with flight := some (.of f) } := ⟨H.fixed, H.batch, H.run.1, rfl, H.run.2.2⟩
  by_cases b : j = 1#u32
  · rw [if_pos b, if_pos (bit.1 b)]
    have := macs_spec B.toBelow c f true (by rw [H.fixed.2.2.1]; exact F.2.1)
      (UScalar.eq_of_val_eq (by rw [H.me, H.fixed.2.2.1]; exact kme)) (by rw [H.fixed.2.2.1]; exact kn ▸ small)
    step with this as ⟨v, hv⟩
    simp only [ct.open_slice, bind_tc_ok, spec_ok]
    exact ⟨by rw [hv, H.fixed.2.2.1]; rfl, H'⟩
  · rw [if_neg b, if_neg (fun e => b (bit.2 e))]
    simp only [ct.open_slice, bind_tc_ok, spec_ok]
    exact ⟨by simp [bytes], H'⟩

omit X in
theorem clone_request (r : sign.Request) : sign.Request.Insts.CoreCloneClone.clone r ⦃ r' => r' = r ⦄ := by
  have names (v : alloc.vec.Vec items.Name) : alloc.vec.CloneVec.clone items.Name.Insts.CoreCloneClone v = ok v := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := items.Name.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  have opt : core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray 64#usize core.clone.CloneU8) r.approved = ok r.approved := by
    cases r.approved <;> simp [core.option.Option.Insts.CoreCloneClone.clone, array_clone]
  unfold sign.Request.Insts.CoreCloneClone.clone
  simp [names, opt, array_clone, lift]

theorem start_follows (B : Further) {c h} (H : IsHolder c h) (F : h.Fixed) (a : Option party.Approval) (b : Slice U8) :
    Follows (party.Party.start c a b) (h.start (a.map .of) (bytes b.val)) (Matches (bytes ·.val = ·)) IsHolder := by
  intro o h' run
  obtain ⟨valid, me, kme, kn, -⟩ := fixed_facts F
  unfold party.Party.start
  unfold Holder.start at run
  have rq := request_spec B.toBelow c b (by rw [H.me]; exact me)
  rw [H.profile, H.me, H.run.1, H.run.2.2] at rq
  step with rq as ⟨x, hx⟩
  split at run
  · next w e =>
    rw [e] at hx
    obtain rfl := matches_err hx
    cases run
    simpa [Matches, core.result.Result.Insts.CoreOpsTry.branch, passed_on] using H
  · next r places locks e =>
    rw [e] at hx
    obtain ⟨⟨cr, cp, cl⟩, rfl, rfl, rfl, rfl⟩ := matches_ok hx
    dsimp only at e run
    obtain ⟨sets, l0, l1, l2, -, -, lp, ll, ea, eg, -, -⟩ := readStart_ok e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with approves_spec B.toBelow c a cr (by rw [H.me]; exact me) as ⟨y, hy⟩
    rw [H.kid, H.tr, H.me] at hy
    by_cases ap : Approves h.G.kid (tagOf h.G.tr) h.me (a.map .of) (.of cr)
    swap
    · rw [if_pos ap] at run
      cases run
      simpa [hy, orOrder, ap, Matches, passed_on] using H
    rw [if_neg (not_not.2 ap)] at run
    simp only [hy, orOrder, ap, if_true, bind_tc_ok]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨z, opened, run⟩ := run
    have lp : ∀ i ∈ (alloc.vec.Vec.deref cp).val, i.val < c.pool.attempts.val.length := fun i hi => by
      have := lp i.val (List.mem_map_of_mem (by rwa [deref_val] at hi))
      rw [← H.run.1] at this; simpa [Pool.of] using this
    have ll : ∀ i ∈ (alloc.vec.Vec.deref cl).val, i.val < c.pool.gates.val.length := fun i hi => by
      have := ll i.val (List.mem_map_of_mem (by rwa [deref_val] at hi))
      rw [← H.run.1] at this; simpa [Pool.of] using this
    have n1 : cp.val.length ≤ 16 := by simpa [nats] using l2
    have n2 : cl.val.length ≤ 16 := by simpa [nats] using l1.trans l2
    have a1 : cr.attempts.val.length ≤ 16 := by
      have := congrArg List.length ea
      have := List.length_filterMap_le (h.pool.attempts[·]?) (nats cp.val)
      simp only [Request.of, List.length_map, nats] at *; omega
    have a2 : cr.gates.val.length ≤ 16 := by
      have := congrArg List.length eg
      have := List.length_filterMap_le (h.pool.gates[·]?) (nats cl.val)
      simp only [Request.of, List.length_map, nats] at *; omega
    have pos : 0 < card cr.online := by have := valid.sizes; have := sets.1; change card cr.online = _ at this; omega
    step with open_tells B H F cr (alloc.vec.Vec.deref cp) lp (by rwa [deref_val]) pos (by unfold lanes; omega) (by unfold lanes; omega) z
      (by rw [deref_val]; exact opened) as ⟨u, hu⟩
    cases z with
    | error w =>
      obtain rfl := matches_err hu
      cases run
      simpa [Matches, passed_on] using H
    | ok f =>
      obtain ⟨cf, rfl, rfl⟩ := matches_ok hu
      simp only [bind_tc_ok]
      step with claim_spec c _ _ lp ll as ⟨c1, e1, hp1⟩
      rw [deref_val, deref_val, H.run.1] at hp1
      have H1 : IsHolder c1 { h with pool := h.pool.claim (nats cp.val) (nats cl.val) } := by rw [e1]; exact H.pool hp1
      have er : Request.of cf.request = .of cr := open_request opened
      by_cases asks : cf.asks
      · have asks' : (Flight.of cf).asks := asks
        rw [if_pos asks]
        dsimp only at run
        rw [if_pos asks'] at run
        obtain ⟨small, e⟩ := given_some.1 run
        cases e
        have eo : cf.request.online = cr.online := congrArg Request.online er
        have es : cf.request.approvers = cr.approvers := congrArg Request.approvers er
        step with ask_spec B H1 F cf (by rw [eo]; exact small) as ⟨v, c2, hv, H2⟩
        exact ⟨by rw [eo, es] at hv; exact hv, H2⟩
      · have asks' : ¬ (Flight.of cf).asks := asks
        rw [if_neg asks]
        dsimp only at run
        rw [if_neg asks'] at run
        exact send_follows B H1 F cf o h' run

theorem reply_follows (B : Further) {c h} (H : IsHolder c h) (F : h.Fixed) (a : Option party.Approval) (m : Slice U8)
    (pos : 0 < m.val.length) : Follows (party.Party.reply c a m) (h.reply (a.map .of) m) (Matches (bytes ·.val = ·)) IsHolder := by
  intro o h' run
  obtain ⟨valid, me, kme, kn, -⟩ := fixed_facts F
  unfold party.Party.reply
  unfold Holder.reply at run
  have hf := H.run.2.1
  have H0 : IsHolder { c with flight := none } { h with flight := none } := ⟨H.fixed, H.batch, H.run.1, rfl, H.run.2.2⟩
  simp only [core.option.Option.take]
  rcases e : c.flight with _ | f <;> rw [e] at hf <;> rw [← hf] at run
  · cases run
    have : { h with flight := none } = h := by rw [show none = h.flight from hf]
    simpa [Matches, this] using H0
  dsimp only [Option.map_some] at run ⊢
  step with approves_spec B.toBelow { c with flight := none } a f.request (by rw [H0.me]; exact me) as ⟨y, hy⟩
  rw [H0.kid, H0.tr, H0.me] at hy
  by_cases ap : Approves h.G.kid (tagOf h.G.tr) h.me (a.map .of) (.of f.request)
  swap
  · rw [if_pos (by exact ap)] at run
    cases run
    have : y = .Err .Order := by rw [hy]; exact if_neg ap
    simpa [this, Matches, core.result.Result.Insts.CoreOpsTry.branch, passed_on] using H0
  rw [if_neg (not_not.2 (by exact ap))] at run
  have : y = .Ok () := by rw [hy]; exact if_pos ap
  simp only [this, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  by_cases asks : f.asks
  · rw [if_pos asks]
    rw [if_pos (by exact asks)] at run
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, given_some] at run
    obtain ⟨_, ⟨small, -⟩, run⟩ := run
    have sm := summed_spec B.toBelow { c with flight := none } f m (by rw [H0.fixed.2.2.1]; exact F.2.1)
      (UScalar.eq_of_val_eq (by rw [H0.me, H0.fixed.2.2.1]; exact kme)) (by rw [H0.fixed.2.2.1]; exact kn ▸ small)
    step with sm as ⟨z, hz⟩
    rw [H.fixed.2.2.1] at hz
    have len : (bytes m.val).length = m.val.length := by simp [bytes]
    rw [len] at hz
    split at run
    · next bad =>
      cases run
      obtain rfl := matches_err (e := .Malformed) (by simpa [unless', bad, error_bind] using hz)
      simpa [Matches, passed_on] using H0
    · next good =>
      have good : m.val.length = 33 := not_not.1 good
      split at run
      · next bad =>
        cases run
        have bad : ¬ (bytes m.val).tail = macsTo h.keys f.name f.request.approvers := bad
        obtain rfl := matches_err (e := .Test) (by simpa [unless', good, bad, ok_bind] using hz)
        simpa [Matches, passed_on] using H0
      · next fine =>
        have fine : (bytes m.val).tail = macsTo h.keys f.name f.request.approvers := not_not.1 fine
        obtain ⟨_, rfl, -⟩ := matches_ok (b := ()) (by simpa [unless', good, fine, ok_bind] using hz)
        simp only [bind_tc_ok]
        step with clone_request f.request as ⟨r2, hr2⟩
        subst hr2
        exact send_follows B (c := { c with flight := none, approved := some (f.name, f.request) })
          (h := { h with flight := none, approved := some (f.name, .of f.request) })
          ⟨H.fixed, H.batch, H.run.1, rfl, rfl⟩ F { f with asks := false } o h' run
  · rw [if_neg asks]
    rw [if_neg (by exact asks)] at run
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨z, adv, run⟩ := run
    step as ⟨s, hs⟩
    have es : s = slice m.val.tail := by
      rw [← slice_of_val s]; congr 1; simp [hs, List.drop_one]
    step with advance_tells B H0 F f s z (by rw [es]; exact adv) as ⟨u, f1, hu⟩
    cases z with
    | error w =>
      obtain rfl := matches_err hu
      cases run
      simpa [Matches, passed_on] using H0
    | ok g =>
      obtain ⟨_, rfl, rfl⟩ := matches_ok hu
      simp only [bind_tc_ok]
      exact send_follows B H0 F f1 o h' run

theorem close_fixed {h : Holder} (F : h.Fixed) : h.close.Fixed := F

theorem sign_follows (B : Further) {c h} (H : IsHolder c h) (F : h.Fixed) (a : Option party.Approval) (m : Slice U8) :
    Follows (party.Party.sign c a m) (h.sign (a.map .of) m) (Matches (bytes ·.val = ·)) IsHolder := by
  intro o₀ h' run₀
  obtain ⟨⟨o, h1⟩, run, e⟩ := Option.map_eq_some_iff.1 run₀
  clear run₀
  cases e
  dsimp only
  unfold party.Party.sign
  have ans : party.Party.answer c a m ⦃ r c1 => Matches (bytes ·.val = ·) r o ∧ IsHolder c1 h1 ⦄ := by
    unfold party.Party.answer
    step with kind_spec m as ⟨k, hk⟩
    have one : party.REPLY.val = 1 := by simp [party.REPLY]
    have two : party.CLOSE.val = 2 := by simp [party.CLOSE]
    split at run
    · next w e =>
      rw [e] at hk
      obtain rfl := matches_err hk
      cases run
      simpa [Matches, core.result.Result.Insts.CoreOpsTry.branch, passed_on] using H
    · next e =>
      rw [e] at hk
      obtain ⟨x, rfl, hx⟩ := matches_ok hk
      have : x = party.REPLY := UScalar.eq_of_val_eq (by rw [hx, one])
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, this, if_true]
      refine reply_follows B H F a m ?_ o h1 run
      rcases hm : m.val with _ | _
      · simp [hm, bytes, kindOf] at e
      · simp
    · next e =>
      rw [e] at hk
      obtain ⟨x, rfl, hx⟩ := matches_ok hk
      have n1 : x ≠ party.REPLY := fun h => by rw [h, one] at hx; cases hx
      have : x = party.CLOSE := UScalar.eq_of_val_eq (by rw [hx, two])
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_neg n1]
      step with close_spec B.toBelow H as ⟨c1, H1⟩
      cases run
      simpa [this, Matches, bytes] using H1
    · next n n1 n2 e =>
      rw [e] at hk
      obtain ⟨x, rfl, hx⟩ := matches_ok hk
      have m1 : x ≠ party.REPLY := fun h => n1 (by rw [← hx, h, one])
      have m2 : x ≠ party.CLOSE := fun h => n2 (by rw [← hx, h, two])
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_neg m1]
      step with close_spec B.toBelow H as ⟨c1, H1⟩
      rw [if_neg m2]
      exact start_follows B H1 (close_fixed F) a m o h1 run
  step with ans as ⟨r, c1, hr, H1⟩
  cases o with
  | ok x =>
    obtain ⟨v, rfl, hv⟩ := matches_ok hr
    simpa [core.result.Result.is_err, Matches, hv, Except.isOk, Except.toBool] using H1
  | error w =>
    obtain rfl := matches_err hr
    simp only [core.result.Result.is_err, bind_tc_ok, if_true]
    step with close_spec B.toBelow H1 as ⟨z, Hz⟩
    exact ⟨rfl, Hz⟩

end Refine.Yedoma.PartyProof
