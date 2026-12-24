import Refine.ChainLocked.Proof.Judge.Votes
/-! # The tests of certificates -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet hiding Runs KeysAre
open Refine.Freshet.Spec (Oracles Setting readClaim statement)
open Refine.RangeKeys (Wide sto vto vfrom sidx vext vpush nats_get)
open Refine.RangeKeys.Spec (cut)
open Refine.Chain (dig SignedBy Listed chunk listed_unique)
open Refine.Chain.Coding (listed_shape listed_chunk)
open _root_.Consensus (Suite Committee Digest)
variable {S : Suite} {O : Oracles} {R : Relay} {K : Committee} {d : Digest} {κ : Type} {sign : Bytes → Option Bytes}

variable [Lock] [X : Ext]
theorem bodies_spec {y s} (U : Under X.toFreshet O y s) (c : freshet.notarization.Claim)
    (hc : Refine.QuorumLock.AllReduced c.poly.val (s.f + 1)) (hM : Small c.message.val) (who : Slice Usize)
    (hw : ∀ i ∈ who.val, i.val < s.n) : judge.bodies c who ⦃ r =>
      owned r.val = (nats who.val).map (fun i => (claimOf c).body O (i + 1)) ∧ ∀ b ∈ r.val, Short b.val ⦄ := by
  have := max_eq U.wide
  have z := U.setting.ok.2
  unfold judge.bodies judge.bodies_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec (alloc.vec.Vec U8)) => owned r.val = ((nats who.val).take j).map
    (fun i => (claimOf c).body O (i + 1)) ∧ ∀ b ∈ r.val, Short b.val) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hl : j.val < who.val.length := by simpa using hj
    have lr : r.val.length = j.val := by simpa [owned, hl.le] using congrArg List.length h1
    simp only [judge.bodies_loop.body, e, bind_tc_ok]
    refine spec_bind (sidx who j hl) fun a ha => ?_
    have := hw a (by rw [ha, getElem!_pos who.val j.val hl]; exact List.getElem_mem hl)
    step as ⟨b, hb⟩
    refine spec_bind (claim_body_spec U c b (by omega) hc hM.short) fun t ⟨h3, l3⟩ => ?_
    step with vpush r t (by scalar_tac) as ⟨u, hu, _⟩
    refine ⟨_, rfl, ?_, fun q hq => ?_⟩
    · rw [hu, List.take_succ_eq_append_getElem (by simpa using hl), List.map_append, ← h1]
      simp [owned, h3, hb, ha, nats, hl]
    · rcases List.mem_append.1 (hu ▸ hq) with g | g
      · exact h2 q g
      · rw [List.mem_singleton.1 g]; unfold Small at hM; unfold Short; omega
  · rintro it it' r e h
    simp only [judge.bodies_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le] using h⟩
theorem opened_spec (U : Runs X S O R) {x} (hx : ScopeGood K x) {i : ext.Checks κ} {k} (hk : ChecksAre i k S K (dig x.domain))
    (M l p : Slice U8) (hM : Small M.val) (hp : p.val.length ≤ 3309) : judge.Scope.opened i x k M l p ⦃ r =>
      r.map pairOf = (scopeOf K x).opened S O (bytesOf M) (bytesOf l) (bytesOf p) ∧ ∀ y ∈ r, OpenedGood (scopeOf K x).s.n y.2 ⦄ := by
  have := max_eq U.wide
  have st : SettingIs x.session.val.setting (scopeOf K x).s := hx.1.setting
  have en : K.length = (scopeOf K x).s.n := hx.2
  have z := st.ok.2
  unfold judge.Scope.opened Scope.opened
  simp only [arc_eq, bind_tc_ok, session.Session.tab, lift]
  step as ⟨h0, e0⟩
  refine spec_bind (vext h0 p (by simp [e0]; omega)) fun h ⟨e1, _⟩ => ?_
  have eh : ownedOf h = (scopeOf K x).tab ++ bytesOf p := by rw [ownedOf, e1, e0, to_slice_val]; rfl
  refine spec_bind (claim_read_spec ⟨U.wide, U.locks, st⟩ M h.deref hM.short) ?_
  rw [deref_val, show bytes h.val = _ from eh]
  rintro (c | e) hc
  swap
  · rw [show readClaim O _ _ _ = .error e from hc]; simp [result_err, Except.toOption]
  rw [show readClaim O _ _ _ = _ from hc.1]
  simp only [result_ok, branch_some, bind_tc_ok, chain_scheme.list.List.bytes, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref,
    Except.toOption, Option.filter]
  refine spec_bind (Refine.Chain.signers_spec _ _ l) ?_
  rw [st.n, st.t]
  rintro (_ | who) ⟨h1, h2⟩
  · rw [if_neg (by simpa using fun w hw => (by simpa using h1.2 ⟨w, hw⟩ : False).elim)]; simp
  obtain ⟨w, hw⟩ := h1.1 rfl
  have ew : nats who.val = w.map (·.1) := h2 who rfl w hw
  have lw : who.val.length = w.length := by simpa using congrArg List.length ew
  have lt : ∀ a ∈ who.val, a.val < (scopeOf K x).s.n := fun a ha => by
    obtain ⟨q, hq, e⟩ := List.mem_map.1 (ew ▸ List.mem_map_of_mem (f := UScalar.val) ha : a.val ∈ w.map (·.1))
    exact e ▸ (hw.2.2.2.1 q hq).1
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (bodies_spec ⟨U.wide, U.locks, st⟩ c hc.2.1 (hc.2.2.1 ▸ hM) who.deref (by simpa using lt)) fun bs ⟨b1, b2⟩ => ?_
  rw [deref_val] at b1
  refine spec_bind (hk.each who.deref bs.deref l (by simpa [owned] using congrArg List.length b1)
    (fun a ha => by have := lt a (by simpa using ha); omega) (by simpa using b2)
    (by have := (listed_shape hw).2.1; simp [Setting.listLen, en, lw, hw.2.1] at this ⊢; omega)) fun g hg => ?_
  simp only [deref_val, b1, ew, lw, en] at hg
  have all : g = true ↔ ∃ who, Listed (scopeOf K x).s.n (scopeOf K x).s.t (bytesOf l) who ∧
      ∀ q ∈ who, SignedBy S (scopeOf K x).K (scopeOf K x).d ((claimOf c).body O (q.1 + 1)) q.1 q.2 := by
    show _ ↔ ∃ who : _root_.Consensus.Cert, _ ∧ ∀ q ∈ who, SignedBy S K (dig x.domain) _ q.1 q.2
    have ch (j) (hj : j < w.length) : chunk (scopeOf K x).s.n j (bytesOf l) = w[j].2 := listed_chunk hw j _ (by simp [hj])
    rw [hg]
    refine ⟨fun a => ⟨w, hw, fun q hq => ?_⟩, fun ⟨w', hw', a⟩ j hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      simpa [hj, ch j hj] using a j hj
    · obtain rfl := listed_unique hw hw'
      simpa [hj, ch j hj] using a _ (List.getElem_mem hj)
  split
  · rw [if_pos (decide_eq_true (all.1 ‹_›))]
    simp only [freshet.notarization.Claim.accept, bind_tc_ok]
    refine (spec_ok _).2 ⟨by rw [Option.map_some, pairOf, eh]; rfl, ?_⟩
    rintro _ ⟨⟩
    exact ⟨hc.2.2.2, hc.2.2.1 ▸ hM.short⟩
  · rw [if_neg (by simpa using mt all.2 ‹_›)]; simp

theorem accepts_spec (U : Runs X S O R) {x} (hx : ScopeGood K x) {i : ext.Checks κ} {k} (hk : ChecksAre i k S K (dig x.domain))
    (finalize) (M body : Slice U8) (hM : Small M.val) (hb : Short body.val) (c) (hc : CertGood c) :
    judge.Scope.accepts i x k finalize M body c ⦃ b o =>
      (b = true ↔ (scopeOf K x).Accepts S O finalize (bytesOf M) (bytesOf body) (certOf c)) ∧
        o.map pairOf = (scopeOf K x).opens S O finalize (bytesOf M) (certOf c) ∧ ∀ y ∈ o, OpenedGood (scopeOf K x).s.n y.2 ⦄ := by
  unfold judge.Scope.accepts
  rcases c with l | ⟨l, p⟩ | l <;> cases finalize <;> simp only [certOf, Scope.Accepts, Scope.opens, Bool.false_eq_true, if_false,
    if_true, bind_tc_ok, arc_eq, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref]
  iterate 2 exact spec_bind (hk.quorum body l hb) fun b e => ok_pair ⟨e, rfl, nofun⟩
  · refine spec_bind (opened_spec U hx hk M l p hM hc.2) fun o ⟨h1, h2⟩ => ok_pair ⟨?_, h1, h2⟩
    rw [← h1]; cases o <;> simp [core.option.Option.is_some]
  · exact ok_pair ⟨by simp [core.option.Option.is_some], rfl, nofun⟩
  · exact ok_pair ⟨by simp, rfl, nofun⟩
  · exact spec_bind (card_verify_spec U.wide hx.1.setting.ok _ M l hx.1.card hM.short) fun b e =>
      ok_pair ⟨e.trans (by simp; rfl), rfl, nofun⟩

omit [Lock] X in
theorem judges [Lock] (S O R) : Judges S O R := by
  intro X U K body hb
  refine ⟨fun v => spec_mono (unsigned_spec v) fun _ h => h.1, fun κ i k d sign hk => ⟨spec_mono (sign_spec hk body hb) fun _ h => h.2,
    fun m v hm => spec_mono (plain_spec hk m hm body hb v) fun _ h => h.1⟩, fun κ i k d c hk => ?_, fun x M finalize hx hM =>
    ⟨fun e view => ?_, fun p hp => spec_mono (message_spec U.wide _ p hp) fun _ h => h.1, fun κ i k sign hk =>
      ⟨fun m v hm => test_spec U hx hk finalize M hM m hm body hb v, cast_spec U hx hk finalize M hM body hb⟩,
      fun κ i k c hk hc => accepts_spec U hx hk finalize M body hM hb c hc⟩⟩
  · rcases c with l | _ | _
    · exact spec_mono (hk.quorum body l hb) fun b e => by simp [certOf, e]
    all_goals simp [judge.listed, certOf]
  · unfold held.Scope.covers Scope.Covers
    have same : e = x.epoch ↔ e.val = (scopeOf K x).epoch := ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    split
    · simp only [arc_eq, bind_tc_ok]
      refine spec_bind (terms_place _ view) ?_
      rintro (p | k) hp
      · rw [show (scopeOf K x).session.card.terms.place view.val = _ from hp.1]
        simp [core.result.Result.is_ok, Except.toBool, same.1 ‹_›]
      · rw [show (scopeOf K x).session.card.terms.place view.val = .error k from hp]
        simp [core.result.Result.is_ok, Except.toBool]
    · simp [mt same.2 ‹_›]

omit [Lock] X in
theorem ownPasses [Lock] (S) : OwnPasses S := by
  intro C sign k M b made i v h hi hs hl e
  unfold Scope.test
  rcases made with _ | x
  · obtain ⟨σ, e1, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨f, c⟩ := form_vote (k := 0) (by omega) σ
    rw [(hs _ σ e1).1] at c
    simp [f, c, plain, unsigned, (hs _ σ e1).2]
  have l := hl x rfl
  cases k <;> simp only [Scope.cast, Bool.false_eq_true, if_false, if_true] at e l
  · obtain ⟨σ, e1, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨f, c⟩ := form_vote (k := 1) (by omega) (σ ++ x)
    obtain ⟨l1, g⟩ := hs _ σ e1
    rw [List.length_append, l1, l] at c
    simp [f, c, cut, List.take_left' l1, List.drop_left' l1, g]
  · cases e
    obtain ⟨f, c⟩ := form_vote (k := 2) (by omega) x
    simp [f, ← l, c, hi]

end Refine.ChainLocked
