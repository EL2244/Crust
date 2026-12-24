import Refine.MoulinUnaided.Proof.PrepCode
import Refine.MoulinUnaided.Proof.StoredCode
/-! # Steps that the three sessions of preprocessing share -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
deriving instance Inhabited for ring.prime.Modulus, ring.residues.Residues, crs.Crs
variable [X : Ext] {ch : Chan} {L : channel.Landed} {l : Landed} {fs : List Field}

omit X in
theorem absorb_eq (O) (ch : Chan) (l) : ∃ s d, ch.absorb O l = { ch with sid := s, dg := d, task := none } ∧ (ch.task = none → s = ch.sid) := by
  unfold Chan.absorb
  cases e : ch.task with
  | none => exact ⟨ch.sid, l.digest O ch.dg, by simp only [← e], fun _ => rfl⟩
  | some t => exact ⟨_, _, rfl, nofun⟩
theorem coordinator_of {S σ C A B A' B'} {chan : S → _} {Is : S → Chan → σ → List Field → Prop} {I : session.Session S C A B} {O}
    {spec : Session σ A' B'} {ctx R} {ok : Prop} (h : CoordinatorMeets chan (fun s ch st fs => Is s ch st fs ∧ (ch.party → ok)) I O spec ctx R) :
    CoordinatorMeets chan Is I O spec ctx R := by
  have e c st : CoordinatorIs chan (fun s ch st fs => Is s ch st fs ∧ (ch.party → ok)) c st ↔ CoordinatorIs chan Is c st := by
    unfold CoordinatorIs; split
    · rfl
    · exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f.1⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f, fun p => absurd p d⟩⟩
    · rfl
  simpa only [CoordinatorMeets, e] using h
theorem party_of {S σ C A B A' B'} {chan : S → _} {Is : S → Chan → σ → List Field → Prop} {I : session.Session S C A B} {O}
    {spec : Session σ A' B'} {ctx R} {ok : Prop} (yes : ok)
    (h : PartyMeets chan (fun s ch st fs => Is s ch st fs ∧ (ch.party → ok)) I O spec ctx R) : PartyMeets chan Is I O spec ctx R := by
  simpa only [yes, implies_true, and_true] using h
/-- The starts read no context, so they hold for the relation without its premise on the context. -/
theorem begin_of (w : Wide) {S σ C A B A' B'} {chan : S → _} {set} {Is : S → Chan → σ → List Field → Prop} {I : session.Session S C A B}
    {spec : Session σ A' B'} {ctx RA RB} {ok : Prop}
    (m : Meets chan set (fun s ch st fs => Is s ch st fs ∧ (ch.party → ok)) I calls spec ctx RA RB) {s st R r}
    (hc : ChannelIs (chan s) ch) (hp : ch.party) (hr : RoundIs R ch r) (hs : ∀ c, Is (set s c) ch.sent st r.fields) :
    session.Party.begin I s R ⦃ x => Ends (fun x z => PartyIs chan Is x.1 (some z.1) ∧ bytes x.2.val = z.2) x (begin calls ch st r) ⦄ := by
  unfold session.Party.begin begin
  simp only [m.lens, bind_tc_ok, Std.uncurry_apply_pair, check]
  refine spec_bind (send_spec w answers hc hp hr) fun ⟨o, c'⟩ ⟨h1, h2, h3⟩ => ?_
  cases o <;> split_ifs at h3 ⊢ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at h3 <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 ⟨.some ⟨(m.get ..).symm ▸ h1, hp, (m.get ..).symm ▸ h2, hs c'⟩, h3⟩
theorem opens_of (w : Wide) {S σ C A B A' B'} {chan : S → _} {set} {Is : S → Chan → σ → List Field → Prop} {I : session.Session S C A B}
    {spec : Session σ A' B'} {ctx RA RB} {ok : Prop}
    (m : Meets chan set (fun s ch st fs => Is s ch st fs ∧ (ch.party → ok)) I calls spec ctx RA RB) {s st R r}
    (hc : ChannelIs (chan s) ch) (hp : ¬ ch.party) (hr : RoundIs R ch r) (hs : Is s ch st r.fields) :
    session.Coordinator.begin I s R ⦃ c => CoordinatorIs chan Is c (opens ch st r.fields) ⦄ :=
  spec_mono (m.opens w hc hp hr ⟨hs, fun p => absurd p hp⟩) fun ⟨_, g, _⟩ h => by
    cases g
    · exact h
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
omit X in
theorem quorum_few {C : Com} {S} (h : C.Valid) (q : C.Quorum S) : S.length ≤ 128 := by
  have nd : S.Nodup := (List.isChain_iff_pairwise.1 q.2.1).imp ne_of_lt
  have := (List.subperm_of_subset nd (l₂ := List.range' 1 128) fun i hi => by
    have := q.2.2 i hi; have := h.2.2.2.1; rw [List.mem_range'_1]; omega).length_le
  simpa using this
theorem values_of (w : Wide) (hl : Heard ch fs L l) {i : Usize} {n dst} (hf : fs[i.val]? = some (plain .summed [.mod P n] .signers dst))
    (read : ch.party → ¬ ch.parties.IsNew ch.place ∨ dst ≠ .signers) (hn : n ≤ 2 ^ 24) :
    channel.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar L i ⦃ x =>
      Holding x.val (l.values P i) ∧ (l.values P i).length = n ⦄ := by
  obtain ⟨h1, h2, rfl⟩ := hl
  have := (h2.2 i _ hf).1 read
  rw [show (plain .summed [.mod P n] .signers dst).common ch.parties = [.mod P n] by
    simp [Field.common, plain, Form.summed, Form.mod]] at this
  refine spec_mono (values_p w h1 (List.getElem?_eq_some_iff.1 hf).1 ?_) fun x hx => ⟨hx, (pack_read count_P this).1⟩
  rw [this.1]; simp [Form.len, Form.mod, bitsOf_P]; omega
theorem expanded_spec (w : Wide) {c σ} (hc : ChannelIs c ch) (hs : Seated ch σ) (r Ly) :
    prepare.expanded r c Ly ⦃ b => b = true ↔ (ch.party → Stocks r Ly σ.crs σ.signers) ⦄ := by
  obtain ⟨rfl, -⟩ := hs
  unfold prepare.expanded
  rw [hc.party]
  split
  · refine spec_mono (holds_spec' w r _ _ Ly ⟨0, 0, [], ch.parties.signers, [], []⟩ (by simp [← hc.parties, partiesOf])) fun b hb => ?_
    rw [hb, hc.crs]; exact ⟨fun h _ => h, fun h => h ‹_›⟩
  · exact (spec_ok _).2 ⟨fun _ p => absurd p ‹_›, fun _ => rfl⟩
/-- The test of the reference string before a party's step. -/
theorem served_eq (w : Wide) {c σ} (hc : ChannelIs c ch) (hp : ch.party) (hs : Seated ch σ) {r Ly Ly'} (same : Ly = Ly') {b}
    (hb : b = true ↔ Stocks r Ly' σ.crs σ.signers) : (do let l ← ok Ly; prepare.expanded r c l) = ok b := by
  subst same
  obtain ⟨x, e, h⟩ := spec_imp_exists (expanded_spec w hc hs r Ly)
  rw [bind_tc_ok, e, Bool.eq_iff_iff.2 (h.trans ⟨fun k => hb.2 (k hp), fun k _ => hb.1 k⟩)]
theorem erased {α} {f : Result α} {Q} (h : f ⦃ Q ⦄) (a) : (do let x ← f; let _ ← secret.erase a; ok x) ⦃ Q ⦄ :=
  spec_bind h fun _ hx => by simpa only [secret.erase, core.hint.black_box, bind_tc_ok, spec_ok] using hx
/-- A call that gives the next round and keeps the channel. -/
def Went {S σ} (chan : S → channel.Channel) (Is : S → Chan → σ → List Field → Prop) (ch : Chan) (c : channel.Channel)
    (r : core.result.Result channel.Round Abort × S) (z : Except Abort (Round × σ)) : Prop :=
  Ends (fun R z => RoundIs R ch z.1 ∧ Is r.2 ch z.2 z.1.fields ∧ chan r.2 = c) r.1 z
/-- The arm of a step that passes such a round on. -/
theorem went_arm {S σ C A B A' B'} {chan : S → _} {Is : S → Chan → σ → List Field → Prop} {I : session.Session S C A B}
    {spec : Session σ A' B'} {RA RB} {c} (hc : ChannelIs c ch) {f : Result (core.result.Result channel.Round Abort × S)} {z}
    (h : f ⦃ r => Went chan Is ch c r z ⦄) :
    (do let (r, s) ← f
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => ok (core.result.Result.Ok (session.Next.Round val), s)
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual session.Next
            (core.convert.FromSame error.Abort) residual
          ok (r1, s)) ⦃ r => match (do let (r, s) ← z; pure (Next.round r, ch, s) : Except Abort _) with
      | .error a => r.1 = .Err a
      | .ok (n, ch', st') => ∃ N, r.1 = .Ok N ∧ ChannelIs (chan r.2) ch' ∧ ch'.party = ch.party ∧ Left Is I spec RA RB r.2 ch' st' N n ⦄ := by
  refine spec_bind h fun ⟨r, s⟩ hr => ?_
  rcases r with R | a <;> rcases z with b | ⟨y, st⟩ <;> simp only [Went, Ends] at hr <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 ⟨_, rfl, hr.2.2 ▸ hc, rfl, hr.1, hr.2.1⟩
  · exact (spec_ok _).2 (hr ▸ rfl)
end Refine.MoulinUnaided.Wire
