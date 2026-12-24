import Refine.MoulinBlock.Proof.BlockRounds
/-! # src/block.rs: the session -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_mpc moulin_block Classical
open Refine.MoulinUnaided hiding check_eq lifting settingOf ParamsAre LoadedIs
open Refine.MoulinUnaided.Wire
open _root_.Block (Fetched BatchShare packed)
open MoulinTracked.Signer (Slot)
variable [X : moulin_unaided.Ext] [set : Grade] {E ε ω : Type} {J : engine.long.Serves E} {En : Engine ε ω} {σ : Seat} {t₀ : Tables}
  {B : Box J.EngineInst t₀.placement.layout En σ} {run : BlockRun ω} {s : block.Block E suite.Eighteen} {ch : Chan} {st : Blocking ε ω}
  {L : channel.Landed} {l : Landed} {fs : List Wire.Field} {r : crs.Crs}

/-- The session as the code runs it on any value of Landed. On a reply that a driver lands it is the specification's. -/
def loose (O : Calls) (En : Engine ε ω) (run : BlockRun ω) : Session (Blocking ε ω) Batch Batch :=
  { blocking O En run with
    step := fun ch s l => match s.phase with
      | .nonces => do let ch := named O ch s.task l; let (r, s) ← s.next O En run ch l; pure (.round r, ch, s)
      | _ => (blocking O En run).step ch s l }
omit X in
theorem loose_step {O} (h : l.rest = none) (h' : ¬ l.parties.reshare) (ch st) :
    (loose O En run).step ch st l = (blocking O En run).step ch st l := by
  obtain ⟨t, pk, f, sh, sq, c, p, ph, rd⟩ := st
  cases ph <;> first | rfl | simp only [loose, blocking, named_eq _ _ _ h h', if_true]
omit X in
theorem receive_land {O r y ch'} (h : ch.receive O r y = .ok (l, ch')) : land r.fields ch.parties ch.place y = some l := by
  unfold Chan.receive at h
  split at h
  · rename_i e
    simp only [check] at h
    split_ifs at h <;> cases h
    exact e
  · cases h
theorem party_loose {R T} (h : PartyMeets (·.channel) (BlockIs B) (blockCode J) calls (loose calls En run) T R) :
    PartyMeets (·.channel) (BlockIs B) (blockCode J) calls (blocking calls En run) T R := fun p st y hp => by
  have : Party.round calls (loose calls En run) st (bytes y.val) =
      Party.round calls (blocking calls En run) st (bytes y.val) := by
    unfold PartyIs at hp
    generalize p.session = o at hp
    cases hp
    swap; · rfl
    rename_i s z hz
    have : (z.ch.receive calls z.waiting (bytes y.val) >>= fun (l, ch) => (loose calls En run).step ch z.state l) =
        (z.ch.receive calls z.waiting (bytes y.val) >>= fun (l, ch) => (blocking calls En run).step ch z.state l) := by
      rcases e : z.ch.receive calls z.waiting (bytes y.val) with a | ⟨l, ch⟩
      · rfl
      obtain ⟨-, h2, -, h4⟩ := land_some hz.1.fine (hz.1.keys hz.2.1).1 (receive_land e)
      have alone : ¬ l.parties.reshare := h2 ▸ hz.2.2.2.2.1
      exact loose_step (by_contra fun c => alone (h4 c).1) alone _ _
    simp only [Party.round, this]; rfl
  exact this ▸ h p st y hp
theorem coordinator_loose {R T}
    (h : CoordinatorMeets (·.channel) (BlockIs B) (blockCode J) calls (loose calls En run) T R) :
    CoordinatorMeets (·.channel) (BlockIs B) (blockCode J) calls (blocking calls En run) T R := fun c st hc => by
  have : st.close calls (loose calls En run) = st.close calls (blocking calls En run) := by
    unfold Coordinator.close
    rcases e : st.gather with _ | g
    · rfl
    unfold CoordinatorIs at hc
    rcases e' : c.gather with _ | G <;> simp only [e, e'] at hc
    have step (handed) := loose_step (O := calls) (En := En) (run := run) (l := g.landed handed) rfl
      (show ¬ g.parties.reshare from hc.2.1 ▸ hc.2.2.2.2.2.2.1)
    simp only [step]; rfl
  exact this ▸ h c st hc

theorem BlockIs.absorb (h : BlockIs B s ch st fs) (sid d) : BlockIs B s { ch with sid := sid, dg := d, task := none } st fs := by
  obtain ⟨t, pk, f, sh, sq, c, p, ph, rd⟩ := st
  obtain ⟨h1, h2, h4, h8, h9, h10, h11, h⟩ := h
  refine ⟨h1, h2, h4, h8, h9, h10, h11, ?_⟩
  cases ph <;> first | exact ⟨rfl, h.2⟩ | exact h
theorem block_meets (w : Wide) (hrun : BlockRuns t₀ B run) (r) : Meets (·.channel) (fun s c => { s with channel := c })
    (fun s ch st fs => BlockIs B s ch st fs ∧ (ch.party → Stocks r t₀.placement.layout σ.crs σ.signers ∧ B.Ready r)) (blockCode J) calls
      (loose calls En run) { t₀ with crs := r } PreparedIs PreparedIs where
  lens _ := rfl
  get _ _ := rfl
  back _ := rfl
  served s ch st fs h hc hp := served_eq w hc hp h.1.1 h.1.2.2.1 (iff_of_true rfl (h.2 hp).1)
  keep s ch st fs c h := by
    obtain ⟨t, pk, f, sh, sq, c, p, ph, rd⟩ := st
    cases ph <;> exact ⟨h, h⟩
  first s ch st fs h t := by
    obtain ⟨_, pk, f, sh, sq, c, p, ph, rd⟩ := st
    obtain ⟨⟨-, -, -, -, -, -, -, h⟩, -⟩ := h
    cases ph <;> first | exact (t h.1).elim | (rw [h.2.2.2.2.2.2.2.2]; nofun)
  hand s ch st g x h hc hp hx _ := by
    obtain ⟨t, pk, f, sh, sq, c, p, ph, rd⟩ := st
    obtain ⟨⟨h1, -, h4, -, -, -, -, h⟩, -⟩ := h
    have old := h1.old
    have e : (alloc.vec.Vec.len s.channel.parties.signers).val = ch.parties.signers.length := by
      simpa using (PartiesAre.mk hc.parties hc.fine).signers
    have := prep_hand_out w B (g := g) (m := alloc.vec.Vec.len s.channel.parties.signers) h4 (by rw [e, old.2.2.1]) (by omega) (e ▸ hc.fine.1) hx
      (by rw [e, hp]) fun f hf a b ef => ?_
    · rw [e] at this; exact this
    rw [e, old.2.2.1]
    have no (e) (he : e ≠ .multiply) : f ∉ En.fields e σ.signers.length := fun hf => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
      have := ((B.shape e).2 i f hi).2.2
      rw [if_neg (by simp [he]), ef] at this; simp at this
    have one {fs : List Wire.Field} (e : g.fields = fs) : f ∈ fs := e ▸ hf
    cases ph
    · have := one h.2.2.2.2.2.2.2.2; simp [nonces, plain] at this; subst this; cases ef
    · rcases List.mem_cons.1 (one h.2.2.2.2.2) with rfl | c
      exacts [(nomatch ef), absurd c (no _ nofun)]
    · rcases List.mem_cons.1 (one h.2.2.2.2.2.2) with rfl | c
      exacts [(nomatch ef), absurd c (no _ nofun)]
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (one h.2.2.2.2.2.2.2)
      have := ((B.shape _).2 i f hi).2.2
      rcases Nat.eq_zero_or_pos i with rfl | c
      · exact hi
      · rw [if_neg (by omega), ef] at this; simp at this
    · obtain ⟨_, e, -⟩ := h.2.2.2.2.2
      cases List.mem_singleton.1 (one e); cases ef
    · rename_i r _ _
      have := one h.2.2.2.1.2.2.2.2.2
      unfold Wire.Prep.checkFields at this
      split at this <;> first | exact absurd this (no _ nofun) | (cases List.mem_singleton.1 this; cases ef)
    · cases List.mem_singleton.1 (one h.2.2.2.1); cases ef
    · cases List.mem_singleton.1 (one h.2.2.2.2.2); cases ef
    · cases List.mem_singleton.1 (one h.2.2.2.2.2); cases ef
  step s ch st L l h hc hL hF := by
    obtain ⟨sid, d, e, -⟩ := absorb_eq calls ch l
    obtain ⟨h, lent⟩ := h
    replace h := h.absorb sid d
    have hl : Heard (ch.absorb calls l) l.fields L l := ⟨hL, e ▸ hF, rfl⟩
    have hp : (ch.absorb calls l).party = ch.party := by rw [e]
    have ht : (ch.absorb calls l).task = none := by rw [e]
    rw [← e] at h; rw [← hp] at lent ⊢
    generalize ch.absorb calls l = ch at *
    obtain ⟨t, pk, f, sh, sq, c, p, ph, rd⟩ := st
    obtain ⟨h1, h2, h4, h8, h9, h10, h11, h⟩ := h
    have a : At σ t₀ s ch ⟨t, pk, f, sh, sq, c, p, ph, rd⟩ := ⟨h1, h2, h4, h8, h9, h10, h11, hc, ht⟩
    have arm {s' : block.Block E suite.Eighteen} {ch' : Chan} {f z} (e : ch'.party = ch.party) (h : f ⦃ x => Gone B s' ch' x z ⦄) : f ⦃ x => Went (·.channel)
        (fun s ch st fs => BlockIs B s ch st fs ∧ (ch.party → Stocks r t₀.placement.layout σ.crs σ.signers ∧ B.Ready r)) ch' s'.channel x z ⦄ :=
      spec_mono h fun ⟨x, _⟩ h => by
        cases x <;> cases z <;> simp only [Went, Ends] at h ⊢
        exacts [⟨h.1, ⟨h.2.1, e ▸ lent⟩, h.2.2⟩, h]
    show block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.step J eighteen s { t₀ with crs := r } L ⦃ _ ⦄
    unfold block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.step
    have ready : ch.party → B.Ready r := fun p => (lent p).2
    cases ph
    · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h
      obtain ⟨c', e', hc'⟩ := spec_imp_exists (name_spec w hc ht (t := s.task) (by omega) hL (by rw [k9]; nofun))
      rw [k3] at hc'
      rw [k1]
      exact went_arm (ch := named calls ch t l) hc' (arm (s' := { s with channel := c' }) rfl (upload_went w hrun (ch := named calls ch t l) ready
        (s := { s with channel := c' }) ⟨h1, h2, h4, h8, h9, h10, h11, hc', rfl⟩ k2 e' rfl k5 k7 k6 k8 rfl))
    · obtain ⟨-, k1, k2, k4, k5, k6⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (key_went w hrun a k2 k4 k5 rfl (k6 ▸ hl)))
    · obtain ⟨-, k1, k2, k4, k5, k6, k7⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (multiply_went w hrun ready a k2 k4 k5 k6 rfl (k7 ▸ hl)))
    · obtain ⟨-, k1, k2, k4, k5, k6, k8, k7⟩ := h
      obtain ⟨toss, et, rfl⟩ := Option.map_eq_some_iff.1 k8
      rw [k1]; exact went_arm hc (arm rfl (start_went w hrun ready a k2 k4 k5 k6 et rfl (k7 ▸ hl)))
    · obtain ⟨-, k1, k2, k4, k5, m, k6, k7, t, k8, k9⟩ := h
      rw [k1]
      refine spec_bind (values_of w (k6 ▸ hl) (i := 0#usize) rfl (fun _ => .inl h1.old.1) k7) fun v ⟨hv, hn⟩ => ?_
      exact spec_bind (k9 _ _ (by simpa using hv) hn) fun p' hp' => went_arm hc (arm rfl (run_went w hrun ready
        (s := { s with phase := .Program, prep := { s.prep with program := p' } }) { a with } k2 k8 hl k5 k4 hp'))
    · obtain ⟨-, ⟨i, k1, rfl⟩, k2, k4, k5⟩ := h
      rw [k1]
      refine spec_bind (Usize.add_spec (by have := k4.1; have := usize_big; simp; omega)) fun j hj => ?_
      have hj : j.val = i.val + 1 := by simpa using hj
      exact went_arm hc (arm rfl (by have := final_went w hrun ready a k2 k5 hl k4.2.2.1 (.inr ⟨_, hj, k4⟩); rwa [hj] at this))
    · obtain ⟨-, k1, k2, k3, k4⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (check_went w a k2 (k3 ▸ hl) k4))
    · obtain ⟨-, k1, k2, k3, k4, k5⟩ := h
      rw [k1]; simp only [Std.lift, bind_tc_ok]
      exact spec_bind (check_open w hc.fine k2 (k5 ▸ hl) (more := []) ⟨List.map_eq_nil_iff.2 (List.eq_nil_of_length_eq_zero (by simp)), by simp, by simp,
          fun f hf => absurd (List.length_pos_of_mem hf) (by simp)⟩
        (by simp) (by simp)) fun ⟨R, m⟩ hr => (spec_ok _).2 ⟨_, rfl, hc, rfl, hr.2,
          ⟨h1, h2, h4, h8, h9, h10, h11, ht, rfl, hr.1, k3, k4, rfl⟩, lent⟩
    · obtain ⟨-, k1, k2, ⟨q, k3, k3'⟩, k4, k5⟩ := h
      rename_i c' l₀ b
      rw [k1]
      unfold block.Block.ready
      refine spec_bind (check_settle w hc (fun _ => h1.old.2.1) k2 (k5 ▸ hl)) fun ⟨o, m⟩ ho => ?_
      simp only [loose, blocking]
      rcases o with o | o <;> rcases e' : c'.settle calls ch.sid l₀ l with z | z <;> simp only [e', Ends] at ho <;>
        simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
      swap
      · exact (spec_ok _).2 (congrArg _ ho)
      refine spec_bind (kept_spec hc) fun c'' hc'' => ?_
      simp only [show s.prepared = some q from k3, moulin_unaided.sign.Prepared.channel_mut, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, hc, rfl, ?_⟩
      have : PreparedIs { q with channel := c'' } { b with ch := { ch with task := none, next := 1 } } :=
        { k3' with channel := hc'', alone := hc.fine.2.2 h2, party := k4.symm.trans k3'.party }
      simp only [Wire.Left, block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.party_result,
        block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared.coordinator_result, asks, bind_tc_ok,
        Std.uncurry_apply_pair]
      split_ifs <;> exact (spec_ok _).2 this
end Refine.MoulinBlock
