import Refine.MoulinUnaided.Proof.KeygenTurns
/-! # src/keygen.rs: the session -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement}
  {B : Box I pl.layout En σ} {k : Size} {R : KeyRun ω} {K : Kem} {expand : Rho → Mat} {s : keygen.Keygen E} {ch : Chan} {st : Making ε ω}
  {L : channel.Landed} {l : Landed} {fs : List Field} {r : crs.Crs}

theorem KeygenIs.absorb (h : KeygenIs expand pl B k R s ch st fs) {sid} (d) (same : ch.task = none → sid = ch.sid) :
    KeygenIs expand pl B k R s { ch with sid := sid, dg := d, task := none } st fs := by
  obtain ⟨old, new, ctx, kem, c, p, four, pts, wide, ph⟩ := st
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  cases ph <;> first | exact h | (obtain rfl := same h.1; exact ⟨rfl, h.2⟩)
/-- The arm of a step whose round leaves on another channel. -/
theorem moved_arm {S σ C A B A' B'} {chan : S → _} {Is : S → Chan → σ → List Field → Prop} {I : session.Session S C A B}
    {spec : Session σ A' B'} {RA RB} {ok' : Prop} (yes : ch.party → ok') {f : Result (core.result.Result channel.Round Abort × S)} {z}
    (h : f ⦃ o => Ends (fun Rd (z : Next × Chan × σ) => ∃ y, z.1 = .round y ∧ ChannelIs (chan o.2) z.2.1 ∧ z.2.1.party = ch.party ∧
      RoundIs Rd z.2.1 y ∧ Is o.2 z.2.1 z.2.2 y.fields) o.1 z ⦄) :
    (do let (r, s) ← f
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => ok (core.result.Result.Ok (session.Next.Round val), s)
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual session.Next
            (core.convert.FromSame error.Abort) residual
          ok (r1, s)) ⦃ r => match (generalizing := false) z with
      | .error a => r.1 = .Err a
      | .ok (n, ch', st') => ∃ N, r.1 = .Ok N ∧ ChannelIs (chan r.2) ch' ∧ ch'.party = ch.party ∧
          Left (fun s ch st fs => Is s ch st fs ∧ (ch.party → ok')) I spec RA RB r.2 ch' st' N n ⦄ := by
  refine spec_bind h fun ⟨r, s⟩ hr => ?_
  rcases hr.split with ⟨e, e1, rfl⟩ | ⟨Rd, ⟨n, ch', st'⟩, e1, rfl, y, e2, h1, h2, h3, h4⟩ <;> obtain rfl : r = _ := e1 <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  · obtain rfl : n = _ := e2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, fun p => yes (h2 ▸ p)⟩
/-- Only the first field of the multiply step holds products. -/
theorem products_first (B : Box I pl.layout En σ) {f a b} (ef : Field.route f = .products a b) :
    (∀ e, e ≠ .multiply → f ∉ En.fields e σ.signers.length) ∧ (f ∈ En.fields .multiply σ.signers.length →
      (En.fields .multiply σ.signers.length)[0]? = some f) ∧ ∀ r, f ∉ Prep.checkFields En σ.signers.length r := by
  have no (e) (he : e ≠ .multiply) : f ∉ En.fields e σ.signers.length := fun hf => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
    have := ((B.shape e).2 i f hi).2.2
    rw [if_neg (by simp [he]), ef] at this; simp at this
  refine ⟨no, fun hf => ?_, fun r hf => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
    have := ((B.shape _).2 i f hi).2.2
    rcases Nat.eq_zero_or_pos i with rfl | c
    · exact hi
    · rw [if_neg (by omega), ef] at this; simp at this
  · unfold Prep.checkFields at hf
    split at hf <;> first | exact absurd hf (no _ nofun) | (cases List.mem_singleton.1 hf; cases ef)
variable (w : Wide)
include w
theorem keygen_meets (hrun : KeygenRuns pl B k R) (hK : Encapsulates K) (hx : ∀ rho, Expands rho (expand rho)) (r) :
    Meets (·.channel) (fun s c => { s with channel := c }) (fun s ch st fs => KeygenIs expand pl B k R s ch st fs ∧ (ch.party → Stocks r pl.layout σ.crs σ.signers ∧ B.Ready r))
      (keygenCode I) calls
      (making calls expand K En R) r ShareIs GroupIs where
  lens _ := rfl
  get _ _ := rfl
  back _ := rfl
  served s ch st fs h hc hp := served_eq w hc hp h.1.1 h.1.2.2.2.2.2.2.2.1 (iff_of_true rfl (h.2 hp).1)
  keep s ch st fs c h := by
    obtain ⟨old, new, ctx, kem, c, p, four, pts, wide, ph⟩ := st
    cases ph <;> exact ⟨h, h⟩
  first s ch st fs h t := by
    obtain ⟨old, new, ctx, kem, c, p, four, pts, wide, ph⟩ := st
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, h⟩, -⟩ := h
    cases ph <;> first | exact (t h.1).elim | (rw [h.2.2.2.2.2]; nofun)
  hand s ch st g x h hc hp hx _ := by
    obtain ⟨old, new, ctx, kem, c, p, four, pts, wide, ph⟩ := st
    obtain ⟨⟨h1, h2, -, -, h5, -, -, h8, -, -, -, h⟩, -⟩ := h
    have seat := h1.old
    have size : ch.parties.signers.length = new.N := by rw [h2]; simp [Com.indices]
    obtain ⟨m, em, hm⟩ := spec_imp_exists (com_numbers w h5).2.1
    have := prep_hand_out w B (g := g) (m := m) h8 (by rw [hm, ← size, seat.2.2.1]) (by rw [hm, ← size]; omega) (hm ▸ h5.2.2.2.2.1) hx
      (by rw [hp, hm, size]) fun f hf a b ef => ?_
    · rw [hm, ← size] at this
      refine ⟨this.1, ?_⟩
      show keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.hand_out I s x ⦃ _ ⦄
      unfold keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.hand_out
      rw [em, bind_tc_ok]; exact this.2
    rw [hm, ← size, seat.2.2.1]
    obtain ⟨no, yes, late⟩ := products_first B ef
    have out {fs : List Field} (e : g.fields = fs) (n : ∀ f ∈ fs, ∀ a b, f.route ≠ .products a b) {Q : Prop} : Q :=
      absurd ef (n f (e ▸ hf) a b)
    have mid {f₁ f₂ e} (he : e ≠ .multiply) (eq : g.fields = f₁ :: En.fields e σ.signers.length ++ [f₂]) (n₁ : f ≠ f₁) (n₂ : f ≠ f₂) {Q : Prop} : Q := by
      rw [eq] at hf; simp [n₁, n₂, no e he] at hf
    cases ph
    · exact out h.2.2.2.2.2 (by simp [nonces, plain])
    · exact mid (e := .upload) nofun (f₁ := commitments 4 .signers .signers) (f₂ := ciphertexts .signers .signers) h.2.2.2.2.2 (by rintro rfl; cases ef) (by rintro rfl; cases ef)
    · exact mid (e := .jointKey) nofun (f₁ := tossing' 1 .signers .signers) (f₂ := dealt .signers) h.2.2.2.2.2.2.2 (by rintro rfl; cases ef) (by rintro rfl; cases ef)
    · rcases List.mem_cons.1 (h.2.2.2.2.2.2.2 ▸ hf :) with rfl | c
      exacts [(nomatch ef), yes c]
    · obtain ⟨_, _, _, e, -⟩ := h.2.2.2.2.2
      exact out e (by simp [dealFields, toAll, plain, Field.values])
    · obtain ⟨_, _, _, e, -⟩ := h.2.2.2.2.2
      exact out e (by simp [Field.values])
    · exact absurd (h.2.2.2.1.2.2.2.2.2 ▸ hf) (late _)
    · exact out h.2.2.2.2 (by simp [toAll, plain])
    · exact out h.2.2.2.2.2.2 (by simp [toAll, plain])
    · exact out h.2.2.2.2.2.2 (by simp [echo])
    · exact out h.2.2.2.2.2.2 (by simp [echo])
    · exact out h.2.2.2.2.2.2.2 (by simp [toAll, listedQ, plain])
    · exact out h.2.2.2.2.2.2 (by simp [echo])
    · exact out h.2.2.2.2.2.2 (by simp [echo])
    · exact h.2.2.elim
    · exact out h.2.2.2.2.2 (by simp [stored, echo])
  step s ch st L l h hc hL hF := by
    obtain ⟨sid, d, e, same⟩ := absorb_eq calls ch l
    obtain ⟨h, lent⟩ := h
    replace h := h.absorb d same
    have hl : Heard (ch.absorb calls l) l.fields L l := ⟨hL, e ▸ hF, rfl⟩
    have hp : (ch.absorb calls l).party = ch.party := by rw [e]
    have ht : (ch.absorb calls l).task = none := by rw [e]
    rw [← e] at h; rw [← hp] at lent ⊢
    generalize ch.absorb calls l = ch at *
    obtain ⟨old, new, ctx, kem, c, p, four, pts, wide, ph⟩ := st
    have all := h
    obtain rfl : old = none := h.2.2.2.1
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h⟩ := h
    have a : AtGen σ pl k s ch ⟨none, new, ctx, kem, c, p, four, pts, wide, ph⟩ := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hc, ht⟩
    have arm {s' : keygen.Keygen E} {f z} (e : s'.channel = s.channel) (h : f ⦃ x => Made expand B k R s' ch x z ⦄) : f ⦃ x => Went (·.channel)
        (fun s ch st fs => KeygenIs expand pl B k R s ch st fs ∧ (ch.party → Stocks r pl.layout σ.crs σ.signers ∧ B.Ready r)) ch s.channel x z ⦄ :=
      spec_mono h fun ⟨x, _⟩ h => by
        cases x <;> cases z <;> simp only [Went, Ends] at h ⊢
        exacts [⟨h.1, ⟨h.2.1, lent⟩, h.2.2.trans e⟩, h]
    have none' : FieldsAre (Aeneas.Std.Array.empty wire.Field).to_slice.val ch.parties [] := ⟨List.map_eq_nil_iff.2 (List.eq_nil_of_length_eq_zero
      (by simp)), by simp, by simp, fun f hf => absurd (List.length_pos_of_mem hf) (by simp)⟩
    show keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.step I s r L ⦃ _ ⦄
    unfold keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.step
    have ready : ch.party → B.Ready r := fun p => (lent p).2
    cases ph
    · obtain ⟨k1, k2, k3, k4, k5, -⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (gen_upload w hrun hK ready a k2 k3 k4 k5 rfl))
    · obtain ⟨-, k1, k2, k3, k4, k5⟩ := h
      rw [k1]; exact moved_arm lent (gen_deal w hrun hK a k2 k3 k4 (k5 ▸ hl))
    · obtain ⟨-, k1, k2, k3, k4, k5, k6, k7⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (gen_multiply (K := K) w hrun ready a k2 k3 k4 k5 k6 rfl (k7 ▸ hl)))
    · obtain ⟨-, k1, k2, k3, k4, k5, k6, k7⟩ := h
      rw [k1]; exact moved_arm lent (gen_start (K := K) w hrun a k2 k3 k4 k5 k6 rfl (k7 ▸ hl))
    · obtain ⟨-, k1, k2, k3, k4, t, k5, m, k6, k7⟩ := h
      rw [k1]; exact went_arm hc (arm rfl (gen_test (K := K) w hrun ready a k2 k5 (k6 ▸ hl) k4 k3 rfl k7))
    · obtain ⟨-, k1, k2, k3, k4, t, k5, m, k6, k7, u, k8, k9⟩ := h
      rw [k1]
      refine spec_bind (values_of w (k6 ▸ hl) (i := 0#usize) rfl (fun _ => .inl h1.old.1) k7) fun v ⟨hv, hn⟩ => ?_
      exact spec_bind (k9 _ _ (by simpa using hv) hn) fun p' hp' => went_arm hc (arm rfl (gen_run w hrun ready
        (s := { s with phase := .Program, prep := { s.prep with program := p' } }) { a with } k2 k8 k5 hl k4 k3 hp'))
    · obtain ⟨-, ⟨i, k1, rfl⟩, k2, k3, k4⟩ := h
      rw [k1]
      refine spec_bind (Usize.add_spec (by have := k3.1; have := usize_big; simp; omega)) fun j hj => ?_
      have hj : j.val = i.val + 1 := by simpa using hj
      exact went_arm hc (arm rfl (by have := gen_final (expand := expand) w hrun ready a k2 k4 hl k3.2.2.1 (.inr ⟨_, hj, k3⟩); rwa [hj] at this))
    · rw [h.2.2.1]; exact went_arm hc (arm rfl (gen_reveal_seed (K := K) w a all hl rfl))
    · rw [h.2.2.1]; exact moved_arm lent (gen_check_seed (K := K) w a all hl rfl)
    · obtain ⟨-, k0, k1, k2, k3, k4, k5⟩ := h
      rw [k1]; simp only [Std.lift, bind_tc_ok]
      exact spec_bind (check_open w hc.fine k4 (k5 ▸ hl) none' (by simp) (by simp)) fun ⟨Rd, m⟩ hr => (spec_ok _).2 ⟨_, rfl, hc, rfl, hr.2,
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ht, k0, rfl, k2, k3, hr.1, rfl⟩, lent⟩
    · rw [h.2.2.1]; exact went_arm hc (arm rfl (gen_reveal_key (K := K) w hx a all hl rfl))
    · rw [h.2.2.1]; exact went_arm hc (arm rfl (gen_check_key (K := K) w a all hl rfl))
    · obtain ⟨-, k0, k1, k2, k3, k4, k5⟩ := h
      rw [k1]; simp only [Std.lift, bind_tc_ok]
      exact spec_bind (check_open w hc.fine k4 (k5 ▸ hl) none' (by simp) (by simp)) fun ⟨Rd, m⟩ hr => (spec_ok _).2 ⟨_, rfl, hc, rfl, hr.2,
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ht, k0, rfl, k2, k3, hr.1, rfl⟩, lent⟩
    · rw [h.2.2.1]
      refine spec_mono (gen_store (K := K) w a all hl rfl) fun ⟨o, s'⟩ ho => ?_
      rcases ho.split with ⟨z, e1, e2⟩ | ⟨N, ⟨n, ch', st'⟩, e1, e2, b, y, Rd, rfl, e3, e4, g1, g2, g3⟩ <;> simp only [making, e2]
      · exact e1
      · obtain rfl : n = _ := e3
        obtain rfl : ch' = _ := e4
        exact ⟨_, e1, g1, rfl, rfl, g2, g3, lent⟩
    · exact h.2.2.elim
    · obtain ⟨-, -, k1, ⟨q, k2, k3⟩, k4, -⟩ := h
      rw [k1]
      refine (spec_ok _).2 ⟨_, rfl, hc, rfl, ?_⟩
      simp only [Left, keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.party_result,
        keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey.coordinator_result, asks, bind_tc_ok, Std.uncurry_apply_pair,
        show s.public = some q from k2]
      split_ifs with p
      · generalize s.share = o at k4
        cases k4 p <;> simp only [asks, bind_tc_ok] <;> exact (spec_ok _).2 (by first | rfl | assumption)
      · exact (spec_ok _).2 k3
theorem keygens : Keygens := fun _ _ _ _ _ _ _ _ _ _ _ _ hrun placed hK hx =>
  ⟨fun c => ⟨fun a b => party_of ⟨a, b⟩ ((keygen_meets w hrun hK hx c).party w answers),
    fun a => party_waits fun _ _ _ _ h hc hp => served_eq w hc hp h.1 h.2.2.2.2.2.2.2.1 (iff_of_false nofun a),
    coordinator_of ((keygen_meets w hrun hK hx c).coordinator w answers)⟩, fun _ _ hc h0 hk =>
    ⟨fun r _ _ y fresh hd seat => gen_party w hrun placed (keygen_meets w hrun hK hx r) hc h0 hk r y fresh hd seat,
      gen_coordinator w hrun placed (keygen_meets w hrun hK hx default) hc h0 hk⟩⟩
end Refine.MoulinUnaided.Wire
