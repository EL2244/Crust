import Refine.MoulinMajorityFull.Proof.BatchEarlyRules
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyCheck
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyCommit
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyDeal
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyFrame
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyK1
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyLeft
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyReady
import Refine.MoulinMajorityFull.Proof.KeyRunOn
import Refine.MoulinMajorityFull.Proof.KeyRunShow
import Refine.MoulinMajorityFull.Proof.ReshareFactsK1
import Refine.MoulinMajorityFull.Proof.ReshareK1
open Common _root_.Rust MoulinMajority
open moulin_majority_full moulin_majority_full.alloc.vec.Vec.Insts moulin_majority_full.key_share moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem keyed_early_meets (hok : G.Ok) (hw : System.Platform.numBits = 64) (laws : ring.HeldLaws X) (home : Bytes → Option ℕ) {ρ : ℕ} {j : Party G} {parts : List Bytes} {d : Duty G}
    (x : link.Link) (task : moulin_majority_full.task.Task) (roster : Committee)
    (hx : LinkIs x (Here.begin j (.keygen ρ) parts) .early) (hb : link.line.Line.bare x.line = false)
    (ha : AskedIs X.toTables home (asked task) (Task.keygen (G := G) ρ)) (hparts : parts = (asked task).parts)
    (hr : bytes roster.val = d.committee) (hfits : CommitteeFits d.committee) (hlaid : Laid G ρ d.committee)
    (hhome : home (X.hashed "cohort" [d.committee]) = some ρ)
    (hkey : ∀ i, d.hostKey i = hostAt d.committee (G.point i - 1)) (hpoint : d.point = G.point j) (horigin : d.origin = [])
    (hkeys : d.keys = fun _ => []) (hkem : ∀ y, X.valid y = decide (X.K.key y))
    (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y) (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
    (hout : x.line.out = none) (hhostl : x.line.host.isSome) (hshort : ShortLine x.line) (hled : x.passed.bv = 0)
    (hrk : x.run_keys.val = []) (hseats : task.parties.val.length < 2 ^ 20) (hj : j ∈ (Task.keygen ρ : MoulinMajority.Task G).parties)
    (htok : (Task.keygen ρ : MoulinMajority.Task G).Ok) (hnp : NewPoints (Task.keygen ρ : MoulinMajority.Task G)) (hsm : Small (Task.keygen ρ : MoulinMajority.Task G))
    (hlf : LinkFits (Task.keygen ρ : MoulinMajority.Task G))
    (hpt : ∀ i ∈ allParties (Task.keygen ρ : MoulinMajority.Task G), 1 ≤ G.point i ∧ G.point i ≤ committeeSize d.committee)
    (hnamed : bytes task.committee.val = X.hashed "cohort" [d.committee]) (hgap : Gapless G) :
    Meets X.toTables (fun y : link.Link => y.line) endKind (moulin_majority_full.key.keyed_early x task roster)
      ((keyEarlyRun X.K d).run (Here.begin j (.keygen ρ) parts)) x.line
      (fun r x' v => match v.1 with
        | .done keep => ∃ made wide, r = .Ok (made, wide) ∧ KeyLateReady ρ x' v.2 keep made wide ∧
            StoreFacts d roster x' v.2
        | .last _ => False) := by
  have hnew : (Here.begin j (.keygen ρ) parts : Here G).l.task.receivers = ∅ := by simp [Here.begin, Task.receivers]
  rw [keyEarly_open X.K d _ hnew rfl]
  unfold moulin_majority_full.key.keyed_early
  obtain ⟨r0, hr0, cls, rfl, hcls⟩ := spec_imp_exists (key_class roster hr hfits hlaid)
  have e0 : ∀ {β : Type} (K : core.result.Result Params End → Result β),
      (do let i ← Committee.params roster; let o ← named i
          let r ← core.option.Option.ok_or o End.NoRun; K r) =
        ((do let i ← Committee.params roster; let o ← named i
             core.option.Option.ok_or o End.NoRun) >>= K) := by
    intro β K; simp only [LawfulMonad.bind_assoc]
  rw [e0, hr0, bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  have hc0 : QuorumIs x.quorum.val (Task.keygen ρ : MoulinMajority.Task G) := hx.group
  have e1 : ∀ {β : Type} (K : secret.Secret (alloc.vec.Vec U8) → Result β),
      (do let i1 ← x.quorum.val.len; let i2 ← link.PAIR_KEY * i1
          let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
          let keys ← secret.Secret.new (Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes) v
          K keys) =
        ((do let i1 ← x.quorum.val.len; let i2 ← link.PAIR_KEY * i1
             let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
             secret.Secret.new (Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes) v) >>= K) := by
    intro β K; simp only [LawfulMonad.bind_assoc]
  rw [e1]
  refine Check.meets_step (key_keys_spec hok htok hc0 hsm j d hkeys) fun keys hkk => ?_
  refine Check.meets_step (committee_hash_spec roster) fun a1 ha1 => ?_
  have hfirst : moulin_majority_full.key.first ⦃ v => (∀ (t : MoulinMajority.Task G) n kept, t.slots = 0 →
      List.Forall₂ (FieldIs t n kept) v.val [.nonces, .ciphertexts t.partyList t.partyList]) ∧
      ∀ c ∈ v.val, c.from = .Old ∨ c.from = .All ∨ c.from = .New ⦄ := by
    obtain ⟨v, e, h1⟩ := spec_imp_exists (key_first_spec (G := G))
    obtain ⟨v', e', h2⟩ := spec_imp_exists key_first_from
    rw [e] at e' ⊢
    simp only [Result.ok.injEq] at e'
    subst e'
    exact (spec_ok _).2 ⟨h1, h2⟩
  refine Check.meets_step hfirst fun v1 ⟨hv1, hvf1⟩ => ?_
  have hall := allParties_length_le hok htok
  have hfl : (Here.begin j (.keygen ρ) parts : Here G).l.task.rounds.getD 0 [] =
      .nonces :: [.ciphertexts (Task.keygen ρ : MoulinMajority.Task G).partyList (Task.keygen ρ : MoulinMajority.Task G).partyList] := by
    simp [Here.begin, Task.rounds]
  have hk1 := k1_start hok hx rfl rfl (.inl ⟨ρ, rfl⟩) rfl rfl htok hnp hsm hkem hct henc
    (by show 1568 * (allParties (Task.keygen ρ : MoulinMajority.Task G)).length ≤ 2 ^ 25; omega) hout hhostl
    task (Array.repeat 2#usize roster) a1 v1 keys d
    (key_hosts roster hr hfits hkey hpt j x.place.val) hkk (key_k64 rfl rfl rfl hj d)
    (key_ctx hnew hparts hr hnamed ha1) (reshare_sid hparts hseats)
    (cs := [.ciphertexts (Task.keygen ρ : MoulinMajority.Task G).partyList (Task.keygen ρ : MoulinMajority.Task G).partyList])
    (by
      simp only [allParties, List.length_append] at hall
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl
      exact ⟨_, _, rfl, by omega, by omega⟩) (by simp) hfl
    ⟨false, hv1 _ 0 false rfl⟩ hvf1 (by simp [Here.begin]) hshort (start_runs hrk (fun _ => rfl)) rfl
  have hk1' := meets_bare (meets_learns (meets_learns hk1 (learns_first X.K d rfl ({} : Message G) ∅ false false .other x.line))
    (learns_sid_first X.K d rfl rfl ({} : Message G) ∅ false false .other x.line)) hb
  refine meets_bind_pair hk1' ?_ ?_
  · rintro t1 x1 ⟨v1', H1⟩ ⟨⟨⟨⟨rfl, hx1, hsh1, hpass1, hkl1, hK1, y1, hv1⟩, hAG⟩, hRid1⟩, hbl1⟩
    simp only at hv1 hx1 hK1 hAG
    subst hv1
    have hAG1 : ArcsGood H1 := hAG y1 rfl
    have hRidK1 : SidKept H1 := by
      obtain ⟨hp1, hrr1, hn1'⟩ := hRid1 y1 rfl
      refine sidKept_of ?_ hp1 hrr1
      rw [← hx1.sid (by rw [hn1']; omega)]
      simp [bytes]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have e1 : H1.l.task = (Task.keygen ρ : MoulinMajority.Task G) := hK1.t
    have e2 : H1.l.party = j := hK1.party
    refine Check.meets_step (degree_holds_spec roster task.committee x1.quorum.val.f (by rw [hr]; exact hfits)
      (by rw [hr]; exact hnamed) (by rw [hr]; exact key_degree hok (e1 ▸ hx1.group) hlaid hj)) fun _ _ => ?_
    show Meets _ _ _ _ (((earlyP (partyRole X.K) (keyEarlyFlow (Task.keygen ρ) j)) >>= _) H1) _ _
    rw [show ∀ (g : Last _ → Run G (Last OutputShares)), ((earlyP (partyRole X.K) (keyEarlyFlow (Task.keygen ρ) j)) >>= g) H1 =
        ((earlyP (partyRole X.K) (keyEarlyFlow (Task.keygen ρ) j)).run H1 >>= fun p => (g p.1).run p.2) from fun g => rfl]
    refine meets_then_pure (meets_learns (meets_learns (R := fun r x' v => match v.1 with
      | .done κ => v.2.l.task = .keygen ρ ∧ ∃ made wide, r = .Ok (made, wide) ∧ (SidKept v.2 → FrameOf H1 v.2 →
          KeyLateReady ρ x' ({ v.2 with l := { v.2.l with runBelow := .inr 0 } } : Here G)
            ((κ.out v.2.l.party v.2.own + Pi.single .pad (padOver v.2.l.party v.2.l.task.parties v.2.own.streams .online)) +
              Pi.single .wideMask v.2.wide) made wide ∧
          StoreFacts d roster x' ({ v.2 with l := { v.2.l with runBelow := .inr 0 } } : Here G))
      | .last _ => False) ?_ (learns_sid_early X.K (keyEarlyFlow (Task.keygen ρ) j) (by rw [hK1.n]; omega) hRidK1 x1.line))
      (learns_frame_early X.K (keyEarlyFlow (Task.keygen ρ) j) (by rw [hK1.n]; omega) x1.line)) ?_
    · rw [keyEarlyFlow_eq]
      have hR1 := mrel_k1 hok hx1 hsh1 hK1 hAG1 hlf htok
      refine Batch.meets_sendAfter (Q := fun d L' y σ => KeyDealt ρ j L' d y σ ∧ link.line.Line.bare L'.line = false ∧
          LinkKept x1 L')
        (meets_weaken (meets_code_and (meets_bare (key_deal_step hok hw hR1 hK1 htok) hbl1)
          (fun t L' hc => deal_kk x1 _ _ _ (t, L') hc)) (fun _ _ h => h)
          fun _ _ _ ⟨⟨⟨d, y, h1, h2, h3⟩, hbb⟩, hkk⟩ => ⟨d, y, h1, h2, h3, hbb, hkk⟩) ?_ ?_
      · rintro dd L' y σ' ⟨⟨H', yy, pts0, rfl, rfl, hR', hn', hszm, hD⟩, hbl2, hkk2⟩
        obtain ⟨pts, c, ld⟩ := dd
        show Meets _ _ _ (Bind.bind _ _) _ _ _
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        show Meets _ _ _ (Bind.bind _ _) ((earlyP (partyRole X.K) (Key.makeShows (Task.keygen ρ) j >>= _)).run _) _ _
        rw [earlyP_bind_st, StateT.run_bind]
        have hRσ : MRel .early false (.keygen ρ) j L' (tailOneX H' yy) := mrel_tailOneX yy hR'
        refine meets_bind_proj (meets_code_and (meets_bare (Key.run_on_meets link.Link.Insts.Moulin_majority_fullPrepRunning (·.line) (partyRole X.K)
          (MRel .early false (.keygen ρ) j) (fun H => H.l.sid) (fun H => H.l.task) true (LinkRoundK .early) MOut
          (MShown (.keygen ρ) j) (partyRunning hok .early (by decide) false (.keygen ρ) j) rfl (fun H => H.l.n + 1) rfl hj
          (partyShowLaws hok false ρ j) hRσ hRσ.2.1 (by simp [tailOneX, hn']) hszm hD hcls) hbl2) (fun t z hc => run_on_kk L' _ cls (t, z) hc)) ?_ ?_
        · rintro t4 ⟨x4, prog4⟩ ⟨v4, H4⟩ ⟨⟨⟨hR4, hv4⟩, hbl4⟩, hkk4⟩
          rcases v4 with ⟨out, seen, n, r⟩ | m4
          swap
          · exact absurd hv4 id
          obtain ⟨outs, rfl, rfl, hn4, hown4, hA4, hRd4⟩ := hv4
          show Meets _ _ _ (Bind.bind _ _) _ _ _
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          refine Check.meets_step (made_of_outputs rfl r 0 0 hA4 hszm hD (by simp [Plan.count, Task.plan])
            (by simp [Plan.count, Task.plan])) fun made hmade => ?_
          have hn16 : H4.l.n = 16 := by simp at hn4; omega
          have hown : H4.own = (tailOneX H' yy).own := hown4
          have hOn := onLink_of_mrel htok hR4 hn16 rfl
          simp only [afterLast]
          show Meets _ _ _ _ ((earlyP (partyRole X.K) (Plan.check (Task.keygen ρ) (Task.keygen ρ).plan j seen 17 >>= fun _ => _)).run H4) _ _
          rw [earlyP_bind_st, StateT.run_bind]
          have hcc : moulin_majority_full.key.CHECKED.val < 64 := by unfold moulin_majority_full.key.CHECKED; decide
          refine meets_bind_proj (meets_code_and (meets_bare (Check.run_spec (K := X.K) laws (by have h := Check.checks_of (t := (Task.keygen ρ : MoulinMajority.Task G)) hok htok rfl hsm rfl; rwa [show (Task.keygen ρ : MoulinMajority.Task G).attempts = 0 from rfl, if_pos rfl] at h)
            lasts_bare hj hOn (by rw [hown]; exact hRd4) (by rw [hown]; exact left_of_dealt hszm hD)) hbl4)
            (fun t L hc => check_run_kk x4 prog4 pts (t, L) hc)) ?_ ?_
          · rintro t5 x5 ⟨v5, H5⟩ ⟨⟨⟨rfl, hv5, hOn5⟩, hbl5⟩, hkk5⟩
            simp only at hv5 hOn5 hbl5
            subst hv5
            have hn22 : H5.l.n = 22 := by have := hOn5.count; omega
            have ht5 : H5.l.task = .keygen ρ := hOn5.task
            have hRel5 : LinkRel .early x5 H5 := ⟨hOn5.link, by omega, hOn5.rest, hOn5.short⟩
            obtain ⟨x6, hnote, hR6, hl6, hp6, hk6⟩ := link_noted hRel5 moulin_majority_full.key.CHECKED hcc (.Ok ())
            have hnote' : x5.note moulin_majority_full.key.CHECKED (.Ok ()) = ok (.Ok (), x6) := hnote
            show Meets _ _ _ (Bind.bind _ _) _ _ _
            rw [hnote', bind_tc_ok]
            show Meets _ _ _ (Bind.bind _ _) _ _ _
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
            simp only [afterLast]
            show Meets _ _ _ _ ((earlyP (partyRole X.K) (exchange { echo := (Task.keygen ρ : MoulinMajority.Task G).parties, step := .commit } >>= fun _ => _)).run H5) _ _
            rw [earlyP_bind_st, StateT.run_bind, ← hl6]
            refine meets_bind_pair (commit_wide_meets hok hR6.1 hn22 ht5 hOn5.rest (by rw [ht5]; exact htok) (by rw [ht5]; exact hnp)
              (by rw [ht5]; exact hsm) (by rw [ht5, hOn5.party]; exact hj) hOn5.attempts (by rw [hl6]; exact hOn5.short)
              (by rw [hl6]; exact hbl5) (by rw [ht5, hOn5.party]; exact hOn5.keys hOn5.rest) hOn5.showLen) ?_ ?_
            · rintro t7 x7 ⟨v7, H7⟩ ⟨wide, y7, H'', z7, rfl, hv7, hL7, hsh7, hbl7, hfr7, hp7, hk7, hlen7, hwok7, hwide7⟩
              simp only [Prod.mk.injEq] at hv7
              obtain ⟨rfl, rfl⟩ := hv7
              show Meets _ _ _ (Bind.bind _ _) _ _ _
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
              have ht7 : (tail22State X.toTables y7 H'' z7).l.task = .keygen ρ := hfr7.t.trans ht5
              have hmade' : MadeIs made (keyKeep (.keygen ρ) j H4.own out r 0 0) := by rw [hown]; exact hmade
              have hA4' : Key.OutputsAt (.keygen ρ) j H4.own out outs pts prog4 := by rw [hown]; exact hA4
              refine meets_pure rfl rfl ⟨ht7, made, wide, rfl, fun hrid hfr => key_late_ready hok hL7 hsh7 hbl7 hfr7 ht5 hOn5.party
                hn22 hOn5.attempts hOn5.rest hOn5.own (hOn5.keys hOn5.rest) hOn5.showLen hj htok hnp hsm hmade' hA4' hlen7 hwok7
                hwide7 ?_ ?_ hrid hK1 hfr hr hfits hpoint horigin hgap hlaid⟩
              · rw [hp7, hp6, hkk5.1, hkk4.1, hkk2.1, hpass1]
                simp [hled]
              · rw [hk7, hk6, hkk5.2, hkk4.2, hkk2.2]
                exact hkl1
            · intro t L1 h hk
              obtain ⟨e, rfl⟩ := endKind_err hk
              refine ⟨.Err e, ?_, ?_⟩
              · simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
              · cases e with
                | Failed x => cases x <;> exact hk
                | _ => exact hk
          · intro t L₁ h hk
            obtain ⟨e, rfl⟩ := endKind_err hk
            obtain ⟨⟨o', L'⟩, hr, h1, h2⟩ := spec_imp_exists (link.Link.note_spec L₁ moulin_majority_full.key.CHECKED hcc (.Err e))
            simp only at h1 h2
            subst h1
            refine ⟨.Err e, L', ?_, by rw [h2], ?_⟩
            · show (do let (r4, link6) ← L₁.note moulin_majority_full.key.CHECKED (.Err e); _) = _
              rw [hr]
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            · cases e with
              | Failed x => cases x <;> exact hk
              | _ => exact hk
        · rintro t ⟨L1, P1⟩ h hk
          obtain ⟨e, rfl⟩ := endKind_err hk
          refine ⟨.Err e, L1, ?_, rfl, ?_⟩
          · simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          · cases e with
            | Failed x => cases x <;> exact hk
            | _ => exact hk
      · intro e L'
        exact ⟨L', by simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual], rfl⟩
    · rintro r x' ⟨v, H'⟩ ⟨⟨h, hlr⟩, hlf⟩
      rcases v with κ | m
      · obtain ⟨ht', made, wide, rfl, hLS⟩ := h
        obtain ⟨hL, hsf⟩ := hLS (hlr κ rfl).1 (hlf κ rfl).1
        refine ⟨(Last.done ((κ.out H'.l.party H'.own + Pi.single .pad (padOver H'.l.party H'.l.task.parties H'.own.streams .online)) +
          Pi.single .wideMask H'.wide), ({ H' with l := { H'.l with runBelow := .inr 0 } } : Here G)), ?_, ⟨made, wide, rfl, hL, hsf⟩⟩
        show (do let keep ← pass κ 0; pure (Last.done keep) : Run G (Last OutputShares)).run H' = _
        simp only [pass, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
          if_pos (show H'.l.task.slots = 0 by rw [ht']; rfl)]
        split
        · rfl
        · rename_i h; rw [ht'] at h; cases h
        · rename_i h; rw [ht'] at h; cases h
      · exact absurd h id
  · intro t L1 h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, ?_, ?_⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · cases e with
      | Failed x => cases x <;> exact hk
      | _ => exact hk

end Refine.MoulinMajorityFull
