import Refine.MoulinMajorityFull.Proof.BatchRules
import Refine.MoulinMajorityFull.Proof.LinkK1Data
import Refine.MoulinMajorityFull.Proof.LinkK1Keyless
import Refine.MoulinMajorityFull.Proof.LinkK1Round
import Refine.MoulinMajorityFull.Proof.LinkK1TailMeets
import Refine.MoulinMajorityFull.Proof.LinkSendSpec
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key.kem_exchange
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem greet.k1_spec (ok : G.Ok) {x : link.Link} {H : Here G} (hx : LinkIs x H .early) (hn : H.l.n = 0)
    (hb : H.bare = false) (hk : (∃ ρ, H.l.task = .keygen ρ) ∨ (∃ S key ρ, H.l.task = .reshare S key ρ)) (hltr : H.l.attempts = 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (hkem : ∀ y, X.valid y = decide (X.K.key y)) (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y)
    (henc : ∀ key c, (X.K.enc key c).1.length = 1568) (hbig : 1568 * (allParties H.l.task).length ≤ 2 ^ 25)
    (hout : x.line.out = none) (hhostl : x.line.host.isSome)
    (task : task.Task) (rosters : Std.Array key_share.Committee 2#usize) (context : Std.Array U8 64#usize)
    (fields : alloc.vec.Vec wire.Field) (keys : secret.Secret (alloc.vec.Vec U8)) (d : Duty G)
    (hhost : ∀ q, q < (allParties H.l.task).length → q ≠ x.place.val → ∀ s : U8,
      s.val = G.point ((allParties H.l.task).getD q H.l.party) →
      key_share.Committee.key (if H.l.task.partyList.length ≤ q then rosters.val[1]! else rosters.val[0]!) s
        ⦃ k => bytes k.val = d.hostKey ((allParties H.l.task).getD q H.l.party) ⦄)
    (hkeys : (bytes keys.val).length = 64 * (allParties H.l.task).length ∧ ∀ p j, partyOfPlace H.l.task p = some j → j ≠ H.l.party →
      d.keys j ≠ [] → blockAt 64 p (bytes keys.val) = d.keys j)
    (hk64 : ∀ j ∈ allParties H.l.task, j ≠ H.l.party → j ∉ targetsOf H → (d.keys j).length = 64)
    (hctx : bytes context.val = if H.l.task.receivers = ∅ then H.l.parts.getD 3 [] else List.ofFn (X.hashOf "task" H.l.parts))
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄)
    {b : Message G} {echo : Finset (Party G)} {spread : Bool} {step : Step}
    (hfields : ∃ kept, List.Forall₂ (FieldIs H.l.task 0 kept) fields.val (H.staged step).l.fields)
    (hok : RoundOk H .early b echo false spread step) (hfit : FormFits fields H step)
    (htf : TradeFits fields H .early step) (hshort : ShortLine x.line)
    (hruns : ∀ p j, partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
      blockAt 64 p (bytes x.run_keys.val) = H.runs j)
    (hstart : H.l.start = 0) (hnon : (H.staged step).l.fields.head? = some .nonces) :
    Meets X.toTables (·.line) endKind (exchange_keys x task (rosters, context) fields keys)
      (StateT.run (setup X.K d *> Here.send X.K b echo false spread step) H) x.line
      (fun t x' v => t = .Ok () ∧ LinkIs x' v.2 .early ∧ ShortLine x'.line ∧ x'.passed = x.passed ∧
        (bytes x'.keys.val.val).length = 64 * (allParties H.l.task).length ∧ K1Frame H v.2 ∧ ∃ y, v.1 = Last.done y) := by
  obtain ⟨kept, hF⟩ := hfields
  have hff : (H.staged step).l.fields = H.l.task.rounds.getD 0 [] := by simp [Here.staged, Link.fields, hltr, hn]
  rw [hff] at hF
  have hflen : fields.val.length = (H.l.task.rounds.getD 0 []).length := hF.length_eq
  have hcount : 1 ≤ fields.len.val ∧ fields.len.val < Usize.max := by
    simp only [alloc.vec.Vec.len_val, hflen]
    rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> simp [hρ, Task.rounds] <;> have := Code.usize_big <;> omega
  have hpl := hx.place
  have hp : x.place.val < (allParties H.l.task).length := by
    unfold partyOfPlace at hpl; exact (List.getElem?_eq_some_iff.1 hpl).1
  have hseat : (allParties H.l.task)[x.place.val] = H.l.party := by
    unfold partyOfPlace at hpl; exact (List.getElem?_eq_some_iff.1 hpl).2
  rw [show (setup X.K d *> Here.send X.K b echo false spread step) =
    (setup X.K d >>= fun _ => Here.send X.K b echo false spread step) from seqRight_eq_bind _ _, StateT.run_bind]
  unfold exchange_keys
  simp only []
  refine meets_bind_fun (k1_data_meets ok ht hk hn hltr hnp hs hx.group hp hseat hkem henc hout hhostl hshort rosters
    fields.len hcount.1 hcount.2 d hhost hbig) ?_ ?_
  · rintro t L₁ ⟨⟨⟩, H₁⟩ ⟨y1, y2, caps, secs, data, rfl, hL₁, hH₁, hh₁, ho₁, hs₁, hcaps, hsecs, hdata⟩
    dsimp only at hH₁
    subst hH₁
    have hnt1 : ∀ f ∈ ((setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).staged step).l.fields,
        Tagged f = false := by
      have e : ((setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).staged step).l.fields =
          H.l.task.rounds.getD 0 [] := by simp [setupH, Here.staged, Link.fields, hltr, hn]
      rw [e]
      intro f hf
      rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> rw [hρ] at hf <;> simp [Task.rounds] at hf <;>
        rcases hf with rfl | rfl | rfl <;> rfl
    have hx₁ : LinkIs L₁ ({ setupH X.K d H (X.toTables.source y1) (X.toTables.source y2) with keys := H.keys } : Here G)
        .early := by
      rw [hL₁]; exact linkIs_setupH_keys hx (by decide) X.K d _ _ L₁.line
    have hF₁ := (k1_round ok H ht hltr hk hn hp hseat d y1 y2 henc (b := b) (echo := echo) (lists := false)
      (spread := spread) (step := step) fields ⟨kept, hff ▸ hF⟩ data (by simpa [alloc.vec.Vec.len_val] using hdata)).keys
      hnt1 H.keys
    have hok₁ : RoundOk ({ setupH X.K d H (X.toTables.source y1) (X.toTables.source y2) with keys := H.keys } : Here G)
        .early b echo false spread step := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
      refine ⟨h1, h2, h3, h4, ?_, ?_⟩
      · simp [ListsPass, sentRun]
      · revert h6
        cases step <;> simp [setupH]
    have hfit₁ : FormFits fields ({ setupH X.K d H (X.toTables.source y1) (X.toTables.source y2) with keys := H.keys } : Here G)
        step := by
      obtain ⟨a1, a2, a3, a4⟩ := hfit
      exact ⟨a1, a2, a3, a4⟩
    have htf₁ : TradeFits fields ({ setupH X.K d H (X.toTables.source y1) (X.toTables.source y2) with keys := H.keys } : Here G)
        .early step := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := htf
      have htr0 : H.l.task.candidates = 0 := by rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> rw [hρ] <;> rfl
      refine ⟨a1, a2, a3, a4, ?_, fun h => absurd h (by decide), a7, a8, ?_, a10⟩
      · have hs0 : (setupH X.K d H (X.toTables.source y1) (X.toTables.source y2)).seeds = [] := by
          simp [setupH, htr0]
        rw [hs0]
        simp only [List.flatten_nil, List.nil_append]
        refine le_trans ?_ a5
        simp [setupH]
      · exact a9
    simp only [Std.uncurry_apply_pair, Function.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    simp only [Here.send, Role.oneRound, partyRole, StateT.run_bind]
    have egame := sendHead_keys ({ setupH X.K d H (X.toTables.source y1) (X.toTables.source y2) with keys := H.keys } : Here G)
      d.keys b echo false spread step hnt1
    erw [egame]
    simp only [LawfulMonad.bind_assoc, pure_bind]
    refine meets_bind_fun (meets_host hh₁ (meets_out (Link.open_kept_spec ok hx₁ hn ht hnp hs task hF₁ hok₁ hfit₁ htf₁
      hs₁ hrid (fun _ => by rw [hL₁]; exact hruns) (by simpa [setupH] using hstart)
      (by simpa [setupH, Here.staged, Link.fields] using hnon)))) ?_ ?_
    · rintro t x3 ⟨v1, H'k⟩ ⟨⟨⟨hx3, hsl3, ld, y, rfl, hv, hout3, hfr, -, hkept⟩, ho3⟩, hh3⟩
      dsimp only at hv
      subst hv
      set H' : Here G := { H'k with keys := d.keys } with hH'
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        secret.Secret.Insts.CoreOpsDerefDeref.deref]
      have eT : H'.l.task = H.l.task := hfr.t
      have eS : H'.l.party = H.l.party := hfr.party
      have eTr : H'.l.attempts = H.l.attempts := hfr.attempts
      have eSt : H'.l.start = H.l.start := hfr.start
      have eB : H'.bare = H.bare := hfr.bare
      have hy0 : y.n = 0 := hfr.n.trans hn
      have hn1 : H'.l.n = 1 := by rw [hfr.next, hy0]
      have htr0 : H.l.task.candidates = 0 := by rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> rw [hρ] <;> rfl
      have eSeeds : H'.seeds = [] := by rw [hfr.seeds]; simp [setupH, htr0]
      have eK : H'.keys = d.keys := rfl
      have hta : targetsOf (atFirst H') = targetsOf H := by
        unfold targetsOf; simp [atFirst, Link.fields, eT, eS, eTr, hltr, hn]
      have hsent' : ∀ j, H'.sent j = sentAt (capsList d.hostKey (X.toTables.source y1) (targetsOf (atFirst H'))) j := by
        intro j; rw [hfr.sent, hta, setupH_sent]
      have hctx' : bytes context.val = keyedCtx H' := by
        rw [hctx]; unfold keyedCtx; rw [eT, hfr.parts]; rfl
      have hkb' : ∀ p j, partyOfPlace H'.l.task p = some j → j ≠ H'.l.party → H'.keys j ≠ [] →
          blockAt 64 p (bytes keys.val) = H'.keys j := by
        intro p j hpj hne hnz
        rw [eT] at hpj; rw [eS] at hne; rw [eK] at hnz ⊢
        exact hkeys.2 p j hpj hne hnz
      have hk64' : ∀ j ∈ allParties H'.l.task, j ≠ H'.l.party → j ∉ targetsOf (atFirst H') → (H'.keys j).length = 64 := by
        intro j hj hne hnt
        rw [eT] at hj; rw [eS] at hne; rw [hta] at hnt; rw [eK]
        exact hk64 j hj hne hnt
      have hpass : x3.passed = x.passed := by rw [hkept.passed, hL₁]
      have hplace : x3.place.val = x.place.val := by
        have h3 := hx3.place
        rw [eT, eS] at h3
        unfold partyOfPlace at h3 hpl
        have hq := (List.getElem?_eq_some_iff.1 h3).1
        exact ((allParties_nodup ht).getElem_inj_iff (hi := hq) (hj := hp)).1
          ((List.getElem?_eq_some_iff.1 h3).2.trans (List.getElem?_eq_some_iff.1 hpl).2.symm)
      refine k1_tail_meets ok (H := H) (H' := H') (eT ▸ ht) (eT ▸ hk) (eT ▸ hnp) (eT ▸ hs) (eT ▸ ⟨ok, ht, hnp, hs⟩) (K0 := H'k.keys) hx3 hn1
        (eB.trans hb) hh3 (ho3.trans ho₁) hsl3 (eTr.trans hltr) hpass hout3 hy0 d (X.toTables.source y1) hsent'
        caps secs ?_ ?_ henc hct context hctx' keys (by rw [eT]; exact hkeys.1) hkb' hk64' eT eS eTr eSt eB eSeeds
      · rw [hcaps, eT, eS, hplace]
      · rw [hsecs, eT, eS, hplace]
    · intro t L₂ h he
      obtain ⟨e, rfl⟩ := endKind_err he
      refine ⟨.Err e, ?_, ?_⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      · cases e with
        | Failed f => cases f <;> exact he
        | _ => exact he
  · intro t L₁ h he
    obtain ⟨e, rfl⟩ := endKind_err he
    refine ⟨.Err e, ?_, ?_⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    · cases e with
      | Failed f => cases f <;> exact he
      | _ => exact he
end Refine.MoulinMajorityFull
