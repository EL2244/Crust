import Refine.MoulinMajorityFull.Proof.FipsExpand
import Refine.MoulinMajorityFull.Proof.KeyOpenRunAsk
import Refine.MoulinMajorityFull.Proof.KeyOpenRunOmega
import Refine.MoulinMajorityFull.Proof.KeyOpenRunTz
open _root_.Rust Moulin.Engine MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem open_key_meets (hok : G.Ok) (hw : System.Platform.numBits = 64) {ρ : ℕ} (d : Duty G) (keep : OutputShares)
    {x : link.Link} {H : Here G} (hx : LinkRel .committed x H) (hK : KeygenAt H ρ 23) (hom : MoulinMajority.cut (12, 0) (keep .seedCoin) = keep .seedCoin)
    (hrid : H.l.sid = List.ofFn (H.reply 1).sid) (made : key.Made) (hm : MadeIs made keep) (entry : alloc.vec.Vec U8)
    (hentry : ∀ fs, moved.summed (Array.make 2#usize [1301#usize, 1301#usize]) = ok fs →
      LinkRoundK .committed fs (vecOne entry) H ((sent24 H.l.task H.l.party).body keep) ∅ false false .other) :
    Meets X.toTables (·.line) endKind (key.open_key link.Link.Insts.Moulin_majority_fullOpenOpener x entry (some made))
      ((late X.K keep (serve d keep) (keygenHead H.l.task H.l.party (H.reply 1).sid 0 0)).run H) x.line
      (fun r x' v => LinkRel .committed x' v.2 ∧ KeygenAt v.2 ρ 27 ∧ v.2.l.party = H.l.party ∧ v.2.l.task = H.l.task ∧
        v.2.l.sid = H.l.sid ∧ x'.passed.bv = x.passed.bv ||| LinkMath.bitOf true key.COINS.val |||
          LinkMath.bitOf true key.LISTS.val ||| LinkMath.bitOf true key.RANGE.val ||| LinkMath.bitOf true key.TIES.val ∧
        x'.keys = x.keys ∧ match v.1 with
        | .done p => ∃ pk mv, r = .Ok (pk, mv) ∧ OpenedKey pk mv p.1 p.2 keep
        | .last _ => False) := by
  unfold key.open_key
  refine Check.meets_step (Q := fun a => a = 1301#usize) (by unfold moved.WIDE moved.BASE moved.CHECKS; step*) ?_
  rintro _ rfl
  have har : Array.repeat 2#usize 1301#usize = Array.make 2#usize [1301#usize, 1301#usize] := rfl
  rw [har, keygenHead_eq]
  unfold late
  rw [lateP_send_round, StateT.run_bind]
  refine meets_bind_pair (sums_party hok keep hx hK entry hentry) ?_ ?_
  · rintro t x1 ⟨lv, H1⟩ ⟨dp, dq, y, rfl, rfl, hx1, hK1, hse1, hte1, hri1, hpa1, hps1, hke1, tp, tq⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have gp : ∀ a ∈ dp.val, FpOk a := fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (tp.2 i hi).1
    refine Check.meets_step (Moved.new_spec dp dq (by rw [tp.1]; norm_num) gp) fun mv hmv => ?_
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    obtain ⟨e, he, hev⟩ := spec_imp_exists (Bits.write_values_spec fpLaws fp_bits (by decide) (alloc.vec.Vec.deref made.omega)
      (by simpa [alloc.vec.Vec.deref] using hm.omegaOk) (by simp [alloc.vec.Vec.deref, hm.omegaLen]; scalar_tac))
    rw [he]
    simp only [bind_tc_ok]
    have hpack : bytes e.val = MoulinMajority.pack [(false, 12)] (keep .seedCoin) := by
      rw [hev, Bits.pack_one, residues_of fpLaws _ 12 (fun k => (keep .seedCoin k).1) (by simpa [alloc.vec.Vec.deref] using hm.omegaLen)
        (fun k hk => by simpa [alloc.vec.Vec.deref] using hm.omega k hk)]
      simp [Bits.wordsOf, width]
    obtain ⟨fs, hfs, c, hc1, hc2⟩ := spec_imp_exists (omega_fields_spec (G := G))
    rw [hfs]
    simp only [bind_tc_ok, Aeneas.Std.lift]
    have hF25 : LinkRoundK .committed fs (vecOne e) H1 ((omegaSent H.l.task H.l.party).body keep) (omegaSent H.l.task H.l.party).echo
        (omegaSent H.l.task H.l.party).lists (omegaSent H.l.task H.l.party).spread (omegaSent H.l.task H.l.party).step := by
      refine ⟨?_, ?_⟩
      · have := round25_ok hok hK1 hom hfs hpack
        rw [hse1, hte1] at this
        exact this
      · first | exact trade_omega hok hK1 hfs | exact trade_omega hok hK1 hK1.shows hfs
    have hL := landsLate_party hok hx1 hK1 (by norm_num) (by norm_num) (omegaSent H.l.task H.l.party) hF25
    unfold vecOne at hL
    refine meets_round_late_pair hL ?_ ?_
    · rintro ld2 x2 r l H2 ⟨hx2, hK2, hse2, hte2, hri2, hpa2, hps2, hke2, -, y2, H2', hO2, hf2, -, hr2, hl2⟩
      obtain ⟨z, okω, hz, hokω, hzc⟩ := omega_reads hok hK1 hO2 hf2 hfs
      rw [hte1, ← hl2] at hokω hzc
      obtain ⟨r2, e2, v4, b4, rfl, t4, eb4⟩ := spec_imp_exists (coin_spec fpLaws hz)
      simp only [e2, bind_tc_ok]
      cases hfit : fit G.point H.l.task.parties H.l.task.f l with
      | none =>
        have hno : ¬ okω := by rw [hokω, hfit]; simp
        have hb4 : b4 = false := by
          cases b4
          · rfl
          · exact absurd (eb4.1 rfl) hno
        have hprog : (lateP (partyRole X.K) keep (serve d keep) ((fitted H.l.task.parties H.l.task.f l >>= fun co => pure (co 0)) >>=
            fun v => keygenAfterOmega H.l.task H.l.party (H.reply 1).sid 0 0 y.1 v)).run H2 = halt .fail := by
          simp only [fitted, hfit, Option.elim]
          rfl
        rw [hprog]
        obtain ⟨x3, hn3, -, hl3, hpx3, hkx3⟩ := link_noted hx2 key.COINS (by simp [key.COINS]) (.Err (.Failed .OpenedDegree))
        refine meets_halt (t := .Err (.Failed .OpenedDegree)) (L' := x3) ?_ hl3 rfl
        rw [hb4]
        simp [Check.check_eq_ite .OpenedDegree (b := false) (p := False) (by simp), hn3, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | some c =>
        have hyes : okω := hokω.2 (by rw [hfit]; rfl)
        have hb4 : b4 = true := eb4.2 hyes
        obtain ⟨x3, hn3, hx3, hl3, hpx3, hkx3⟩ := link_noted hx2 key.COINS (by simp [key.COINS]) (.Ok ())
        have hprog : ((fitted H.l.task.parties H.l.task.f l >>= fun co => pure (co 0)) >>=
            fun v => keygenAfterOmega H.l.task H.l.party (H.reply 1).sid 0 0 y.1 v : PostCommit G _) =
            keygenAfterOmega H.l.task H.l.party (H.reply 1).sid 0 0 y.1 (c 0) := by
          simp only [fitted, hfit, Option.elim]
          rfl
        rw [hprog, hb4]
        show Meets _ _ _ (do let r3 ← moulin_majority_full.check Test.OpenedDegree true; _) _ _ _
        rw [Check.check_eq_ite .OpenedDegree (b := true) (p := True) (by simp), if_pos trivial, bind_tc_ok]
        simp only [hn3, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
        show Meets _ _ _ (Bind.bind _ _) _ _ _
        simp only [bind_tc_ok]
        refine late_ask_matrix d keep H2 _ _ _ ?_
        refine late_ask_weights d keep H2 _ _ _ _ ?_
        have hv4 : Check.Tab Check.IsP v4.val 12 (fun k => nth (fun l : Fin 12 => (c 0 l).1) k) := by
          refine ⟨t4.1, fun k hk => ?_⟩
          have hk' : k < 12 := t4.1 ▸ hk
          obtain ⟨g1, g2⟩ := t4.2 k hk
          refine ⟨g1, ?_⟩
          rw [show fpOf v4.val[k] = fpLaws.val v4.val[k] from rfl, g2, hzc c hfit k hk']
          simp [nth, hk']
        have hv4g : ∀ a ∈ v4.val, FpOk a := fun a ha => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha; exact (hv4.2 k hk).1
        obtain ⟨b, hb, -⟩ := spec_imp_exists (Bits.write_values_spec fpLaws fp_bits (by decide) (alloc.vec.Vec.deref v4)
          (by simpa [alloc.vec.Vec.deref] using hv4g) (by simp [alloc.vec.Vec.deref, hv4.1]; scalar_tac))
        have hbω := omega_write (alloc.vec.Vec.deref v4) (fun l : Fin 12 => (c 0 l).1) (by simpa [alloc.vec.Vec.deref] using hv4) b hb
        simp only [show link.Link.Insts.Moulin_majority_fullPrepRunning.rid x3 = ok x3.rid from rfl, bind_tc_ok]
        obtain ⟨w, hw1, hwl, hwv⟩ := spec_imp_exists (moved_weights_spec x3.rid (alloc.vec.Vec.deref v4) b
          (by simp [alloc.vec.Vec.deref, hv4.1]) hb)
        rw [hw1, bind_tc_ok]
        obtain ⟨a2, ha2, hrho⟩ := spec_imp_exists (rho_spec (alloc.vec.Vec.deref v4) (by simp [alloc.vec.Vec.deref, hv4.1])
          (by simpa [alloc.vec.Vec.deref] using hv4g))
        rw [ha2, bind_tc_ok]
        obtain ⟨m, hm1, hmx⟩ := spec_imp_exists (Fips.expand_spec a2)
        rw [hm1, bind_tc_ok]
        have homega : (fun j : Fin 12 => valAt fpOf (alloc.vec.Vec.deref v4).val j) = (fun l : Fin 12 => (c 0 l).1) := by
          funext j
          have hj : j.val < v4.val.length := by rw [hv4.1]; exact j.2
          obtain ⟨-, e⟩ := hv4.2 j hj
          have hd : (alloc.vec.Vec.deref v4).val = v4.val := by simp [alloc.vec.Vec.deref]
          rw [hd]
          simp only [valAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
            Option.map_some, Option.getD_some]
          rw [e]
          simp [nth]
        have hrhoeq : fixed 32 a2.val = rhoOf (fun l : Fin 12 => (c 0 l).1) := by
          funext i
          apply Fin.ext
          rw [← homega, ← hrho i]
          have hl : a2.val.length = 32 := by simp
          simp [fixed, fix, bytes, Rust.byte, List.getD_eq_getElem?_getD, hl]
        rw [hrhoeq] at hmx
        have hvp : ∀ i < 1301, valAt fpOf dp.val i = (y.1.sum i).1 := fun i hi => by
          have hi' : i < dp.val.length := by rw [tp.1]; exact hi
          simp only [valAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
            Option.getD_some]
          exact (tp.2 i hi').2
        have hwg : ∀ l (hl : l < 21) i (hi : i < 1280), weightAt w l i =
            ((X.ora (.tie (H.reply 1).sid fun l : Fin 12 => (c 0 l).1) ⟨l, hl⟩ ⟨i, hi⟩).val : ℤ) - 128 := by
          intro l hl i hi
          have hr3 : bytes x3.rid.val = List.ofFn (H.reply 1).sid := by
            rw [hx3.1.sid hx3.2.1, hri2, hri1, hrid]
          rw [hwv l hl i hi, tieRow, hr3, hbω, tieRow_ora _ _ l hl i hi]
        rw [← hl3]
        exact meets_weaken (open_tz_meets hok hw d keep hx3 hK2 (hse2.trans hse1) (hte2.trans hte1) (hri2.trans hri1) made hm
          y.1 mv hmv.1 hmv.2.1 (fun i hi => by rw [hmv.2.2.1 i hi, hvp i (by omega)])
          (by rw [hmv.2.2.2.1]; simpa using tp.drop 1280)
          (by rw [hmv.2.2.2.2]; exact tq) (fun l : Fin 12 => (c 0 l).1) _ w hwl hwg m hmx) (fun _ _ h => h)
          (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, by rw [h6, hpx3, hps2, hps1]; rfl,
            by rw [h7, hkx3, hke2, hke1], h8⟩)
    · intro e L'
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · intro t L1 h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, ?_, ?_⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · cases e with
      | Failed x => cases x <;> exact hk
      | _ => exact hk

end Refine.MoulinMajorityFull
