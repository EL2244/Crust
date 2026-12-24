import Refine.MoulinMajorityFull.Proof.FipsKey
import Refine.MoulinMajorityFull.Proof.KeyOpenRunEntry
import Refine.MoulinMajorityFull.Proof.KeyOpenRunSpread
import Refine.MoulinMajorityFull.Proof.KeyOpenRunSteps
import Refine.MoulinMajorityFull.Proof.KeyOpenRunTList
import Refine.MoulinMajorityFull.Proof.KeyOpenTests
import Refine.MoulinMajorityFull.Proof.KeyOpenTz
import Refine.MoulinMajorityFull.Proof.MovedT26
open Common Moulin MoulinMajority MoulinMajority.Check
open _root_.Rust moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem tabP_valAt {l : List field.Fp} {n : ℕ} {f : ℕ → Fp} (h : Check.Tab Check.IsP l n f) : ∀ i < n, valAt fpOf l i = f i := by
  intro i hi
  have hi' : i < l.length := by rw [h.1]; exact hi
  simp only [valAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
    Option.getD_some]
  exact (h.2 i hi').2
omit X in
theorem tabQ_valAt {l : List field.Fq} {n : ℕ} {f : ℕ → Fq} (h : Check.Tab Check.IsQ l n f) :
    ∀ i < n, valAt fqOf l i = f i := by
  intro i hi
  have hi' : i < l.length := by rw [h.1]; exact hi
  simp only [valAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
    Option.getD_some]
  exact (h.2 i hi').2
omit X in
theorem tabP_good {l : List field.Fp} {n : ℕ} {f : ℕ → Fp} (h : Check.Tab Check.IsP l n f) : ∀ a ∈ l, FpOk a := by
  intro a ha; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha; exact (h.2 k hk).1
omit X in
theorem tabQ_good {l : List field.Fq} {n : ℕ} {f : ℕ → Fq} (h : Check.Tab Check.IsQ l n f) : ∀ a ∈ l, FqOk a := by
  intro a ha; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha; exact (h.2 k hk).1

omit X in
theorem below_of {t : List U32} {T : Vec 6 Fq} (hl : t.length = 1536) (hg : ∀ a ∈ t, FqOk a)
    (hv : ∀ i (hi : i < 1536), valAt fqOf t i = T ⟨i, by omega⟩) : Rust.Below q t T := by
  unfold Rust.Below nats
  apply List.ext_getElem
  · rw [List.length_map, List.length_ofFn, hl]
  · intro i h1 h2
    have hi : i < 1536 := by rw [List.length_map, hl] at h1; exact h1
    have hi' : i < t.length := by omega
    have e := hv i hi
    simp only [valAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
      Option.getD_some, fqOf] at e
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt (hg _ (List.getElem_mem hi'))]

theorem open_tz_meets (hok : G.Ok) (hw : System.Platform.numBits = 64) {ρ : ℕ} (d : Duty G) (keep : OutputShares)
    {x : link.Link} {H0 H : Here G} (hx : LinkRel .committed x H) (hK : KeygenAt H ρ 25) (hse : H.l.party = H0.l.party)
    (hte : H.l.task = H0.l.task) (hri : H.l.sid = H0.l.sid) (made : key.Made) (hm : MadeIs made keep) (r : Broadcast G)
    (mv : moved.Moved) (hdq : mv.dq.val.length = 1280) (gdq : ∀ a ∈ mv.dq.val, FqOk a)
    (vdq : ∀ i < 1280, valAt fqOf mv.dq.val i = narrowQ (r.sum i).1)
    (tdb : Check.Tab Check.IsP mv.db.val 21 fun l => (r.sum (1280 + l)).1)
    (tdw : Check.Tab Check.IsQ mv.dw.val 1301 fun k => (r.sum k).2) (ω : Omega) (g : Weights)
    (w : alloc.vec.Vec (Array I16 1280#usize)) (hwl : w.val.length = 21)
    (hwg : ∀ l (hl : l < 21) i (hi : i < 1280), weightAt w l i = ((g ⟨l, hl⟩ ⟨i, hi⟩).val : ℤ) - 128)
    (m : fips.Matrix) (hmx : MatrixIs m (rhoOf ω) (X.ora (.a (rhoOf ω)))) :
    Meets X.toTables (·.line) endKind (key.open_tz Moulin_majority_fullOpenOpener x (some made) mv w m)
      ((lateP (partyRole X.K) keep (serve d keep) (keygenTz H0.l.task H0.l.party 0 0 r ω (X.ora (.a (rhoOf ω))) g)).run H) x.line
      (fun r' x' v => LinkRel .committed x' v.2 ∧ KeygenAt v.2 ρ 27 ∧ v.2.l.party = H0.l.party ∧ v.2.l.task = H0.l.task ∧
        v.2.l.sid = H0.l.sid ∧ x'.passed.bv = x.passed.bv ||| LinkMath.bitOf true key.LISTS.val |||
          LinkMath.bitOf true key.RANGE.val ||| LinkMath.bitOf true key.TIES.val ∧ x'.keys = x.keys ∧ match v.1 with
        | .done p => ∃ pk mv', r' = .Ok (pk, mv') ∧ OpenedKey pk mv' p.1 p.2 keep
        | .last _ => False) := by
  unfold key.open_tz
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have htd : (alloc.vec.Vec.deref made.tied).val = made.tied.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨tzp, htz1, htz2⟩ := spec_imp_exists (tz_points_spec hmx (alloc.vec.Vec.deref made.tied)
    (by rw [htd]; exact hm.tiedLen) (by rw [htd]; exact hm.tiedOk) keep
    (fun k hk => by have e := hm.tied k (by omega); rw [if_pos hk] at e; rw [htd]; exact e.symm)
    (fun c' hc' => by have e := hm.tied (2816 + c') (by omega); rw [if_neg (by omega)] at e; rw [htd]
                      simpa using e.symm))
  rw [htz1, bind_tc_ok]
  obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists Fips.len_k_spec
  rw [hi1]
  have hi1e : i1 = 1536#usize := by scalar_tac
  subst hi1e
  show Meets _ _ _ (Bind.bind _ _) _ _ _
  simp only [bind_tc_ok]
  unfold keygenTz
  rw [spread_eq, flow_bind_assoc, lateP_bind, StateT.run_bind]
  show Meets _ _ _ (Bind.bind _ _) _ _ _
  refine meets_bind_pair (spread_party hok hw d keep hx hK hse hte hri tzp htz2) ?_ ?_
  · rintro t4 x4 ⟨lv4, H4⟩ ⟨hx4, hK4, hse4, hte4, hri4, hps4, hke4, hv4⟩
    rcases lv4 with own | m4
    swap
    · exact absurd hv4 id
    obtain ⟨sy, rfl, hcnt, hgood, hvals⟩ := hv4
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨e27, he27, hpk27⟩ := spec_imp_exists (said_pack H0.l.task hm sy hgood hvals g w hwl hwg)
    rw [he27, bind_tc_ok]
    simp only [show Moulin_majority_fullPrepRunning.quorum x4 = ok x4.quorum from rfl, bind_tc_ok,
      show alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global x4.quorum = ok x4.quorum.val from rfl]
    have hcr : QuorumIs x4.quorum.val H4.l.task := hx4.1.group
    have hf1 : H4.l.task.f + 1 ≤ Usize.max := by have := hK4.small; simp only [Small, List.length_append] at this; omega
    obtain ⟨fs27, hfs27, c27, hc27a, hc27b⟩ := spec_imp_exists (t_fields_spec hcr hf1 hK4.zero)
    rw [hfs27, bind_tc_ok]
    simp only [Aeneas.Std.lift, bind_tc_ok]
    show Meets _ _ _ _ ((lateP (partyRole X.K) keep (serve d keep) (PartySteps.send _ _)).run H4) _ _
    have hF27 : LinkRoundK .committed fs27 (vecOne e27) H4
        { entry := fun _ => if H0.l.party ∈ H0.l.task.parties then cat (ceilDiv 1536 (H0.l.task.f + 1), ceilDiv 0 (H0.l.task.f + 1)) (own 0)
            (moreT g keep) else 0 } H0.l.task.parties (decide (H0.l.party ∈ H0.l.task.parties)) false .other := by
      refine ⟨?_, trade_t hok hK4 hcr hfs27⟩
      have := round27_ok hok hK4 hcr hfs27 (own := own 0) (more := moreT g) (by rw [hte4]; exact hpk27) (moreT_cut g keep)
      rw [hse4, hte4] at this
      exact this
    have hL := landsLate_party hok hx4 hK4 (by norm_num) (by norm_num)
      { body := fun o => { entry := fun _ =>
          if H0.l.party ∈ H0.l.task.parties then cat (ceilDiv 1536 (H0.l.task.f + 1), ceilDiv 0 (H0.l.task.f + 1)) (own 0) (moreT g o) else 0 },
        echo := H0.l.task.parties, lists := decide (H0.l.party ∈ H0.l.task.parties) } hF27
    unfold vecOne at hL
    refine meets_round_late_pair hL ?_ ?_
    · rintro ld5 x5 r5 l5 H5 ⟨hx5, hK5, hse5, hte5, hri5, hpa5, hps5, hke5, -, y5, H5', hO5, hf5, hla5, hr5, hl5⟩
      have hfr27 : ∀ c ∈ fs27.val, c.from = quorum.Side.Old := by
        have h := t_fields_from hcr hf1; rw [hfs27] at h; exact (spec_ok _).1 h
      obtain ⟨tz, x6, bits, bf, y2, yf, yq, qf, hoa, hb1, hb2, hb3, hx6, hl6, hps6, hke6, hcase⟩ :=
        t_list_reads hok hw hK4 hx5 hte5 hO5 hf5 hfr27 sy hcnt
      rw [hte4, ← hl5] at hcase
      simp only [bind_tc_ok, hoa]
      show Meets _ _ _ (Bind.bind _ _) _ _ _
      simp only [hb1, hb2, hb3, bind_tc_ok]
      show Meets _ _ _ (Bind.bind _ _) _ _ _
      cases hfit : fit G.point H0.l.task.parties H0.l.task.f l5 with
      | none =>
        rw [hfit] at hcase
        simp only [PartySteps.bind, Function.comp_apply, fitted, hfit, Option.elim]
        show Meets _ _ _ _ ((lateP (partyRole X.K) keep (serve d keep) PartySteps.fail).run H5) _ _
        obtain ⟨x7, hn7, -, hl7, hpx7, hkx7⟩ := link_noted hx6 key.LISTS (by simp [key.LISTS]) (.Err (.Failed .OpenedDegree))
        refine meets_halt (t := .Err (.Failed .OpenedDegree)) (L' := x7) ?_ (hl7.trans hl6) rfl
        simp [hcase, hn7, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | some c =>
        rw [hfit] at hcase
        obtain ⟨⟨v, rfl, htz⟩, rfl, rfl, rfl, tb, ty, tq⟩ := hcase
        simp only [PartySteps.bind, Function.comp_apply, fitted, hfit, Option.elim]
        refine Check.meets_step (listed_spec _ _) ?_
        rintro _ rfl
        obtain ⟨x7, hn7, hx7, hl7, hpx7, hkx7⟩ := link_noted hx6 key.LISTS (by simp [key.LISTS]) (.Ok ())
        simp only [Bool.and_self, if_true, hn7, bind_tc_ok]
        show Meets _ _ _ (Bind.bind _ _) _ _ _
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        set Tz : Vals := cut (1536, 0) fun k => c (k % (H0.l.task.f + 1)) (k / (H0.l.task.f + 1)) with hTz
        set Y : Vals := skip (ceilDiv 1536 (H0.l.task.f + 1), ceilDiv 0 (H0.l.task.f + 1)) (c 0) with hY
        have tbY : Check.Tab Check.IsP (alloc.vec.Vec.deref bits).val 2 fun k => (Y k).1 := by
          rw [Check.deref_val]; exact tb.congr fun k _ => by simp [hY, skip]
        have tzT : Check.Tab Check.IsP (alloc.vec.Vec.deref v).val 1536 fun k => (Tz k).1 := by
          rw [Check.deref_val]; exact htz.congr fun k hk => by simp [hTz, cut, hk]
        have hgb : ∀ a ∈ (alloc.vec.Vec.deref bits).val, FpOk a := fun a ha => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha; exact (tbY.2 k hk).1
        refine Check.meets_step (t27_spec (alloc.vec.Vec.deref bits) (alloc.vec.Vec.deref v) hgb) ?_
        rintro _ rfl
        have hiff := t27_iff _ _ Y Tz tbY tzT
        show Meets _ _ _ _ ((lateP (partyRole X.K) keep (serve d keep) (require _ >>= _)).run H5) _ _
        by_cases hp : (Y 0).1 = 1 ∧ (Y 1).1 = 1 ∧ ∀ c' : ℕ, c' < 1536 → (Tz c').1.val < 2 ^ 20 * q
        · rw [if_pos (hiff.2 hp)]
          obtain ⟨x8, hn8, hx8, hl8, hpx8, hkx8⟩ := link_noted hx7 key.RANGE (by simp [key.RANGE]) (.Ok ())
          simp only [hn8, bind_tc_ok]
          show Meets _ _ _ (Bind.bind _ _) _ _ _
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          simp only [require]
          rw [if_pos hp]
          have ty' : Check.Tab Check.IsP (alloc.vec.Vec.deref y2).val 21 fun k => (Y (2 + k)).1 := by
            rw [Check.deref_val]; exact ty.congr fun k _ => by simp [hY, skip, Nat.add_assoc]
          have tq' : Check.Tab Check.IsQ (alloc.vec.Vec.deref yq).val 21 fun k => (Y k).2 := by
            rw [Check.deref_val]; exact tq.congr fun k _ => by simp [hY, skip, ceilDiv, Nat.div_eq_of_lt (Nat.lt_succ_self _)]
          refine Check.meets_step (Moved.test_spec mv w (alloc.vec.Vec.deref y2) (alloc.vec.Vec.deref yq) hwl hdq
            (by rw [tdw.1]) (by rw [tdb.1]) (by rw [ty'.1]) (by rw [tq'.1]) gdq (tabQ_good tdw) (tabP_good tdb)
            (tabP_good ty') (tabQ_good tq')) ?_
          rintro _ rfl
          have hiff26 := t26_iff mv w (alloc.vec.Vec.deref y2) (alloc.vec.Vec.deref yq) g r.sum Y hwg vdq
            (tabP_valAt tdb) (tabQ_valAt tdw) (tabP_valAt ty') (tabQ_valAt tq')
          by_cases hp26 : ∀ l : Fin 21, ((((Y (2 + l)).1 - (r.sum (1280 + l)).1).valMinAbs - weigh g (fun i => (r.sum i).1.valMinAbs) l : ℤ) : Fq) = (Y l).2 + (rowsOn g r.sum l).2
          · rw [if_pos (hiff26.2 hp26)]
            obtain ⟨x9, hn9, hx9, hl9, hpx9, hkx9⟩ := link_noted hx8 key.TIES (by simp [key.TIES]) (.Ok ())
            simp only [hn9, bind_tc_ok]
            show Meets _ _ _ (Bind.bind _ _) _ _ _
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
            rw [if_pos hp26]
            obtain ⟨tq1, htq1, htq2⟩ := spec_imp_exists (reduced_spec (alloc.vec.Vec.deref v) (tabP_good tzT))
            rw [htq1, bind_tc_ok]
            have hvl : (alloc.vec.Vec.deref v).val.length = 1536 := tzT.1
            have hbel : Rust.Below q tq1.val (Proof.reduced fun c => (Tz c).1) := below_of (by rw [htq2.1, hvl]) htq2.2.1
              (fun i hi => by rw [htq2.2.2 i (by rw [hvl]; exact hi), tabP_valAt tzT i hi]; rfl)
            obtain ⟨pk, hpk1, hpk2⟩ := spec_imp_exists (Fips.new_spec hmx hbel)
            rw [hpk1, bind_tc_ok]
            refine meets_pure rfl (hl9.trans (hl8.trans (hl7.trans hl6))) ⟨hx9, hK5, hse5.trans hse4, hte5.trans hte4,
              hri5.trans hri4, by rw [hpx9, hpx8, hpx7, hps6, hps5, hps4]; rfl,
              by rw [hkx9, hkx8, hkx7, hke6, hke5, hke4], pk, mv, rfl, hpk2, hdq, by rw [tdw.1]; norm_num,
              gdq, tabQ_good tdw, fun k hk => ?_,
              fun k hk => by simp [cut, show k < 2944 from hk]⟩
            simp only [cut, if_neg (show ¬ (k < 2944 → False) from fun h => h (by omega)), hk, if_true]
            rw [vdq k hk, tabQ_valAt tdw k (by omega), narrowQ]
            done
          · rw [if_neg (fun h => hp26 (hiff26.1 h))]
            obtain ⟨x9, hn9, -, hl9, hpx9, hkx9⟩ := link_noted hx8 key.TIES (by simp [key.TIES]) (.Err (.Failed .SharesModQ))
            rw [if_neg hp26]
            show Meets _ _ _ _ ((lateP (partyRole X.K) keep (serve d keep) PartySteps.fail).run H5) _ _
            refine meets_halt (t := .Err (.Failed .SharesModQ)) (L' := x9) ?_ (hl9.trans (hl8.trans (hl7.trans hl6))) rfl
            simp [hn9, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · rw [if_neg (fun h => hp (hiff.1 h))]
          obtain ⟨x8, hn8, -, hl8, hpx8, hkx8⟩ := link_noted hx7 key.RANGE (by simp [key.RANGE]) (.Err (.Failed .KeySize))
          simp only [require, show ¬ (((Tz, Y).2 0).1 = 1 ∧ ((Tz, Y).2 1).1 = 1 ∧ ∀ c : ℕ, c < 1536 → ZMod.val ((Tz, Y).1 c).1 < 2 ^ 20 * q) from hp, if_false]
          show Meets _ _ _ _ ((lateP (partyRole X.K) keep (serve d keep) PartySteps.fail).run H5) _ _
          refine meets_halt (t := .Err (.Failed .KeySize)) (L' := x8) ?_ (hl8.trans (hl7.trans hl6)) rfl
          simp [hn8, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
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
