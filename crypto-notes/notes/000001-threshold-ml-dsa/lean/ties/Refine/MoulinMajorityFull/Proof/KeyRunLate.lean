import Refine.MoulinMajorityFull.Proof.KeyOpenRunMain
import Refine.MoulinMajorityFull.Proof.KeyRunSplit
import Refine.MoulinMajorityFull.Proof.KeyRunStoring
open Common _root_.Rust Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem hidden_pack (t : MoulinMajority.Task G) (i : Party G) (keep : OutputShares) (wide : List I128) (s1 mb : List field.Fp) (mq : List field.Fq)
    (hs1 : s1.length = 1280) (vs1 : ∀ k < 1280, valAt fpOf s1 k = (keep .key k).1)
    (vmb : ∀ k < 21, valAt fpOf mb k = (keep .tieMask k).1) (vmq : ∀ k < 1301, valAt fqOf mq k = (keep .tieMask k).2)
    (hwd : ∀ k < 1301, keep .wideMask k = ((movedWideAt wide k : Fp), (movedWideAt wide k : Fq))) :
    Bits.wrote 44 ((List.range 1301).map fun k =>
        (movedP (weightIn t.dealers.toFinset i).1 s1 mb wide k + (keep .pad k).1).val) ++
      Bits.wrote 23 ((List.range 1301).map fun k =>
        (movedQ (weightIn t.dealers.toFinset i).2 mq wide k + (keep .pad k).2).val) =
      MoulinMajority.pack [(false, 1301), (true, 1301)] ((sent24 t i).body keep).sum := by
  rw [Check.pack_pq, Bits.pack_one false, Bits.pack_one true]
  refine congrArg₂ (· ++ ·) (congrArg₂ Bits.wrote rfl ?_) (congrArg₂ Bits.wrote rfl ?_)
  · unfold Bits.wordsOf
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < 1301 := List.mem_range.1 hk
    simp only [Bool.false_eq_true, if_false]
    congr 1
    simp only [sent24, MoulinMajority.cut, hk', if_true, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
      Prod.fst_mul, Prod.fst_sub, one_mul, movedValues, cat, movedP, hs1]
    rw [hwd k hk']
    by_cases h1 : k < 1280
    · simp only [h1, if_true, vs1 k h1]
    · simp only [h1, if_false, vmb (k - 1280) (by omega)]
  · unfold Bits.wordsOf
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < 1301 := List.mem_range.1 hk
    simp only [if_true]
    congr 1
    simp only [sent24, MoulinMajority.cut, hk', if_true, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add,
      Prod.snd_mul, Prod.snd_sub, movedValues, movedQ, vmq k hk']
    rw [hwd k hk']
    ring

structure KeyLateReady (ρ : ℕ) (x : link.Link) (H : Here G) (keep : OutputShares) (made : key.Made)
    (wide : secret.Secret (alloc.vec.Vec I128)) : Prop where
  (rel : LinkRel .committed x H)
  (passed : x.passed.bv = LinkMath.bitOf true key.CHECKED.val)
  (bare : link.line.Line.bare x.line = false)
  (keyRow : (bytes x.keys.val.val).length = 64 * (allParties H.l.task).length)
  (at23 : KeygenAt H ρ 23)
  (made : MadeIs made keep)
  (om : MoulinMajority.cut (12, 0) (keep .seedCoin) = keep .seedCoin)
  (sid : H.l.sid = List.ofFn (H.reply 1).sid)
  (wideLen : wide.val.length = 1301)
  (wideOk : WideOk wide.val)
  (wide : ∀ k < 1301, keep .wideMask k = ((movedWideAt wide.val k : Fp), (movedWideAt wide.val k : Fq)))
  (padP : PadsBy fpLaws x 1301 fun k => (keep .pad k).1)
  (padQ : PadsBy fqLaws x 1301 fun k => (keep .pad k).2)
  (weightP : quorum.Quorum.weight field.Fp.Insts.Moulin_majority_fullFieldScalar x.quorum.val .Dealers x.place ⦃ r =>
    FpOk r ∧ fpOf r = (weightIn H.l.task.dealers.toFinset H.l.party).1 ⦄)
  (weightQ : quorum.Quorum.weight field.Fq.Insts.Moulin_majority_fullFieldScalar x.quorum.val .Dealers x.place ⦃ r =>
    FqOk r ∧ fqOf r = (weightIn H.l.task.dealers.toFinset H.l.party).2 ⦄)

theorem keyed_late_meets (hok : G.Ok) (hw : System.Platform.numBits = 64) {ρ : ℕ} (d : Duty G) (keep : OutputShares)
    {x : link.Link} {H : Here G} (made : key.Made) (wide : secret.Secret (alloc.vec.Vec I128))
    (hL : KeyLateReady ρ x H keep made wide) (roster : key_share.Committee) (hsf : StoreFacts d roster x H) :
    Meets X.toTables (·.line) endKind (key.keyed_late x made wide roster) ((keyLateRun X.K d (.done keep)).run H) x.line
      (fun r _ v => ∃ b, r = .Ok b ∧ v.1 = .done (bytes b.val)) := by
  obtain ⟨hx, hled, hbare, hkrow, hK, hm, hom, hrid, hwl, hwok, hwd, hpp, hpq, hwp, hwq⟩ := hL
  simp only [keyLateRun, StateT.run_bind, StateT.run_get, pure_bind]
  rw [show keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0 = _ from keygen_eq H.l.task H.l.party (H.reply 1).sid 0 0]
  unfold late
  rw [lateP_bind, StateT.run_bind]
  unfold key.keyed_late
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine Check.meets_step Fips.len_l_spec fun i hi => ?_
  refine Check.meets_step (vec_index_to made.tied i (by rw [hm.tiedLen, hi]; norm_num)) fun s hs => ?_
  have hsl : s.val.length = 1280 := by rw [hs, List.length_take, hm.tiedLen, hi]; norm_num
  have hmbd : (alloc.vec.Vec.deref made.mb).val = made.mb.val := by simp [alloc.vec.Vec.deref]
  have hmqd : (alloc.vec.Vec.deref made.mq).val = made.mq.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨e, he, hev⟩ := spec_imp_exists (hidden_spec x s (alloc.vec.Vec.deref made.mb) (alloc.vec.Vec.deref made.mq) wide
    _ _ _ _ hwp hwq (by rw [hsl, hmbd, hm.mbLen]) (by rw [hmqd, hm.mqLen]) hwl
    (fun a ha => hm.tiedOk a (List.mem_of_mem_take (hs ▸ ha))) (by rw [hmbd]; exact hm.mbOk) (by rw [hmqd]; exact hm.mqOk)
    hwok hpp hpq)
  rw [he, bind_tc_ok]
  have hpk : bytes e.val = MoulinMajority.pack [(false, 1301), (true, 1301)] ((sent24 H.l.task H.l.party).body keep).sum := by
    rw [hev, hmbd, hmqd]
    refine hidden_pack H.l.task H.l.party keep wide.val s.val made.mb.val made.mq.val hsl (fun k hk => ?_) hm.mb hm.mq hwd
    have hk' : k < made.tied.val.length := by rw [hm.tiedLen]; omega
    have e1 := hm.tied k (by omega)
    rw [if_pos (by omega)] at e1
    rw [← e1, hs]
    simp only [valAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, if_pos (show k < i.val by omega)]
  have htt : H.l.task.attempts = 0 := by rw [hK.task]; rfl
  have hentry : ∀ fs, moved.summed (Array.make 2#usize [1301#usize, 1301#usize]) = ok fs →
      LinkRoundK .committed fs (vecOne e) H ((sent24 H.l.task H.l.party).body keep) ∅ false false .other := fun fs hfs => by
    obtain ⟨y, hy, c, hc1, -, hc2⟩ := spec_imp_exists (summed_spec (G := G) 1301#usize 1301#usize)
    rw [hfs] at hy
    obtain rfl : fs = y := by simpa using hy
    exact sumRound_gen hok hK.ok hK.np hK.small hK.attempts htt H.l.task.partyList [(false, 1301), (true, 1301)]
      (by simp [Form.size, width]) (by rw [hK.task, hK.count]; exact make_round24 ρ) hc1
      (fun kept => by simpa using hc2 H.l.task H.l.n kept) (by simp) (fun _ => hpk) (trade_sums hK hfs)
  have hok' := meets_line (P := fun l => link.line.Line.bare l = false)
    (open_key_meets hok hw d keep hx hK hom hrid made hm e hentry)
    (fun v l' he => exec_not_bare_of X.toTables he hbare)
  unfold late at hok'
  rw [LawfulMonad.bind_assoc]
  refine meets_bind_pair hok' ?_ ?_
  · rintro t x' ⟨lv, H'⟩ ⟨⟨hx', hK', hse', hte', hri', hps', hke', hv⟩, hb'⟩
    rcases lv with p | m
    swap
    · exact absurd hv id
    obtain ⟨pk, mv, rfl, hop⟩ := hv
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hs' : StoreFacts d roster x' H' :=
      ⟨hsf.committee, hsf.fits, by rw [hse']; exact hsf.point, hsf.origin, hsf.gap, by rw [hse']; exact hsf.count⟩
    have hst := keyed_store_meets hok hw d keep hx' hK' (by rw [hps', hled]) hb' made hm hop roster hs'
      (by rw [hke', hte']; exact hkrow)
    rw [hte'] at hst
    exact hst
  · intro t L1 h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, ?_, ?_⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · cases e with
      | Failed x => cases x <;> exact hk
      | _ => exact hk

end Refine.MoulinMajorityFull
