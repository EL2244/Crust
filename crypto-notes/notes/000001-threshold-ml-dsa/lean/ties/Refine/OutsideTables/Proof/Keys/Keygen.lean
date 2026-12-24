import Refine.OutsideTables.Proof.Keys.Write
import Refine.Frazil.Proof.Keygen
/-! # Key generation -/
noncomputable section
namespace Refine.OutsideTables.Proof.Keys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.key (Record Share Keygen Host)
open seed_engine.keys (Keys Terms)
open Refine.Frazil (GroupOn Read ShareOn Listed Seeded Serves Sized groupBytes deg heldBits)
open Refine.Frazil.Proof (group_decode_spec group_encode_on group_inj group_bytes_spec groupBytes_length)
open Refine.Frazil.Proof.Keys (full_slice)
open Refine.SeedEngine.Large (P)
open Refine.OutsideTables.Proof.Pairs (array_inj)
set_option linter.unusedSimpArgs false

theorem named_holds : Named := by
  refine fun W _ => ⟨fun sh => by simp [frazil.key.Share.points], fun p k kid fresh x e => ?_, fun H kid m hp hs => ?_⟩
  · unfold frazil.keygen.Keygen.named
    rw [e, bind_tc_ok]
    rcases x with ⟨K, o⟩ | a
    swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
    step with drawSalt_spec k kid fresh as ⟨s, s1, s2, s3, s4⟩
    simp only [seed_engine.name.Salt.impl.bytes, lift, bind_tc_ok]
    step as ⟨out, ho⟩
    rcases K.waiting with _ | ⟨a, plan⟩ <;> exact (spec_ok _).2 ⟨s, out, rfl, s1, Frazil.Keygen.Proof.setup_iff s2, s4, by simp [ho], s3⟩
  · intro Refuses
    unfold Refuses frazil.keygen.Host.named
    simp only [core.option.Option.take, uncurry_apply_pair]
    have ne : (m.len != H.terms.n) = true ↔ m.val.length ≠ H.terms.n.val := by simp [UScalar.eq_equiv]
    refine ⟨fun h => ?_, fun plan e2 hl => ⟨fun h => ?_, fun r id v r1 r2 r3 r4 r5 r6 hid e3 => ?_⟩⟩
    · cases e2 : H.plan with
      | none => simp
      | some plan =>
        dsimp only
        rw [if_pos (ne.2 (by simpa [e2] using h))]
        simp
    · simp only [e2]
      rw [if_neg (by rw [ne]; omega)]
      step with Frazil.Proof.all_on hp.toTabled as ⟨u, hu⟩
      step with Frazil.Keygen.Proof.salts_spec m as ⟨y, hy⟩
      rw [if_neg (by simpa using h)] at hy
      simp [hy, core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
    · have lr : r.salts.val.length = m.val.length := by simpa using congrArg List.length r6
      have all : ∀ x ∈ m.val, x.val.length = 64 := fun x hx => by
        obtain ⟨y, -, e⟩ := List.mem_map.1 (show x.val ∈ r.salts.val.map (·.val) by rw [r6]; exact List.mem_map_of_mem hx)
        rw [← e]; exact y.property
      have := hp.sizes
      have := usize_big
      have n25 : H.terms.n.val ≤ 25 := by rw [hs.1]; omega
      simp only [e2]
      rw [if_neg (by rw [ne]; omega)]
      step with Frazil.Proof.all_on hp.toTabled as ⟨u, hu⟩
      step with Frazil.Keygen.Proof.salts_spec m as ⟨y, hy⟩
      rw [if_pos all] at hy
      obtain ⟨salts, rfl, hy⟩ := hy
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have : (⟨kid, H.setup, u, 0#u32, alloc.vec.Vec.new U8, salts⟩ : seed_engine.name.Request) = r := by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r
        congr 1
        · exact r1.symm
        · exact r2.symm
        · exact UScalar.eq_of_val_eq (hu.trans r3.symm)
        · exact UScalar.eq_of_val_eq r4.symm
        · exact alloc.vec.Vec.ext _ _ r5.symm
        · exact alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => Std.Array.ext _ _) (hy.trans r6.symm))
      simp only [this, lift, bind_tc_ok]
      have room : 140 + r.body.val.length + 64 * r.salts.val.length ≤ Usize.max := by rw [r5, lr, List.length_nil]; omega
      step with nameRequest_spec r _ room as ⟨a, ha⟩
      have : a = id := array_inj (by rw [ha, hid]; rfl)
      rw [this, e3, bind_tc_ok]
      step with encodeRequest_spec r room as ⟨w, hw⟩
      refine spec_bind (strings_spec ..) fun out ho => (spec_ok _).2 ⟨⟨out, rfl, ?_⟩, rfl⟩
      rw [ho, owned, List.map_replicate, hw]
theorem stand_in_spec (W : Words64) (p t) (tie : Digest) (h : Valid t) : key.stand_in p t tie ⦃ r => bytes r.val = standIn p t (bytes tie.val) ⦄ := by
  unfold key.stand_in
  step with encode_spec W as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with encodeTerms_spec t h as ⟨v, hv⟩
  refine spec_mono (digest_spec _ _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  rw [hr, standIn, ← ha, ← hv]; simp [joined, parts, Array.make]
/-- The test that finish makes first. -/
theorem finish_eq [Ext] (W : Words64) (K : Keygen) (k x) (hk : Fit k) (hx : FitPairs x) (b : Slice U8) (fresh) : Keygen.finish K k x b fresh =
    if bytes K.stored.val.val ≠ storesOf k x then ok (.Err .Order) else frazil.keygen.Keygen.finish K.inner k b fresh >>= fun r => match r with
      | .Ok base => Share.of base k x fresh
      | .Err e => ok (.Err e) := by
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (stores_spec W k x hk hx)
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (same_spec K.stored.val.to_slice a.to_slice)
  unfold Keygen.finish
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice, ea, ec]
  rw [to_slice_val, to_slice_val, ← bytes_inj, ha] at hc
  by_cases d : c = true
  · rw [if_pos d, if_neg fun e => e (hc.1 d)]
    congr 1; funext r; cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
  · rw [if_neg d, if_pos (mt hc.2 d)]
theorem generates_holds [X : Ext] : Generates := by
  refine fun aes A k x hk hx => ⟨fun fresh => ?_, fun K b => ⟨rfl, ?_, fun fresh => ?_⟩⟩
  · have W := A.words
    unfold Keygen.new
    rw [array_ne, bind_tc_ok]
    by_cases c : k.terms.holders = x.helpers
    swap; · simp [c]
    by_cases d : k.me = x.me
    swap; · simp [c, d]
    rw [if_neg (by simp [c, d]), if_neg (by simp [c]), if_neg (by simp [d])]
    intro kid y hkid e
    step with Pairs.own_tie_spec as ⟨t, ht⟩
    step with stand_in_spec W _ _ t hk.valid as ⟨a, ha⟩
    rw [array_inj (ha.trans (ht ▸ hkid.symm)), e, bind_tc_ok]
    rcases y with ⟨K, out⟩ | a
    swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
    step with stores_spec W k x hk hx as ⟨s, hs⟩
    simp only [zeroize.Zeroizing.new, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · unfold Keygen.step
    cases frazil.keygen.Keygen.step K.inner k b <;> rfl
  · rw [finish_eq A.words K k x hk hx]
    split_ifs
    · rfl
    intro y e
    rw [e, bind_tc_ok]
    rcases y with base | a
    exacts [of_spec A base k x fresh hk hx, rfl]
theorem hosts_holds [X : Ext] : Hosts := by
  refine fun W => ⟨fun p t setup tie => ?_, fun H => ⟨fun m => ?_, fun y e => ?_⟩⟩
  · obtain ⟨b, eb, hb⟩ := spec_imp_exists (OutsideTables.Proof.valid_spec W p)
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (OutsideTables.Proof.profile_fits_spec W p t)
    unfold Host.new
    rw [eb, bind_tc_ok, ec, bind_tc_ok]
    by_cases a : Row p ∧ Serves t p.inner
    swap
    · rw [if_neg a]
      split_ifs with h1 h2
      exacts [absurd ⟨hb.1 h1, hc.1 h2⟩ a, rfl, rfl]
    rw [if_pos a, if_pos (hb.2 a.1), if_pos (hc.2 a.2)]
    intro y e
    have V := Frazil.Keygen.Proof.valid_on a.1.base.1.toTabled a.2
    rw [e, bind_tc_ok]
    rcases y with H | a
    swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with stand_in_spec W p t tie V as ⟨a, ha⟩
    exact ⟨a, rfl, ha⟩
  · unfold Host.round
    simp only [core.option.Option.take, uncurry_apply_pair]
    rcases H.kid with _ | kid <;> dsimp only
    · cases frazil.keygen.Host.round H.inner m <;> rfl
    · cases frazil.keygen.Host.named H.inner kid m <;> rfl
  · unfold Host.record
    rw [e, bind_tc_ok]
    rcases y with _ | g
    · rfl
    intro hg
    dsimp only
    step with group_encode_on W _ (hg.mono hg.row.toTabled) as ⟨v, hv, _⟩
    rw [← hv, ← deref_val]
    exact claim_spec W _ _ _

end Refine.OutsideTables.Proof.Keys
