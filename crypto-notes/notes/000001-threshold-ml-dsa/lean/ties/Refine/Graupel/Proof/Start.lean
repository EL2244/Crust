import Refine.Graupel.Proof.Approve
import Refine.Graupel.Proof.Signer
import Refine.Graupel.Proof.Session
import Refine.Graupel.Proof.Shares
import Refine.Graupel.Proof.Pick
import Refine.Graupel.Proof.Calls
/-! # B1: a party starts a batch -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (s : State C.E) (r : ℕ)

theorem step_start (hs : s.secrets = C.p) (h : s.run r = .idle) (t : Task) (seed : Seed) :
    C.step s r (.start t) seed = if C.p.id ∈ t.signers ∧ C.p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < C.p.N then
      let tid := C.F.hash (.task C.p.handle t)
      let o := C.F.prf (C.p.keys C.p.id) (.coins C.p.id seed .coinOpener ⟨tid, 0, 0⟩)
      (.coinCommitment (C.O (.coinCommit tid C.p.id o)).1,
        s.put r (.coinCommitted t seed tid o (C.O (.coinCommit tid C.p.id o)).1))
    else (.refused, s) := by
  obtain ⟨p, run, batch⟩ := s
  cases hs
  dsimp only at h
  simp only [Setting.step, _root_.Graupel.step, h]
  split
  · simp only [value_bind, value_seed, value_pure, value_hash]; rfl
  · rfl

theorem coin_word (h : _) : bytes (Array.to_slice (Array.make 4#usize [99#u8, 111#u8, 105#u8, 110#u8] h)).val =
    ascii (useName .coinOpener) := by
  simp [ascii, useName, bytes, byte, Array.make]

theorem group_id_spec (g : key.GroupKey) (hg : C.HoldsGroup g) :
    @key.GroupKey.id C.X g ⦃ d => dig d = C.p.handle ⦄ := by
  unfold key.GroupKey.id
  step with (keys).1 g as ⟨y, hy⟩
  exact hg.2.2.2 _ (by simpa using hy)

theorem held_eq {N : Usize} (a : Str N) : key.held N a.to_slice = .ok ⟨a⟩ := by
  have h : key.held N a.to_slice ⦃ z => z = ⟨a⟩ ⦄ := by
    unfold key.held
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Array.to_slice_mut, lift, bind_tc_ok]
    step as ⟨s, hs⟩
    rw [hs]; congr 1
    exact Aeneas.Std.Array.ext _ _ (by rw [Array.from_slice_val _ _ (by simp)]; simp)
  obtain ⟨z, e, rfl⟩ := spec_imp_exists h
  exact e
theorem starts' (hs : s.secrets = C.p) : C.Starts s r := by
  intro k x seed hk hrun
  obtain ⟨hg, hi, hsh, hpl, hpk, hck, hfile⟩ := hk
  refine ⟨fun t hx => ?_, fun hx => ?_⟩
  · rw [step_start C s r hs hrun]
    unfold party.start
    step with task_decode_spec C k.group x hg as ⟨y, hy⟩
    rcases y with y | e
    · obtain ⟨t', hx', hyt, hN, hid⟩ := hy
      obtain rfl : t' = t := taskBytes_inj (hx'.symm.trans hx)
      have hl := hyt.length
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with place_of_spec (alloc.vec.Vec.deref y.signers) k.party t'.signers C.p.id
        (by rw [Rust.deref_val]; exact hyt.2.1) hi as ⟨pl, hpl'⟩
      by_cases hin : C.p.id ∈ t'.signers
      · have hne : pl ≠ alloc.vec.Vec.len y.signers := by
          intro e; have := place_lt hin; simp only [hin, if_true] at hpl'; scalar_tac
        simp only [hne, if_false]
        step with group_id_spec C k.group hg as ⟨kid, hkid⟩
        step with decode_spec C k.group.public_key hg.2.2.1 as ⟨pk, hpk'⟩
        have hS : bytes (alloc.vec.Vec.deref y.signers).val = numbers t'.signers := by rw [Rust.deref_val]; exact hyt.2.1
        have hplace : pl.val = #{j ∈ t'.signers | j < C.p.id} := by simp only [hin, if_true] at hpl'; exact hpl'
        simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
        have h1 : Limbs 15360 (alloc.vec.Vec.deref k.share.val).val (coefficient C.p.share) := by
          rw [Rust.deref_val]; exact hsh
        have h2 : (alloc.vec.Vec.deref k.pair_keys.val).length = 32 * C.p.N := by
          simp only [Slice.length, Rust.deref_val, hpl]
        have h3 : ∀ j : Party, j.val < C.p.N → j ≠ C.p.id →
            Are (((alloc.vec.Vec.deref k.pair_keys.val).val.drop (32 * j)).take 32) (C.p.keys j) := by
          rw [Rust.deref_val]; exact hpk
        step with weighted_new_spec C _ _ k.party t'.signers h1 hS hi hin as ⟨w, hw⟩
        step with pads_new_spec C _ _ pl t'.signers h2 hN h3 hS hplace as ⟨pd, hpd⟩
        simp only [full_index, lift, held_eq, bind_tc_ok]
        have hkfile : (if k.mark = true then do
            let v3 ← key.KeyShare.report k
            @session.key_file_form C.X v3.deref
          else Result.ok (alloc.vec.Vec.new U8) : Result (alloc.vec.Vec U8)) ⦃ v => bytes v.val = C.file ⦄ := by
          rw [hfile]
          split
          · simp only [key.KeyShare.report]
            step with Keys.report_spec as ⟨r', hr'⟩
            have hl : r'.deref.length ≤ 2 ^ 24 := by
              rw [Slice.length, Rust.deref_val, ← bytes_length, hr']; simp [groupBytes]
            step with key_file_form_spec C C.R C.reports r'.deref hl as ⟨f, hf⟩
            rw [hf, Rust.deref_val, hr']; rfl
          · simp [alloc.vec.Vec.new]
        step with hkfile as ⟨v2, hv2⟩
        have hcond : C.p.id ∈ t'.signers ∧ C.p.T ≤ #t'.signers ∧ ∀ j ∈ t'.signers, j.val < C.p.N := ⟨hin, hyt.2.2, hN⟩
        simp only [if_pos hcond]
        step with check_table_spec as ⟨rt, hrt⟩
        by_cases htb : C.table.hash = k.group.table
        · simp only [htb, if_true] at hrt; subst hrt
          simp only [bind_tc_ok]
          have hsig : C.HoldsSigner (party.Signer.mk y kid pl k.party pk k.group.table w pd ⟨k.coin_key.val⟩ ⟨seed⟩ v2)
              t' (fixed 48 seed.val) :=
            ⟨hyt, hin, hplace, hi, hpk', hkid, htb.symm, hw.1, hw.2, hpd, hck, (ofFn_fixed 48 _ (by scalar_tac)).symm, hv2⟩
          step with coins_spec C _ _ 0#usize y.id none commit.OPENER t' (fixed 48 seed.val) .coinOpener
            ⟨C.F.hash (.task C.p.handle t'), 0, 0⟩ hsig (coin_word _) ⟨hid, rfl, rfl⟩ (by simp [coinBytes, commit.OPENER]) as ⟨op, hop⟩
          set o := C.F.prf (C.p.keys C.p.id) (.coins C.p.id (fixed 48 seed.val) .coinOpener
            ⟨C.F.hash (.task C.p.handle t'), 0, 0⟩)
          have hop' : Are op.val.val o := by
            show bytes _ = List.ofFn o
            rw [hop]; simp [coinBytes, commit.OPENER, List.take_of_length_le]
          step with hash_commit_coin_spec C y.id k.party (alloc.vec.Vec.deref op.val) C.p.id o hi
            (by rw [Rust.deref_val]; exact hop') as ⟨cm, hcm⟩
          step*
          rw [hid] at hcm
          refine ⟨?_, ?_, htb.symm⟩
          · simp only [reply]; congr 1
            rw [v4_post, to_slice_val, ← hcm]; exact ofFn_fixed 64 cm.val (by scalar_tac)
          · simp only [State.put, Function.update_self, Setting.Committed]
            exact ⟨hsig, hid, hcm, hop'⟩
        · simp only [htb, if_false] at hrt; subst hrt
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Ne.symm htb]
      · have : pl = alloc.vec.Vec.len y.signers := by simp only [hin, if_false] at hpl'; scalar_tac
        simp only [this, if_true, hin, false_and, if_false, spec_ok]
    · obtain ⟨rfl, hno⟩ := hy
      have hr : ¬ (C.p.id ∈ t.signers ∧ C.p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < C.p.N) :=
        fun ⟨_, h1, h2⟩ => hno t hx ⟨h1, h2⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, if_neg hr]
      simp
  · unfold party.start
    step with task_decode_spec C k.group x hg as ⟨y, hy⟩
    rcases y with y | e
    · obtain ⟨t', hx', -⟩ := hy; exact absurd hx' (hx t')
    · obtain ⟨rfl, -⟩ := hy
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Refine.Graupel
