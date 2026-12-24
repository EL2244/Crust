import Refine.Serac.Proof.Party.Fly
import Refine.Serac.Proof.Keys
import Refine.Serac.Proof.Noise
import Refine.Mldsa.Proof.Hash
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores (vec_get vec_get_mut rule_ok)
set_option linter.unusedSectionVars false
variable [X : serac.Ext] [G : Given]
omit X G in
theorem map_ok {α β : Type} {f : α → β} {x : Result α} {y : β} (h : f <$> x = .ok y) : ∃ r, x = .ok r ∧ f r = y := by
  rw [map_eq_pure_bind] at h
  cases x
  · simp_all [pure]
  · rw [bind_tc_vis] at h
    simpa using congrArg Result.match h
  · rw [bind_tc_div] at h
    simpa using congrArg Result.match h
omit X G in
theorem fitMemory_empty (p : Profile) (j : ℕ) : FitMemory p j {} := ⟨by simp, by simp, by simp, by simp⟩
omit X G in
theorem held_spec {P : Party} (h : FitParty P) : let m := memory id P.pool
    Party.held P ⦃ a b c => a.val = m.items.length ∧ b.val = m.kits.length + m.pools.length ∧ c.val = m.attempts.length ⦄ := by
  have c := h.count
  have big := @usize_big
  simp only [Memory.count, memory, List.length_map] at c ⊢
  unfold Party.held
  step as ⟨n, hn⟩
  simpa using hn

theorem starts_of : Starts := by
  refine fun W => ⟨fun g S ctx M => ?_, fun share keys hs hk => ?_, fun P sets => ?_, fun P h => ⟨by simp [Party.group], by simp [Party.impl.used], by simp [Party.impl.batches], ?_, held_spec h⟩⟩
  · unfold Approval.new party.digests
    rw [bind_assoc]
    refine spec_bind (Mldsa.mu_spec g.tr ctx M) ?_
    rintro (_ | mu) ⟨h1, h2⟩
    · simpa using h1
    simp only [branch_some, lift, bind_tc_ok, bind_assoc]
    refine spec_bind (digest_spec _ _ (by constructor <;> decide +kernel)) fun d hd => ?_
    refine (spec_ok _).2 ⟨by simpa using h1, ?_⟩
    rintro _ ⟨⟩
    refine ⟨rfl, rfl, ?_, h2 mu rfl⟩
    rw [hd, ← show (Slice.len ctx).val = ctx.val.length by simp, ← NunatakCores.Proof.low_byte']
    simp [joined, Rust.parts, le]
    rfl
  · unfold Party.new
    refine spec_bind (valid_spec W _) fun b hb => ?_
    rw [if_pos (hb.2 hs.group.row)]
    refine spec_bind (share_fits_spec W share keys hs hk) fun b1 hb1 => ?_
    split
    · refine spec_bind (limits_spec W hs.group.row) fun L hL => ?_
      refine spec_bind (noise_new_spec W hs.group.row) fun x hx => spec_bind (of_spec L share.group) fun L' ⟨eL, nL⟩ => ?_
      refine spec_bind (G.digests.1 keys _ hk) fun v hv => ?_
      simp only [zeroize.Zeroizing.new, bind_tc_ok]
      refine spec_bind G.whole.1 fun pl e => (spec_ok _).2 ⟨⟨hs, ⟨hk, hb1.1 ‹_›⟩, hv, eL ▸ hL.1.kid _, nL, hx, fun _ e => (by cases e),
        e ▸ fitMemory_empty _ _, fun _ e => (by cases e), ?_⟩,
        rfl, rfl, rfl, rfl, e, rfl, rfl, rfl, rfl, rfl⟩
      show (memory id pl).count + 0 ≤ 8192
      rw [e]; simp [Memory.count]
    · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ _› (hb1.2 c)⟩
  · unfold Party.admit_signers
    step as ⟨v, hv⟩
    rw [hv]; rfl
  · unfold Party.held_bytes
    refine spec_bind (NunatakCores.Proof.small_spec' h.row.cores) fun e he => ?_
    have := h.row.sizes
    have big := @usize_big
    step as ⟨w, hw⟩
    exact G.bytes W _ _ _ h.row h.pool ((Nat.le_add_right _ _).trans h.count) he.2.1 hw

end Refine.Serac.Proof
