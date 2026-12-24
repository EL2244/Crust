import Refine.MoulinMajorityFull.Proof.CallsSpec
open MoulinMajority moulin_majority_full.signer.party moulin_majority_full.signing
/-! # A new Signer, the ends of runs, the refusal of attempts and the count of draws -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Values
variable {X : Rust.Ext}

theorem run_ends (l : link.Link) (duty : participant.runs.Duty) :
    OkKeeps (fun y => ∀ d, y.1 = .Ok d → EndsAs duty d) (haveI := X; participant.runs.run l duty) := by
  unfold participant.runs.run
  cases duty <;> refine okKeeps_bind fun z => ?_ <;> obtain ⟨r, l'⟩ := z <;> cases r <;>
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err] <;>
    first
      | (refine okKeeps_ok fun _ e => ?_; cases e <;> trivial)
      | (split <;> (refine okKeeps_ok fun _ e => ?_; cases e <;> trivial))

theorem check_names (t : Test) (b : Bool) : OkKeeps (fun r => r = .Ok () ∨ r = .Err (.Failed t)) (moulin_majority_full.check t b) := by
  unfold moulin_majority_full.check
  refine okKeeps_bind fun _ => ?_
  split
  · exact okKeeps_ok (.inl rfl)
  · exact okKeeps_ok (.inr rfl)

theorem take_names (a : Attempts) (approved : Bool) (listed message : Slice U8) :
    OkKeeps (fun y => ∀ e, y.1 = .Err e → e = .Failed .FreshAttempts ∧ y.2 = a) (haveI := X; Attempts.take a approved listed message) := by
  unfold Attempts.take
  refine okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun _ =>
    okKeeps_bind' (check_names _ _) ?_
  rintro _ (rfl | rfl) <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err]
  · refine okKeeps_bind fun z => ?_
    obtain ⟨s, t⟩ := z
    exact okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_bind fun _ =>
      okKeeps_bind fun _ => okKeeps_ok fun _ e => by cases e
  · exact okKeeps_ok fun _ e => by cases e; exact ⟨rfl, rfl⟩

theorem less_mod (p u : ℕ) (hu : u < 2 ^ 64) : (p + (2 ^ 64 - u)) % 2 ^ 64 % 4 = (p % 4 + 4 - u % 4) % 4 := by
  rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  omega
theorem counts_spec (h : Host) (unused purpose : U64) (e : h.calls = unused.val) :
    moulin_majority_full_hash.hash.counts unused purpose ⦃ r =>
      r.1.val = (h.aim purpose.val).calls ∧ r.2.val = (h.aim purpose.val).fresh.2.calls ⦄ := by
  have next : (h.aim purpose.val).fresh.2.calls = ((h.aim purpose.val).calls + 1) % 2 ^ 64 := by
    unfold Host.fresh; dsimp only; split <;> rfl
  rw [next]
  unfold moulin_majority_full_hash.hash.counts
  have aim : (h.aim purpose.val).calls = (unused.val + (purpose.val % 4 + 4 - unused.val % 4) % 4) % 2 ^ 64 := by
    rw [← e]; rfl
  rw [aim]
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (U64.rem_spec _ (y := 4#u64) (by decide)) fun i hi => (spec_ok _).2 ?_
  have size : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have hu : unused.val < 2 ^ 64 := unused.hBounds
  have hi' : i.val = (purpose.val % 4 + 4 - unused.val % 4) % 4 := by
    rw [hi, core.num.U64.wrapping_sub_val_eq, size]
    exact less_mod _ _ hu
  simp only [core.num.U64.wrapping_add_val_eq, size, hi']
  exact ⟨trivial, rfl⟩

theorem beneath : Beneath X where
  fresh m n d fits := by
    unfold Signer.on
    refine spec_bind (values_hash_spec d) fun a ha => spec_bind (values_title_spec fits) fun t ht => ?_
    simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, ha, ht, rfl, rfl⟩
  ends l duty d l' h := run_ends l duty _ h d rfl
  attempts a approved listed message e a' h := take_names a approved listed message _ h e rfl
  counts := counts_spec
end Refine.MoulinMajorityFull.Calls
