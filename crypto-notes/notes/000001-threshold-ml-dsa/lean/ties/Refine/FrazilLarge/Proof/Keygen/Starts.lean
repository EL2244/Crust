import Refine.FrazilLarge.Proof.Keygen.Base
/-! The start of a holder, other keys and calls out of turn. -/
noncomputable section
namespace Refine.FrazilLarge.Generation.Starting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.keygen (Keygen Host)
open large_engine.keys (Keys Request)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes)
open FrazilLarge.Calls LargeEngine.Calls
open Small (stand_in_spec stored_spec step_eq)

theorem waits_spec (K : Keygen) : Keygen.waits_for_end K ⦃ r => (r = true ↔ K.stage = .Listed 4#usize) ⦄ := by
  unfold Keygen.waits_for_end
  split <;> try simp [*]
  split <;> simp only [spec_ok, UScalar.eq_equiv] <;> simpa
variable [W : Fact Words64]
theorem new_spec (p : Profile) (holders : Slice (alloc.vec.Vec U8)) (k : Keys) (fresh : Digest) (hf : p.terms.f.val < 2 ^ 62) (hk : LargeEngine.Fit k) :
    Keygen.new p holders k fresh ⦃ r => match r with
    | .Ok (K, out) => FitHolder K ∧ On K k ∧ Serves k p ∧ Recorded k (owned holders.val) ∧ K.profile = p ∧ K.without.val = 0 ∧ K.kept = none ∧ K.own.val = [] ∧
        bytes K.view.val = zeros 64 ∧ nats K.shown.val = [0, 0] ∧ bytes K.rho.val = zeros 32 ∧ ∃ s, K.stage = .Salted s ∧ bytes s.kid.val = standIn p ∧
        (s.setup = k.«name» ↔ ¬ Unfilled (bytes fresh.val)) ∧ bytes s.bytes.val = saltFor k (standIn p) (bytes fresh.val) ∧ out.val = s.bytes.val
    | .Err e => e = .Order ∧ ¬ (Listed p ∧ Serves k p ∧ Recorded k (owned holders.val)) ⦄ := by
  unfold Keygen.new
  step as ⟨b, hb⟩
  split
  swap; · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ _› (hb.2 c.1)⟩
  step as ⟨c, hc⟩
  split
  swap; · exact (spec_ok _).2 ⟨rfl, fun d => ‹¬ _› (hc.2 d.2.1)⟩
  step with Proof.listed_spec k holders hk as ⟨named, hl⟩
  split
  swap; · exact (spec_ok _).2 ⟨rfl, fun d => ‹¬ _› (hl.2 d.2.2)⟩
  have e := hl.1 ‹_›
  simp only [bind_tc_ok, lift, large_engine.keys.Salt.impl.bytes, to_vec_eq]
  have serves := hc.1 ‹_›
  step with stand_in_spec as ⟨a, ha⟩
  step with Salt.draw_spec k a fresh hk as ⟨s, s1, s2, s3, _⟩
  step with stored_spec k hk as ⟨z, hz⟩
  exact ⟨⟨⟨hb.1 ‹_›, by simp [key.CAPS, nats]⟩, trivial⟩, ⟨hk, hz.symm, serves.1⟩, serves, e, rfl, rfl, Proof.Pairs.zero_bytes _, by simp [nats],
    Proof.Pairs.zero_bytes _, s, rfl, by rw [s1, ha], s2, by rw [s3, ha], by simp⟩
theorem next_out (K : Keygen) (k : Keys) (stage) (b : Slice U8) (fresh : Digest) (h : stage = .Ended ∨ stage = .Listed 4#usize) :
    Keygen.next K k stage b fresh = .ok (.Err .Order, K) := by
  refine (spec_imp_exists (?_ : Keygen.next K k stage b fresh ⦃ r => r = (.Err .Order, K) ⦄)).elim fun _ c => c.2 ▸ c.1
  unfold Keygen.next
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, lift, Array.to_slice_mut,
    uncurry_apply_pair]
  step as ⟨s, hs, _⟩
  step as ⟨u, hu⟩
  rcases h with rfl | rfl <;> simp
theorem out_spec (K : Keygen) (k : Keys) (b : Slice U8) (fresh : Digest) (hk : LargeEngine.Fit k)
    (h : keptOf k ≠ bytes K.keys.val.val ∨ K.stage = .Ended ∨ K.stage = .Listed 4#usize) : Fails (Keygen.step K k b fresh) K .Order := by
  by_cases e : keptOf k = bytes K.keys.val.val
  · rw [Fails, step_eq K k b fresh hk e, next_out _ _ _ _ _ (h.resolve_left (not_not.2 e)), bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold Fails Keygen.step
    simp only [core.mem.replace, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair]
    step with stored_spec k hk as ⟨z, hz⟩
    step with Proof.same_spec as ⟨c, hc⟩
    have : ¬ c = true := fun d => e (by rw [← hz, ← deref_val z.val, hc.1 d, deref_val])
    simp [this, core.result.Result.is_err, Stopped]
theorem finish_out (K : Keygen) (k : Keys) (stored : Slice Digest) (b : Slice U8) (fresh : Array U8 32#usize) (hk : LargeEngine.Fit k)
    (h : K.stage ≠ .Listed 4#usize ∨ K.kept = none ∨ keptOf k ≠ bytes K.keys.val.val) : Keygen.finish K k stored b fresh = .ok (.Err .Order) := by
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (waits_spec { K with kept := none })
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (stored_spec k hk)
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (Proof.same_spec z.val.deref K.keys.val.deref)
  unfold Keygen.finish
  simp only [core.option.Option.take, ec, ez, ed, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair]
  split
  · rfl
  rcases h with h | h | h
  · rw [if_neg (mt hc.1 h)]
  · simp_all
  · split
    · rw [if_neg fun u => h (by rw [← hz, ← deref_val z.val, hd.1 u, deref_val])]
    · rfl
omit W
theorem starts : Starts := fun W => have : Fact Words64 := ⟨W⟩; ⟨new_spec, fun K k b fresh hk => ⟨waits_spec K, out_spec K k b fresh hk⟩⟩
theorem ends : Ends := fun W => have : Fact Words64 := ⟨W⟩; finish_out

end Refine.FrazilLarge.Generation.Starting
