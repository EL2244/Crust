import Refine.Frazil.Proof.Keys
import Refine.SeedEngine.Proof.Long.Witness
import Refine.SeedEngine.Statement.Draw
import Refine.SeedEngine.Witness.Keys
import Fips204.Witness.Parts
import Fips204.Proof.Sample
/-! # Outside calls, groups, keys and shares that meet the premises -/
noncomputable section
namespace Refine.Frazil.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.Frazil.Proof
open frazil.profile (Profile)
open Fips204 (ml65 real expandA)
open Refine.Mldsa (AllRed used)
set_option maxRecDepth 100000

/-- With words of 64 bits, each cipher has outside calls that meet Real, and on which to_line returns. -/
theorem aligned_met (W : Words64) (aes : Cipher) : ∃ X : Ext, Real X aes ∧ SeedEngine.Batch.Aligns X.toSeedEngine := by
  obtain ⟨Y, hY, -⟩ := SeedEngine.Proof.aes_witness ⟨fun _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ _ _ _ => fail .panic,
    fun _ => fail .panic, fun _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic⟩ aes
  exact ⟨{ toSeedEngine := { Y with ext_to_line := fun _ => .ok 0#usize }, toMoulinCore := Refine.MoulinCore.Keccak.standard },
    ⟨W, ⟨hY.1, hY.2, hY.3⟩, rfl⟩, fun _ => (spec_ok _).2 trivial⟩
theorem real_met (W : Words64) (aes : Cipher) : ∃ X : Ext, Real X aes := (aligned_met W aes).imp fun _ h => h.1

theorem zero_check : (Fips204.Twin.matrix ml65 (.replicate 32 0) fun _ => true) = true := by decide +kernel
/-- ExpandA ends on the seed of zeros. -/
theorem zero_expands : expandA ml65 real used (.replicate 32 0) ≠ none := by
  obtain ⟨A, e, -⟩ := Fips204.Twin.matrix_spec zero_check
  exact fun c => Option.some_ne_none _ ((Fips204.expandA_keeps _ _ used (by unfold Fips204.Bound.Le; decide) _ e).symm.trans c)

/-- A vector of n equal items. -/
def filled {T : Type} (n : ℕ) (x : T) (h : n < 2 ^ 20) : alloc.vec.Vec T :=
  .from (List.replicate n x) (by have := @usize_big; rw [List.length_replicate]; omega)
theorem filled_val {T : Type} (n : ℕ) (x : T) (h : n < 2 ^ 20) : (filled n x h).val = List.replicate n x := by simp [filled]

theorem valid {p : Profile} (h : Listed p) (id : Array U8 64#usize) : Valid ⟨p.n, p.f, id, .Aes, p.slots⟩ := by
  obtain ⟨x, hx, hs, -⟩ := h.row
  rw [if_neg (by simp [h.bare.1])] at hx
  unfold Valid
  dsimp only
  generalize p.t.val = t at *; generalize p.n.val = n at *; generalize p.f.val = f at *; generalize p.slots.val = s at *
  unfold table at hx
  split at hx <;> simp at hx <;> subst hx <;> simp at hs <;> subst hs <;> decide +kernel

/-- **For each row and holder** there are keys that fit, and a share that fits and was made on them. -/
theorem shares_met [X : Ext] (W : Words64) (p : Profile) (h : Listed p) (j : Usize) (hj : j.val < p.n.val) :
    ∃ sh k, FitShare sh ∧ Fit k ∧ MadeOn sh k ∧ sh.group.profile = p ∧ sh.me = j := by
  obtain ⟨-, -, s9, l9, d8, -⟩ := Keys.sizes h.toTabled
  rw [h.stored] at l9
  obtain ⟨k, hk, e1, e2⟩ := SeedEngine.Witness.fits _ (valid h (Array.repeat 64#usize 0#u8)) j hj
  obtain ⟨o, -, ho⟩ := spec_imp_exists (group_new_spec p (Array.make 3#usize [k.terms.holders, k.«name», k.«name»])
    (Array.repeat 32#usize 0#u8) (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) h (Keys.reds.2 (by
      intro y hy
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [Array.repeat_val] at ha
      rw [List.eq_of_mem_replicate ha, Array.repeat_val] at hx
      rw [List.eq_of_mem_replicate hx]; decide)))
  cases o with
  | none => exact absurd ho zero_expands
  | some g =>
    obtain ⟨hg, g1, g2, -⟩ := ho
    have serves : Serves k.terms g.profile := by rw [e1, g1]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨sh, -, fit, s1, s2, -, -, -, s3, -⟩ := spec_imp_exists (share_new_spec W g k
      (filled (lanes p) (filled 1280 0#u32 (by omega)) (by omega)) (filled p.slots.val (filled (deg p * 2816) 0#u64 (by omega)) (by omega))
      (filled 128 0#u64 (by omega)) (Array.repeat 32#usize 0#u8) hg hk serves (by
        rw [g1]
        refine ⟨⟨by simp [filled_val, h.stored], fun v hv => ?_⟩, ⟨by simp [filled_val], fun v hv => ?_⟩, by rw [filled_val, List.length_replicate],
          fun y hy => ?_⟩
        · rw [filled_val] at hv
          rw [List.eq_of_mem_replicate hv, filled_val]
          exact ⟨List.length_replicate, fun y hy => by rw [List.eq_of_mem_replicate hy]; decide⟩
        · rw [filled_val] at hv
          rw [List.eq_of_mem_replicate hv, filled_val]
          exact ⟨List.length_replicate, fun y hy => by rw [List.eq_of_mem_replicate hy]; exact Nat.two_pow_pos _⟩
        · rw [filled_val] at hy
          rw [List.eq_of_mem_replicate hy]; decide))
    have names : g.holders = k.terms.holders ∧ g.setup = k.«name» := by
      have : [g.holders, g.setup, g.kid] = [k.terms.holders, k.«name», k.«name»] := g2
      simp only [List.cons.injEq] at this
      exact ⟨this.1, this.2.1⟩
    exact ⟨sh, k, fit, hk, ⟨s1 ▸ serves, s1 ▸ names.1.symm, s1 ▸ names.2.symm, s2.symm, s3, by simp [s1, g1, hk.plain, h.bare.guarded],
      fun c => by simp [hk.plain] at c⟩, s1 ▸ g1, s2.trans e2⟩

end Refine.Frazil.Witness
