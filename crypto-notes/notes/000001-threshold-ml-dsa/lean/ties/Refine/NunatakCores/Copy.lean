import Refine.NunatakCores.Statement.Copy
import Refine.NunatakCores.Proof.Import.Split
/-! # The claim on the owner's stored keys -/
namespace Refine.NunatakCores.Copy
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Proof Keys

theorem ended_spec (W : Words64) (s : String) (h : Label s) (key : Slice U8) (l : key.val.length < 2 ^ 63) :
    nunatak_cores.import.copy.ended (toStr s) key ⦃ r => bytes r.val.val = ended s (bytes key.val) ⦄ := by
  have := umax W
  unfold nunatak_cores.import.copy.ended
  step as ⟨i, hi⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step with extend_spec (alloc.vec.Vec.with_capacity _ i) key (by simp) as ⟨v, hv⟩
  step with end_spec s h v (by simp [hv]; omega) as ⟨r, hr⟩
  simp [hr, hv]

theorem tests : Claim := fun W => by
  refine ⟨fun key l => ⟨ended_spec W _ (by constructor <;> decide) key l, ended_spec W _ (by constructor <;> decide) key l⟩,
    fun kept => ?_, fun p kept tr => ?_⟩
  · unfold nunatak_cores.import.copy.read_link
    refine whole_cut _ (by constructor <;> decide) kept _ _ _ (fun c => (spec_ok _).2 ?_) fun len u c _ hu => (spec_ok _).2 ?_
    · rw [if_neg (show ¬ Untorn _ _ from c)]
    · rw [if_pos (show Untorn _ _ from c)]; exact ⟨u, rfl, hu⟩
  have skl : (Refine.Mldsa.par .MlDsa65).skLen = 4032 := by decide
  unfold nunatak_cores.import.copy.test_copy
  step with valid' W p as ⟨b, hb⟩
  split
  swap
  · rw [if_pos fun h => ‹¬ b = true› (hb.2 h)]; exact (spec_ok _).2 rfl
  have h := hb.1 ‹_›
  rw [if_neg (not_not.2 h)]
  refine spec_bind (secret_key_spec kept) fun r0 h0 => ?_
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    rw [if_pos h0.2, h0.1]; exact (spec_ok _).2 rfl
  | Ok sk =>
  obtain ⟨u, eb, ls⟩ := h0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with Refine.Mldsa.sk_decode_spec .MlDsa65 sk (by omega) as ⟨x, hx⟩
  refine spec_bind (group_of_spec p _ x (bytes sk.val) h (by simpa using ls) hx) fun r hr => ?_
  cases r with
  | Err e =>
    simp only [bind_tc_ok, Take.passed_on]
    rw [if_pos fun c : KeptKey _ => hr.2 (eb ▸ c.2), hr.1]; exact (spec_ok _).2 rfl
  | Ok g =>
    obtain ⟨hi, ⟨fit, -, -, e1, e2⟩, -⟩ := hr
    have e : (Fips204.skDecode Fips204.ml65 (bytes sk.val)).tr = bytes g.tr.val := by rw [fit.tr, fit.pk.2, e1, e2, hi.2.2.2.2.2]
    have inj : bytes g.tr.val = bytes tr.val ↔ g.tr = tr := ⟨fun c => Aeneas.Std.Array.ext _ _ (bytes_injective c), fun c => c ▸ rfl⟩
    have k : KeptKey (bytes kept.val) := ⟨u, eb ▸ hi⟩
    simp only [bind_tc_ok, array_eq, if_neg (not_not.2 k), ← eb, e, inj, decide_eq_true_eq]
    split <;> exact (spec_ok _).2 rfl

end Refine.NunatakCores.Copy
