import Refine.Yedoma.Statement.Copy
import Refine.Yedoma.Proof.Import.Split
/-! # The claim on the owner's test of its copy -/
namespace Refine.Yedoma.Copy
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Refine.SeedEngine Refine.SeedEngine.Proof

theorem tests : Claim := fun W => by
  refine ⟨fun sk small => ?_, fun c kept tr => ?_,
    fun p terms kems owner setup sk fresh => by rw [Import.splitKept, ended_cut, if_pos rfl], fun p holders sk => ?_⟩
  · have um := Take.usize_max W
    unfold yedoma.import.copy.keep
    step as ⟨i, hi⟩
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
    step with extend_spec (alloc.vec.Vec.with_capacity U8 i) sk (by simp) as ⟨v, hv⟩
    rw [with_capacity_val, List.nil_append] at hv
    step with end_spec "yedoma/kept" (by constructor <;> decide) v (by rw [hv]; omega) as ⟨r, hr⟩
    rw [hr, hv]
  swap
  · unfold Import.checked
    dsimp only
    split <;> rename_i x
    · rw [if_pos (by exact x)]; rfl
    · rw [if_neg (by exact x)]; rfl
  unfold yedoma.import.copy.test_copy test
  dsimp only
  step with valid_spec as ⟨b, hb⟩
  split
  swap
  · rw [if_pos fun h => ‹¬ b = true› (hb.2 h)]; exact (spec_ok _).2 rfl
  rw [if_neg (not_not.2 (hb.1 ‹_›))]
  refine whole_cut _ (by constructor <;> decide) kept _ _ _ (fun c => by rw [if_pos c]; exact (spec_ok _).2 rfl) fun len sk c _ hu => ?_
  rw [if_neg (not_not.2 c), ← hu, bytes_length]
  clear c hu
  step with Mldsa.sk_len_spec as ⟨n, en⟩
  have en : n.val = 4032 := en
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  have hl : sk.val.length = 4032 := by scalar_tac
  rw [if_neg (not_not.2 hl)]
  step with Mldsa.sk_decode_spec .MlDsa65 sk hl.ge as ⟨x, hx⟩
  refine spec_bind (Import.checked_spec W c _ x _ hx) fun r hr => ?_
  rw [← Import.tag_nil] at hr
  generalize Import.checked _ _ _ = D at hr
  match r, D, hr with
  | .Err _, .error _, rfl => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]; rfl
  | .Ok g, .ok G, ⟨hg, _⟩ =>
    obtain rfl := hg.2
    have inj : bytes g.tr.val = bytes tr.val ↔ g.tr = tr := ⟨fun c => Aeneas.Std.Array.ext _ _ (bytes_injective c), fun c => c ▸ rfl⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, array_eq, Except.bind, ← hg.1.key.2, inj, decide_eq_true_eq]
    split <;> exact (spec_ok _).2 (by simp [Matches])

end Refine.Yedoma.Copy
