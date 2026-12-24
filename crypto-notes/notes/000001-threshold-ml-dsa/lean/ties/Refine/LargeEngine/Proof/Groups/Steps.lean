import Refine.LargeEngine.Proof.Groups.Echo
import Refine.LargeEngine.Proof.Groups.Table
/-! # The start, the steps and the end of a holder -/
noncomputable section
namespace Refine.LargeEngine.Proof.Threes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs Setup
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- A state and a message against those of the specification. -/
def Sent (a : groups.Setup × alloc.vec.Vec U8) (b : Grouping × Bytes) : Prop := IsGrouping a.1 b.1 ∧ bytes a.2.val = b.2

variable [W : Fact Words64]
theorem echo_spec (s : groups.Setup) (x : Grouping) (b : Slice U8) (H : IsGrouping s x) (r2 : x.round = 2) :
    groups.Setup.echo s b ⦃ r s' => s'.round = s.round ∧ Gave (fun s y => IsGrouping { s with round := 3#usize } { y with round := 3 } ∧ y.round = 2)
      r s' (x.echo (bytes b.val)) ⦄ := by
  have := umax
  obtain ⟨⟨K, lg⟩, -, h1, h2, h3⟩ := H
  obtain ⟨en, em, c1, c2, c3, c4⟩ := K.count
  have lg : s.keys.groups.val.length = (groupsOf x.n x.me).length := by have := lg r2; rw [← K.keys.2] at this; simpa [keyList, Grouping.all] using this
  have sq : x.n * x.n ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
  unfold groups.Setup.echo Grouping.echo
  dsimp only
  step as ⟨all, ha, _⟩
  have ha : Lists all x.n x.me := en ▸ em ▸ ha
  have la := ha.count
  step with carried_spec s.keys.terms.n s.keys.me false (by omega) (by omega) (by omega) as ⟨src, ht⟩
  step with sizes_spec s.keys.terms.n src (em ▸ en ▸ c1) (by omega) ht as ⟨a, ea⟩
  rw [en, em] at ea ht
  split <;> rename_i c
  · rw [if_pos (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have c : b.val.length = total x.n x.me fun l => 32 * (carriedBy x.n x.me l x.me).length := by scalar_tac
  rw [if_neg (by simpa using c)]
  step with take_spec s b src en em c1 (by omega) K.keys.1 lg ht c as ⟨g, hg⟩
  rw [K.keys.2, K.names.2.2.1] at hg
  have lg' : g.val.length = (groupsOf x.n x.me).length := by simpa [keyList] using congrArg List.length hg
  step with Usize.mul_spec (x := s.keys.terms.n) (y := s.keys.terms.n) (by rw [en]; omega) as ⟨i, hi⟩
  step with zero_arrays as ⟨v, _, lv⟩
  step as ⟨T, hT⟩
  step as ⟨i2, hi2⟩
  step with table_spec (x := x) s.keys.terms.n s.keys.me s.keys.«name» g all T en em K.names.2.2.1 c1 (by omega) ha (by omega)
    (by rw [hT, lv, hi, en]) as ⟨T', hT'⟩
  step with macs_spec (x := x) s.keys.terms.n s.keys.me s.keys.«name» s.keys.pairs s.held T' (.with_capacity _ i2) en em K.names.2.2.1 c1
    (by omega) K.keys.1 hT' (bytes_injective (h2.trans (h3 (by omega)))) rfl as ⟨z, out, hz, ho⟩
  rw [hg] at hz ho
  have F : Fit { s.keys with groups := g } := ⟨K.fit.1.terms, K.fit.1.me, K.fit.1.pairs, .inr (en ▸ em ▸ lg'), K.fit.1.tail⟩
  exact ⟨_, rfl, ⟨⟨⟨⟨⟨F, K.fit.2⟩, K.names, K.keys.1, hg⟩, fun e => by simp at e⟩, rfl, h1, hz, fun e => by simp at e⟩, r2⟩, ho⟩
theorem new_part (k : Keys) (s : Digest) (h : ¬ Whole k.terms) : groups.Setup.new k s = ok (.Err .Order) := by
  obtain ⟨a, ea, -⟩ := spec_imp_exists (alloc.vec.Vec.is_empty_spec Global k.groups)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Terms.whole_spec k.terms)
  unfold groups.Setup.new
  rw [ea, bind_tc_ok, eb, bind_tc_ok, if_neg (mt hb.1 h)]
  split <;> rfl
theorem new_spec (k : Keys) (s : Digest) (x : Ring3) (K : Stores k x) : groups.Setup.new k s ⦃ r => Matches Sent r (grouping x (bytes s.val)) ⦄ := by
  have := umax
  obtain ⟨en, em, c1, c2, c3, c4⟩ := K.count
  have none : x.groups = [] ↔ k.groups.val = [] := by rw [← K.keys.2]; simp [keyList]
  unfold groups.Setup.new grouping
  step as ⟨a, ha⟩
  split <;> rename_i c
  swap
  · rw [if_neg fun e => c (by simpa [ha] using none.1 e.1)]; exact (spec_ok _).2 rfl
  step as ⟨b, hb⟩
  rw [if_pos (hb.2 K.fit.2)]
  simp only [lift, bind_tc_ok]
  step with blank_array as ⟨z, hz⟩
  split <;> rename_i e
  · rw [if_neg fun g => g.2 (hz.1 e)]; exact (spec_ok _).2 rfl
  rw [if_pos ⟨by rw [none]; simpa [ha] using c, mt hz.2 e⟩]
  step with digest_spec _ _ label_salt as ⟨d, hd⟩
  replace hd : bytes d.val = digest "large-engine/group-salt" (bytes s.val ++ x.sid ++ le 1 x.me) := by
    simpa [joined, parts, Array.make, K.names.2.2.1, ← em, ← byte_cast] using hd
  step as ⟨salt, hs⟩
  step as ⟨i, hi⟩
  step as ⟨held, hh⟩
  step as ⟨k', hk⟩
  step as ⟨m, hm⟩
  subst hs hk
  exact ⟨⟨⟨K, by simp⟩, rfl, hd, by simp [hh], fun _ => rfl⟩, by simpa [hm] using hd⟩
theorem step_spec (s : groups.Setup) (x : Grouping) (b : Slice U8) (H : IsGrouping s x) :
    groups.Setup.step s b ⦃ r => Matches Sent r (x.step (bytes b.val)) ⦄ := by
  have := umax
  have after (k : ℕ) (k' : Usize) (hk : k'.val = k + 1) (hs : s.round.val = k)
      (f : Result (core.result.Result (alloc.vec.Vec U8) Abort × groups.Setup)) (y : Except Abort (Grouping × Bytes))
      (hf : f ⦃ r s' => s'.round = s.round ∧ Gave (fun s y => IsGrouping { s with round := k' } { y with round := k + 1 } ∧ y.round = k) r s' y ⦄) : (do
        let (r, self1) ← f
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let s := alloc.vec.Vec.deref val
          ct.open_slice core.marker.CopyU8 s
          let i ← self1.round + 1#usize
          ok (core.result.Result.Ok ({ self1 with round := i }, val))
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (groups.Setup × alloc.vec.Vec U8) (core.convert.FromSame Abort) residual :
          Result (core.result.Result (groups.Setup × alloc.vec.Vec U8) Abort)) ⦃ r =>
        Matches Sent r (y.map fun y : Grouping × Bytes => ({ y.1 with round := y.1.round + 1 }, y.2)) ⦄ := by
    refine spec_bind hf ?_
    rintro ⟨r, s'⟩ ⟨e', G⟩
    rcases y with e | y
    · obtain rfl : r = _ := G
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        Matches, Except.map]
    · obtain ⟨m, rfl, ⟨I, ey⟩, em⟩ := G
      have := k'.hBounds
      have e' : s'.round.val = k := by rw [e', hs]
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, ct.open_slice, bind_tc_ok]
      step as ⟨i, hi⟩
      obtain rfl : i = k' := UScalar.eq_of_val_eq (by omega)
      exact ⟨by rw [← ey] at I; exact I, em⟩
  have r := H.round
  unfold groups.Setup.step Grouping.step
  split <;> rename_i c
  · rw [if_pos (by omega)]; exact after 1 2#usize rfl c _ _ (make_spec s x b H (by omega))
  · rw [if_neg (by omega), if_pos (by omega)]; exact after 2 3#usize rfl c _ _ (echo_spec s x b H (by omega))
  · rename_i c'
    rw [if_neg (r ▸ c'), if_neg (r ▸ c)]; exact (spec_ok _).2 rfl
theorem finish_spec (s : groups.Setup) (x : Grouping) (b : Slice U8) (H : IsGrouping s x) :
    groups.Setup.finish s b ⦃ r => Matches Stores r (x.finish (bytes b.val)) ⦄ := by
  have r := H.round; have h := H.rest.2.1
  have three : groups.ROUNDS.val = 3 := by simp [groups.ROUNDS]
  unfold groups.Setup.finish Grouping.finish
  split <;> rename_i c
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac), ← h]
  step as ⟨v, hv⟩
  subst hv
  split <;> rename_i d
  · rw [if_pos (by simp only [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  rw [if_neg (by simp only [bytes_length]; scalar_tac)]
  step as ⟨v, hv⟩
  subst hv
  step as ⟨g, hg⟩
  rw [deref_val] at hg
  split <;> rename_i e
  · rw [if_pos (by rw [hg.1 e]), bind_tc_ok, if_pos rfl]; exact (spec_ok _).2 H.keys.1
  · rw [if_neg fun e' => e (hg.2 (bytes_injective e').symm)]
    simp only [rule.GROUP_ECHO, rule.off]
    step as ⟨z, _⟩
    rw [if_neg (by simp)]; exact (spec_ok _).2 rfl

end Refine.LargeEngine.Proof.Threes
