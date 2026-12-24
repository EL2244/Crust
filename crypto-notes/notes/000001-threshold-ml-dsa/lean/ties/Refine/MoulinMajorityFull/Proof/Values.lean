import Refine.MoulinMajorityFull.Proof.KeyShareOrder
import Refine.MoulinMajorityFull.Proof.PartyWords
import Rust.MoulinMajorityFull.Funs.SignerValues
/-! # Messages, titles and committees of signer/values.rs -/
open Common Refine.MoulinMajorityFull.Words Rust
open moulin_majority_full.signer.values
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow Shared.Games Classical
open Refine.MoulinMajorityFull.Early (span_scan steps8)
open moulin_majority_full.signer

/-- A result of the code read through f, with its error unchanged. -/
def okAs {α β : Type} (f : α → β) : core.result.Result α error.Error → Except error.Error β
  | .Ok a => .ok (f a) | .Err e => .error e
/-- Ok if p holds, and else the error e. -/
noncomputable def passes (p : Prop) (e : error.Error) : core.result.Result Unit error.Error := if p then .Ok () else .Err e
namespace Values
variable {T E β : Type}
theorem or_some {x : T} {e : E} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible E) T → Result β} {post}
    (h : f (.Continue x) ⦃ post ⦄) : (do let r ← core.option.Option.ok_or (some x) e
                                         let c ← core.result.Result.Insts.CoreOpsTry.branch r; f c) ⦃ post ⦄ := by
  simpa only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using h
theorem same_err (e : E) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β
    (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem or_none {e : E} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible E) T →
    Result (core.result.Result β E)} {post : core.result.Result β E → Prop} (c : f (.Break (.Err e)) =
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β (core.convert.FromSame E) (.Err e))
    (h : post (.Err e)) : (do let r ← core.option.Option.ok_or (none : Option T) e
                              let c ← core.result.Result.Insts.CoreOpsTry.branch r; f c) ⦃ post ⦄ := by
  simpa only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, c, same_err, spec_ok] using h
theorem bytes_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (bytes a.val = bytes b.val)) := by
  rw [Code.array_eq]; simp only [fixed_inj a.property b.property, bytes_inj]
theorem bytes_ne {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (bytes a.val ≠ bytes b.val)) := by
  simp [core.array.equality.PartialEqArray.ne, bytes_eq]
end Values
open Refine.MoulinMajorityFull.Values

theorem message_new_spec (c m : Slice U8) (h : m.val.length + 257 ≤ Usize.max) : values.Message.new c m ⦃ r =>
    okAs (bytes ·.val) r = if 255 < c.val.length then .error .ContextTooLong else .ok (formatted (bytes c.val) (bytes m.val)) ⦄ := by
  unfold values.Message.new
  dsimp only
  split
  · exact (spec_ok _).2 (if_pos (by ((try simp only [Code.nums] at *) <;> omega))).symm
  have lc : c.val.length ≤ 255 := by ((try simp only [Code.nums] at *) <;> omega)
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  simp only [Std.lift, bind_tc_ok]
  step as ⟨v1, e1⟩
  · simp [Array.make]; omega
  step as ⟨v2, e2⟩
  · simp [e1, Array.make]; omega
  step as ⟨v3, e3⟩
  · simp [e2, e1, Array.make]; omega
  rw [if_neg (by omega)]
  refine congrArg Except.ok ?_
  simp only [e3, e2, e1, Code.with_capacity_val, Code.to_slice_val, Array.make, Array.from_val, bytes_append, formatted, bytes_nil, List.nil_append,
    bytes_cons, bytes_length]
  exact congrArg (fun x => [_, x] ++ _ ++ _) (Fin.ext (by rw [Rust.byte_val, UScalar.cast_val_eq]; simp))
theorem title_eq (a b : values.Title) : values.Title.Insts.CoreCmpPartialEqTitle.eq a b = ok (decide (bytes a.val = bytes b.val)) :=
  bytes_eq a b
/-- The three values of Kept, as bytes. -/
def keptOf (k : values.Kept) : List Bytes := k.val.map (bytes ·.val)
theorem kept_new_spec (a b : Array U8 64#usize) (c : values.Title) :
    values.Kept.new a b c ⦃ k => keptOf k = [bytes a.val, bytes b.val, bytes c.val] ⦄ := (spec_ok _).2 (by simp [keptOf, Array.make])
theorem kept_eq (a b : values.Kept) : values.Kept.Insts.CoreCmpPartialEqKept.eq a b = ok (decide (keptOf a = keptOf b)) := by
  obtain ⟨a0, a1, a2, ea⟩ := List.length_eq_three.1 a.property
  obtain ⟨b0, b1, b2, eb⟩ := List.length_eq_three.1 b.property
  unfold values.Kept.Insts.CoreCmpPartialEqKept.eq core.array.equality.PartialEqArray.eq
  rw [if_pos (by simp), keptOf, keptOf, ea, eb]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.allM, bytes_ne, bind_tc_ok, List.map_cons, List.map_nil, List.cons.injEq]
  by_cases bytes a0.val = bytes b0.val <;> by_cases bytes a1.val = bytes b1.val <;> by_cases bytes a2.val = bytes b2.val <;> simp [*] <;> rfl

variable {r s : Committee}
theorem values_committee_clone (r : Committee) : Committee.Insts.CoreCloneClone.clone r = ok r := by
  simp [Committee.Insts.CoreCloneClone.clone, committee_clone]
theorem committee_as_bytes_spec (r : Committee) : Committee.as_bytes r ⦃ y => y.val = r.val ⦄ := committee_bytes_spec r
theorem values_title_spec (h : CommitteeFits (bytes r.val)) : Committee.title r ⦃ a => bytes a.val = MoulinMajority.Approvals.titleOf (bytes r.val) ⦄ :=
  spec_bind (committee_title_spec h) fun _ e => (spec_ok _).2 e
theorem may_reshare_to_spec (h : CommitteeFits (bytes r.val)) (h' : CommitteeFits (bytes s.val)) :
    Committee.may_reshare_to r s ⦃ x => x = passes (mayReshare (bytes r.val) (bytes s.val)) .BadResharing ⦄ := by
  unfold Committee.may_reshare_to
  have cls : committeeClass (bytes r.val) = committeeClass (bytes s.val) := h.cls.trans h'.cls.symm
  unfold passes
  refine spec_bind (precedes_spec h h') fun c hc => ?_
  split
  · next yes =>
    refine spec_bind (apart_spec h h') fun b hb => ?_
    split
    · next apart => exact (spec_ok _).2 (if_pos ⟨cls, (hc.1 yes).1, (hc.1 yes).2, hb.1 apart⟩).symm
    · next no => exact (spec_ok _).2 (if_neg fun m => no (hb.2 m.2.2.2)).symm
  · next no => exact (spec_ok _).2 (if_neg fun m => no (hc.2 ⟨m.2.1, m.2.2.1⟩)).symm

variable [X : MoulinMajority.Rust.Ext]
theorem values_hash_spec (r : Committee) : Committee.hash r ⦃ a => bytes a.val = X.hashed "cohort" [bytes r.val] ⦄ := committee_hash_spec r
theorem committee_from_bytes_spec (b : Slice U8) : Committee.from_bytes b ⦃ x => okAs (·.val) x =
    if committeeTakes X.toTables (bytes b.val) then .ok b.val
    else .error (if CommitteeFits (bytes b.val) then .BadKemInput else .BadCommittee) ⦄ := by
  unfold Committee.from_bytes
  refine spec_bind (committee_read_spec b) fun o ho => ?_
  by_cases fit : CommitteeFits (bytes b.val)
  swap
  · rw [if_neg fit, Option.map_eq_none_iff] at ho
    subst ho
    exact or_none rfl (by rw [if_neg fun c => fit c.1, if_neg fit]; rfl)
  rw [if_pos fit, Option.map_eq_some_iff] at ho
  obtain ⟨r, rfl, e⟩ := ho
  rw [← e] at fit ⊢
  refine or_some (spec_bind (committee_n_spec fit) fun n hn => ?_)
  simp only [Std.lift, bind_tc_ok]
  have most := fit.most
  have en : (UScalar.cast .U8 n).val = committeeSize (bytes r.val) := by rw [UScalar.cast_val_eq]; simp; omega
  unfold Committee.from_bytes_loop
  refine span_scan steps8 _ (fun k => ∀ p < k, X.valid (hostAt (bytes r.val) p) = true) _ _ _ (fun _ h => by cases h) ?_ ?_
  · intro i it it' _ hi e hx
    simp only [Committee.from_bytes_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    refine spec_bind (Out.host_spec fit j (by omega) (by omega)) fun y hy => ?_
    rw [hj, Nat.add_sub_cancel] at hy
    by_cases yes : X.valid (hostAt (bytes r.val) i.val) = true <;> simp only [hy, yes, if_true, if_false, Bool.false_eq_true,
      core.result.Result.Insts.CoreOpsTry.branch, error.Error.Insts.CoreConvertFromEnd.from,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
    · refine (spec_ok _).2 (.inl ⟨rfl, fun p hp => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with c | rfl
      · exact hx p c
      · exact yes
    · exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [if_neg fun c => yes (c.2 _ (en ▸ hi)), if_pos fit]; rfl⟩)
  · intro it it' e hx
    simp only [Committee.from_bytes_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [if_pos ⟨fit, fun p hp => hx p (lt_max_of_lt_right (en ▸ hp))⟩]; rfl⟩
theorem resharing_word_spec (t : values.Title) (a b c : Array U8 64#usize) :
    resharing_word t a b c ⦃ w => bytes w.val = X.hashed "word" [bytes t.val, bytes a.val, bytes b.val, bytes c.val] ⦄ := by
  simp only [resharing_word, Std.lift, bind_tc_ok]
  refine spec_mono (hashed_spec (spells_toStr _ (by decide +kernel)) _) fun w hw => ?_
  rw [hw]
  simp [parts, Array.make]
end Refine.MoulinMajorityFull
