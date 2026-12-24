import Refine.RangeKeys.Statement.Judge
import Refine.RangeKeys.Proof.Hello
/-! # The key in the process -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label terms setNo)
variable {O : Oracles}

theorem guards : Guards := fun O X hX => by
  refine ⟨fun s seed => ?_, fun k => ⟨Refine.Nilas.public_key_spec k, fun ctx M rnd => ?_⟩⟩
  · unfold keygen.Identity.from_seed
    apply spec_bind (Refine.Nilas.from_seed_spec hX.nilas s seed)
    rintro (_ | k) h <;> exact (spec_ok _).2 h
  have whole {n} (a : Std.Array U8 n) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
  have ev : bytes card.VOUCH.to_slice.val = label "range-keys/vouch" := by rw [to_slice_val]; unfold card.VOUCH; decide
  unfold keygen.Identity.sign keygen.sign
  simp only [whole, slice_eq, bind_tc_ok, ← bytes_inj, join_label, ev, decide_eq_true_eq, List.map, List.mem_cons, List.not_mem_nil,
    or_false, Refine.Nilas.identity_sign_eq]
  split
  · exact (spec_ok _).2 (by rw [if_pos (Or.inl (Or.inl ‹_›))]; rfl)
  split
  · exact (spec_ok _).2 (by rw [if_pos (Or.inl (Or.inr (Or.inl ‹_›)))]; rfl)
  split
  · simp only [bind_tc_ok]
    exact (spec_ok _).2 (by rw [if_pos (Or.inl (Or.inr (Or.inr ‹_›)))]; rfl)
  apply spec_bind (Refine.Nilas.identity_sign_any_spec hX.nilas k ctx M rnd)
  intro r hr
  by_cases c : ctx.val.length ≤ 255
  · rw [if_pos c] at hr
    rw [if_neg (by simp only [not_or]; exact ⟨⟨‹_›, ‹_›, not_or.1 ‹_›⟩, by omega⟩)]
    simp only [identityOf]
    generalize O.sign _ _ _ _ = o at hr ⊢
    rcases o with _ | σ <;> rcases r with v | e
    · exact absurd hr id
    · exact (spec_ok _).2 rfl
    · exact (spec_ok _).2 ⟨congrArg _ hr.symm, trivial⟩
    · exact absurd hr id
  · rw [if_neg c] at hr
    rcases r with v | e
    · exact absurd hr id
    · exact (spec_ok _).2 (by rw [if_pos (Or.inr (not_le.1 c))]; rfl)

theorem key_public_spec (k : keygen.Identity) : keygen.Identity.public_key k ⦃ p => bytes p.val = bytes k.public.val ⦄ :=
  Refine.Nilas.public_key_spec k
theorem key_sign_spec [X : Ext] (hX : Runs X O) (k : keygen.Identity) (ctx M : Slice U8) (rnd : A32)
    (free : bytes ctx.val ∉ ["range-keys/join", "range-keys/vouch", "nilas/vouch", "nilas-87/vouch"].map label) :
    keygen.Identity.sign k ctx M rnd ⦃ r =>
      match (if ctx.val.length ≤ 255 then O.sign (setNo k.set) (bytes k.secret.val)
          (Nilas.formatted (bytes ctx.val) (bytes M.val)) (Rust.fixed 32 rnd.val) else none), r with
      | some σ, .Ok v => bytes v.val = σ
      | none, .Err k => k = .Identity
      | _, _ => False ⦄ := by
  refine spec_mono (((guards O hX).2 k).2 ctx M rnd) fun r hr => ?_
  by_cases c : ctx.val.length ≤ 255
  · rw [if_neg (not_or.2 ⟨free, by omega⟩)] at hr
    rw [if_pos c]
    simp only [identityOf] at hr
    generalize O.sign _ _ _ _ = o at hr ⊢
    rcases o with _ | σ <;> rcases r with v | e
    · cases hr.1
    · exact (Except.error.inj hr).symm
    · exact (Except.ok.inj hr.1).symm
    · cases hr
  · rw [if_pos (Or.inr (not_le.1 c))] at hr
    rw [if_neg c]
    rcases r with v | e
    · cases hr.1
    · exact (Except.error.inj hr).symm

end Refine.RangeKeys
