import Aggregate.Circuit.Statement.Fidelity.Value
import Refine.Aggregate.Proof.Load.Kind
import Rust.AggregateVerify.Funs.SystemsSystem
open aggregate_verify.systems.pinned aggregate_verify.systems.system.System4

namespace Refine.Aggregate.Load.Sys
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify Refine.Aggregate.Load Refine.Aggregate.Packed
open Aggregate.Iop.Fields (K E2 E4)

@[simp] theorem opt_ok {α ε : Type} (x : α) : core.result.Result.ok (.Ok x : core.result.Result α ε) = ok (some x) := rfl
@[simp] theorem opt_err {α ε : Type} (e : ε) : core.result.Result.ok (.Err e : core.result.Result α ε) = ok none := rfl
@[simp] theorem branch_some {α : Type} (x : α) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) = ok (.Continue x) := rfl
@[simp] theorem branch_none {α : Type} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option α) = ok (.Break none) := rfl
@[simp] theorem residual_none {α : Type} :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual α none = ok none := rfl

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem castSmall {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by omega) ?_))
  cases System.Platform.numBits_eq <;> simp [*]

theorem kinds_named_spec (codes : Slice (U64 × Array U64 8#usize)) :
    kinds_named codes ⦃ r => ∀ c ∈ codes.val.head?, c.1.val = 2 →
      ∃ z, r.val.head? = some (some z) ∧ z.val = 0 ⦄ := by
  unfold kinds_named kinds_named_loop
  refine Table.range_loop _ codes.val.length (fun i (s : alloc.vec.Vec (Option Usize)) => s.val.length = i ∧
    (0 < i → ∀ c ∈ codes.val.head?, c.1.val = 2 → ∃ z, s.val.head? = some (some z) ∧ z.val = 0)) _ _ _ (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    simp only [kinds_named_loop.body, e, bind_tc_ok]
    have := codes.property
    step as ⟨x, y, hx⟩
    have keep : ∀ o, (i.val = 0 → x.val = 2 → ∃ z : Usize, o = some z ∧ z.val = 0) → ∀ c ∈ codes.val.head?,
        c.1.val = 2 → ∃ z, (s.val ++ [o]).head? = some (some z) ∧ z.val = 0 := by
      intro o ho c hc h
      rcases Nat.eq_zero_or_pos i.val with z | z
      · have hs : s.val = [] := List.eq_nil_of_length_eq_zero (by omega)
        have : c = (x, y) := by
          rw [hx]; simp only [z]; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hc
          exact (Option.some.inj hc).symm
        obtain ⟨u, rfl, hu⟩ := ho z (by rw [← h, this])
        exact ⟨u, by simp [hs], hu⟩
      · obtain ⟨u, hu, hu'⟩ := h2 z c hc h
        exact ⟨u, by cases hh : s.val <;> simp_all, hu'⟩
    split
    · step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨s1, hs⟩
      refine ⟨_, rfl, by simp [hs, h1], fun _ => hs ▸ keep _ fun _ h => ⟨b, rfl, ?_⟩⟩
      rw [hb, castUsize _ (by scalar_tac)]; omega
    · step as ⟨s1, hs⟩
      exact ⟨_, rfl, by simp [hs, h1], fun _ => hs ▸ keep _ fun _ h => by scalar_tac⟩
  · rintro it s e ⟨h1, h2⟩
    simp only [kinds_named_loop.body, e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, fun c hc => h2 ?_ c hc⟩
    cases hh : codes.val <;> simp_all

theorem class_from_spec (codes : Slice (U64 × Array U64 8#usize)) (bound : U64) :
    class_from codes bound ⦃ _ => True ⦄ := by
  unfold class_from class_from_loop
  refine loop.spec_decr_nat (fun it => codes.val.length - it.start.val) (fun it => it.end.val = codes.val.length)
    _ _ _ ?_ (by simp)
  intro it h
  unfold class_from_loop.body
  by_cases hi : it.start.val < it.end.val
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it hi)
    simp only [e, bind_tc_ok]
    step as ⟨x, y, _⟩
    split
    · simp
    · simp only [spec_ok]; exact ⟨by rw [e2, h], by omega⟩
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    simp [e]

def FitsAt (w : List U64) : Prop :=
  Keccak.Fits ⟨w[0]!.val, w[1]!.val, w[2]!.val, w[3]!.val, w[4]!.val, w[5]!.val, w[6]!.val, w[7]!.val⟩

theorem kinds5_spec (kw : Slice (alloc.vec.Vec U64)) (v : alloc.vec.Vec U64) (hv : kw.val = [v]) (st : layout.Stack)
    (hm : st.m_max.val ≤ 30) (hf : FitsAt v.val) : params_of kw st ⦃ r => OkThen r fun ks =>
      ∃ k, ks.val = [k] ∧ absKind k = kindOfWords (v.val.map (·.val)) ⦄ := by
  unfold params_of params_of_loop
  refine exit_loop _ 1 (fun i (s : alloc.vec.Vec outer.params.Params) => if i = 0 then s.val = [] else
    ∃ k, s.val = [k] ∧ absKind k = kindOfWords (v.val.map (·.val))) _ _ _ (by simp [hv]) (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hI
    have z : i.val = 0 := by omega
    rw [if_pos z] at hI
    simp only [params_of_loop.body, e, bind_tc_ok]
    have : kw.length = 1 := by simp [hv]
    step as ⟨x, hx⟩
    obtain rfl : x = v := by simpa [hv, z] using hx
    refine spec_bind (Kind.from_words_spec (alloc.vec.Vec.deref x) st hm (by rw [deref_val]; exact hf)) ?_
    rintro (k | er) hk
    · simp only [branch_ok, bind_tc_ok]
      step as ⟨s1, hs⟩
      refine .inl ⟨_, rfl, ?_⟩
      rw [if_neg (by omega)]
      exact ⟨k, by simp [hs, hI], deref_val x ▸ hk k rfl⟩
    · simp
  · intro it s e hI
    simp only [params_of_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by simpa using hI⟩

end Refine.Aggregate.Load.Sys
