import Refine.Aggregate.Proof.Tests.Base
open aggregate_verify.api.message

namespace Refine.Aggregate.Load.Tie
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Codes aggregate_verify Refine.Aggregate.Messages ControlFlow

def PoolOk (pool : List Message) : Prop := ∀ m ∈ pool, MessageOk m
def Within (n : ℕ) (l : List Usize) : Prop := ∀ x ∈ l, x.val < n

@[step] theorem test_bytes_spec : messages.tie_bytes ⦃ _ => True ⦄ := by
  unfold messages.tie_bytes messages.tie_bytes_loop
  refine range_loop _ 340#usize (fun _ _ => True) _ ?_ ?_ _ _ trivial
  · intro i it it' s hi _ e
    unfold messages.tie_bytes_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have : i.val < 340 := hi
    step*
  · intro it it' s k _ _ e
    unfold messages.tie_bytes_loop.body
    dsimp only; rw [e]; simp

@[step] theorem counting_spec (b : Array U8 340#usize) (f len : Usize) (h2 : 2 ≤ len.val) (h : f.val + len.val ≤ 340) :
    messages.counting b f len ⦃ r => ∀ m, r = some m → MessageOk m ∧ m.len.val = len.val ⦄ := by
  unfold messages.counting
  step as ⟨s, hs⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨t, ht, ht'⟩
  refine spec_bind (new_ok s t) fun r hr => ?_
  cases r with
  | Ok m =>
    obtain ⟨a, b⟩ := hr m rfl
    simp only [core.result.Result.ok, spec_ok, Option.some.injEq]
    rintro _ rfl
    refine ⟨a, ?_⟩
    have : s.length = 0 := by simp [hs, Std.Array.empty]
    scalar_tac
  | Err e => simp [core.result.Result.ok]

@[step] theorem listed_spec (pool : Slice Message) (a : Slice Usize) (hp : PoolOk pool.val)
    (ha : Within pool.length a.val) (hn : a.length < 2 ^ 15) :
    messages.listed pool a ⦃ l => MessageListOk l ∧ l.count.val = a.length ⦄ := by
  unfold messages.listed messages.listed_loop
  step as ⟨l0, h0⟩
  refine spec_bind (range_loop _ a.len (fun k l => ∃ R, Building (packedOf l) R ∧ R.length = k ∧ k ≤ a.length)
    (fun l => ∃ R, Building (packedOf l) R ∧ R.length = a.length) ?_ ?_ _ _ ⟨[], h0 ▸ building_empty, rfl, by simp⟩) ?_
  · rintro i it it' l hi ⟨R, hB, hR, -⟩ e
    unfold messages.listed_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < a.length := by scalar_tac
    step as ⟨x, hx⟩
    have hx' : x.val < pool.length := ha x (by rw [hx]; exact List.getElem_mem _)
    step as ⟨m, hm⟩
    refine spec_bind (add_spec l m a.len R hB (by omega) (hp m (by rw [hm]; exact List.getElem_mem _)) (by scalar_tac))
      fun y hy => (spec_ok _).2 (.inl ⟨y, rfl, _, hy, by simp [hR], by omega⟩)
  · rintro it it' l k hk ⟨R, hB, hR, hle⟩ e
    unfold messages.listed_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, R, hB, by scalar_tac⟩
  · rintro l ⟨R, hB, hR⟩
    step as ⟨y, hy⟩
    have := listedOk_of (hy ▸ hB.ended)
    exact ⟨this.1, by rw [← listOf_length, this.2, hR]⟩

@[step] theorem flat_spec (all : Slice (Array U64 7#usize)) (h : all.length ≤ 4) :
    messages.flat all ⦃ _ => True ⦄ := by
  unfold messages.flat messages.flat_loop
  refine range_loop _ all.len (fun k v => v.val.length = 7 * k) _ ?_ ?_ _ _ (by simp)
  · intro i it it' v hi hv e
    unfold messages.flat_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have : i.val < all.length := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have : s.val.length = 7 := by simp [hs]
    refine spec_bind (Table.extend_spec _ v s (fun _ => rfl) (by scalar_tac)) fun y hy =>
      (spec_ok _).2 (.inl ⟨y, rfl, by rw [hy, List.length_append]; omega⟩)
  · intro it it' s k _ _ e
    unfold messages.flat_loop.body
    dsimp only; rw [e]; simp

@[step] theorem full_spec (indices : Usize) (h : indices.val < 2 ^ 15) :
    messages.full indices ⦃ v => v.val.length = indices.val ∧ Within 133 v.val ⦄ := by
  unfold messages.full messages.full_loop
  refine range_loop _ indices (fun k v => v.val.length = k ∧ k ≤ indices.val ∧ Within 133 v.val) _ ?_ ?_ _ _
    ⟨by simp, by simp, by simp [Within]⟩
  · rintro i it it' v hi ⟨h1, -, h2⟩ e
    unfold messages.full_loop.body messages.MADE
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨a, ha⟩
    have : (if a < 3#usize then i % 13#usize else ok 0#usize : Result Usize) ⦃ b => b.val ≤ i.val ⦄ := by
      split
      · step as ⟨b, hb⟩
        rw [hb]; exact Nat.mod_le _ _
      · simp
    refine spec_bind this fun b hb => ?_
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨w, hw⟩
    refine .inl ⟨w, rfl, by simp [hw, h1], by omega, fun x hx => ?_⟩
    rw [hw] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h2 x hx
    · rw [List.mem_singleton.1 hx, hd]; exact Nat.mod_lt _ (by decide)
  · rintro it it' v k hk ⟨h1, h2, h3⟩ e
    unfold messages.full_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, h3⟩

@[step] theorem upto_spec (a : alloc.vec.Vec Usize) (pool : Slice Message) (most : Usize)
    (hp : PoolOk pool.val) (ha : Within pool.length a.val) (hn : a.val.length ≤ 1) (hl : pool.length = 133)
    (h0 : a.val ≠ [] ∨ ∃ m ∈ pool.val[0]?, 48 ≤ m.len.val ∧ m.len.val ≤ most.val) :
    messages.upto a pool most ⦃ v => v.val ≠ [] ∧ v.val.length ≤ 134 ∧ Within pool.length v.val ⦄ := by
  unfold messages.upto messages.upto_loop
  refine range_loop _ pool.len (fun k v => v.val.length ≤ 1 + k ∧ k ≤ 133 ∧ Within pool.length v.val ∧
    (v.val ≠ [] ∨ k = 0 ∧ ∃ m ∈ pool.val[0]?, 48 ≤ m.len.val ∧ m.len.val ≤ most.val)) _ ?_ ?_ _ _
    ⟨by simpa using hn, by simp, ha, h0.imp id fun h => ⟨rfl, h⟩⟩
  · rintro i it it' v hi ⟨h1, -, h2, h3⟩ e
    unfold messages.upto_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < pool.length := by scalar_tac
    step as ⟨m, hm⟩
    refine spec_bind (mprime_spec m (hp m (by rw [hm]; exact List.getElem_mem _))) fun s ⟨_, hs⟩ => ?_
    have keep : ¬ (48 ≤ m.len.val ∧ m.len.val ≤ most.val) → v.val.length ≤ 1 + (i.val + 1) ∧ i.val + 1 ≤ 133 ∧
        Within pool.length v.val ∧ (v.val ≠ [] ∨ i.val + 1 = 0 ∧
          ∃ m ∈ pool.val[0]?, 48 ≤ m.len.val ∧ m.len.val ≤ most.val) := fun hn => by
      refine ⟨by omega, by omega, h2, .inl ?_⟩
      rcases h3 with h3 | ⟨z, m', hm', h3⟩
      · exact h3
      · refine absurd ?_ hn
        have : pool.val[0]? = some m := by rw [hm]; simp [z]
        rw [Option.mem_def, this, Option.some.injEq] at hm'
        exact hm' ▸ h3
    split
    · split
      · step as ⟨w, hw⟩
        refine .inl ⟨w, rfl, by simp [hw]; omega, by omega, fun x hx => ?_, .inl (by simp [hw])⟩
        rw [hw] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h2 x hx
        · rw [List.mem_singleton.1 hx]; exact hi'
      · exact (spec_ok _).2 (.inl ⟨_, rfl, keep (by scalar_tac)⟩)
    · exact (spec_ok _).2 (.inl ⟨_, rfl, keep (by scalar_tac)⟩)
  · rintro it it' v k hk ⟨h1, h2, h3, h4⟩ e
    unfold messages.upto_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by omega, h3⟩
    rcases h4 with h4 | ⟨z, -⟩
    · exact h4
    · scalar_tac

@[step] theorem made_spec (b : Array U8 340#usize) : messages.made b ⦃ r => ∀ v, r = some v →
    v.val.length = 133 ∧ PoolOk v.val ∧ ∃ m ∈ v.val[0]?, m.len.val = 48 ⦄ := by
  unfold messages.made messages.made_loop messages.MADE
  refine range_loop _ 133#usize (fun k v => v.val.length = k ∧ k ≤ 133 ∧ PoolOk v.val ∧
    (k = 0 ∨ ∃ m ∈ v.val[0]?, m.len.val = 48)) _ ?_ ?_ _ _ ⟨by simp, by simp, by simp [PoolOk], .inl rfl⟩
  · rintro i it it' v hi ⟨h1, -, h2, h3⟩ e
    unfold messages.made_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < 133 := hi
    step as ⟨a, ha⟩
    have ha' : a.val < 7 := by rw [ha]; exact Nat.mod_lt _ (by decide)
    step as ⟨n, hn⟩
    have hl : 2 ≤ n.val ∧ n.val ≤ 207 ∧ (i.val = 0 → n.val = 48) := by
      have : ∀ j < 7, 2 ≤ messages.LENGTHS.val[j]!.val ∧ messages.LENGTHS.val[j]!.val ≤ 207 ∧
          (j = 0 → messages.LENGTHS.val[j]!.val = 48) := by
        unfold messages.LENGTHS; intro j hj; interval_cases j <;> simp
      have := this a.val ha'
      rw [getElem!_pos _ _ (by simpa using ha'), ← hn] at this
      exact ⟨this.1, this.2.1, fun z => this.2.2 (by rw [ha, z])⟩
    refine spec_bind (counting_spec b i n hl.1 (by omega)) fun o ho => ?_
    cases o with
    | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    | some m =>
      obtain ⟨m1, m2⟩ := ho m rfl
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      step as ⟨w, hw⟩
      refine .inl ⟨w, rfl, by simp [hw, h1], by omega, fun x hx => ?_, .inr ?_⟩
      · rw [hw] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h2 x hx
        · rw [List.mem_singleton.1 hx]; exact m1
      · rcases h3 with z | ⟨m', hm', h3⟩
        · have : v.val = [] := List.length_eq_zero_iff.1 (by omega)
          exact ⟨m, by simp [hw, this], by rw [m2, hl.2.2 z]⟩
        · refine ⟨m', ?_, h3⟩
          rw [hw, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm').1]
          exact hm'
  · rintro it it' v k hk ⟨h1, h2, h3, h4⟩ e
    unfold messages.made_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have : 133 ≤ k := hk
    refine (spec_ok _).2 ⟨_, rfl, fun v' e => ?_⟩
    cases e
    exact ⟨by omega, h3, h4.resolve_left (by omega)⟩

end Refine.Aggregate.Load.Tie
