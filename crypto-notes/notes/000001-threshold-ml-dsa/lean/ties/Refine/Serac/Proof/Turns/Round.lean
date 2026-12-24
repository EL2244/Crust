import Refine.Serac.Proof.Turns.Lifts
/-! # A round around a turn -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.SeedEngine.Batch.Build (vec)
open Turn
variable {α : Type} {r : run.Run}

/-- A refusal or a pass as the code gives it. -/
def answer : Except Abort Unit → core.result.Result Unit Abort
  | .ok _ => .Ok ()
  | .error e => .Err e
theorem pair_eq {α β γ : Type} (f : α → β → γ) (p : α × β) : Std.uncurry f p = f p.1 p.2 := by cases p; rfl
theorem to_vec64 (s : Slice U64) : alloc.slice.Slice.to_vec core.clone.CloneU64 s ⦃ v => v.val = s.val ⦄ := by
  step as ⟨v, e⟩
  rw [e]; rfl
theorem index_get {T : Type} [Inhabited T] {v : alloc.vec.Vec T} {i : Usize} (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val]! := cell_eq (by simp [h])
theorem array_get {T : Type} [Inhabited T] {N : Usize} {v : Array T N} {i : Usize} (h : i.val < N.val) :
    Array.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (show Array.index_usize v i ⦃ y => y = v.val[i.val]! ⦄ by
    step as ⟨y, e⟩
    rw [e, getElem!_pos])
  rw [e, hy]
theorem slice_get {T : Type} [Inhabited T] {v : Slice T} {i : Usize} (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (show Slice.index_usize v i ⦃ y => y = v.val[i.val]! ⦄ by
    step as ⟨y, e⟩
    rw [e, getElem!_pos])
  rw [e, hy]
theorem giveRing_some {m h w n x z} (e : giveRing m h w n x r = some z) : IsSmall r.small m ∧ 1 ≤ h ∧ h < 64 ∧ z.1 = .ok () ∧ z.2.plan = r.plan ∧
    z.2.done = r.done := by
  obtain ⟨_, h0, e⟩ := (reads_look _).bind e
  cases look_some h0
  obtain ⟨a, e⟩ := need_bind e
  obtain ⟨rfl, -⟩ := give_some e
  exact ⟨a.1, a.2.2.1, a.2.2.2, rfl, rfl, rfl⟩
/-- Item y lies among the items of its slot, and this slot is in use. -/
theorem seat_lt {κ count y : ℕ} (h1 : 1 ≤ κ) (h : y < count) :
    y / κ < ((List.range count).filter (· % κ = y % κ)).length ∧ y % κ < min κ count := by
  refine ⟨?_, lt_min (Nat.mod_lt _ h1) ((Nat.mod_le _ _).trans_lt h)⟩
  have sub : ((List.range (y / κ + 1)).map (y % κ + κ * ·)).Subperm ((List.range count).filter (· % κ = y % κ)) := by
    refine List.subperm_of_subset (List.nodup_range.map fun a b e => Nat.eq_of_mul_eq_mul_left h1 (Nat.add_left_cancel e)) fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := Nat.mul_le_mul_left κ (Nat.lt_succ_iff.1 (List.mem_range.1 hi))
    have := Nat.mod_add_div y κ
    simp; omega
  simpa using sub.length_le
theorem round_cases [seed_engine.Ext] {turn : Turn Unit} {k reply a} (e : round turn r k reply = ok (some a)) :
    (∃ err s, run.Run.take r k reply = ok (.Err err, s) ∧ a = (.Err err, s)) ∨ ∃ u s z, run.Run.take r k reply = ok (.Ok u, s) ∧ turn s = some z ∧
      match z.1 with
      | .error err => run.Run.stop z.2 = ok a.2 ∧ a.1 = .Err err
      | .ok _ => run.Run.send z.2 k = ok a := by
  obtain ⟨⟨o, s⟩, e1, e⟩ := NunatakCores.Proof.bind_ok e
  cases o with
  | Err err => exact .inl ⟨err, s, e1, (Option.some.inj (Result.ok_injective e)).symm⟩
  | Ok u =>
    refine .inr ⟨u, s, ?_⟩
    dsimp only at e
    cases ht : turn s with
    | none => rw [ht] at e; cases Result.ok_injective e
    | some z =>
      refine ⟨z, e1, rfl, ?_⟩
      rw [ht] at e
      obtain ⟨_ | _, s'⟩ := z <;> obtain ⟨y, f, g⟩ := NunatakCores.Proof.bind_ok e <;> cases Option.some.inj (Result.ok_injective g)
      · exact ⟨f, rfl⟩
      · exact f
theorem pass_cases {read : Turn α} {reply a} (e : pass read r reply = ok (some a)) :
    (∃ err s, run.Run.finish r reply = ok (.Err err, s) ∧ a = .error err) ∨
      ∃ d s z, run.Run.finish r reply = ok (.Ok d, s) ∧ read s = some z ∧ a = z.1.map (d, ·) := by
  obtain ⟨⟨o, s⟩, e1, e⟩ := NunatakCores.Proof.bind_ok e
  cases o with
  | Err err => exact .inl ⟨err, s, e1, (Option.some.inj (Result.ok_injective e)).symm⟩
  | Ok d =>
    obtain ⟨z, f, g⟩ := Option.map_eq_some_iff.1 (Result.ok_injective e)
    exact .inr ⟨d, s, z, e1, f, g.symm⟩

end Refine.Serac.Proof
