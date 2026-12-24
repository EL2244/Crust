import Refine.SeedEngine.Statement.Sealed
import Refine.SeedEngine.Proof.Ended
/-! # δ and the own key of sealed keys

Refine/SeedEngine/Proof/Sealed proves the same, but its imports bring the names of the set-up, which clash with names of this tie. -/
noncomputable section
namespace Refine.Frazil.Proof.Keys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Seal Store
variable {k : keys.Keys} {s : sealed.Hedge} {on : Option family.Family}

/-- The keys with no seal. -/
abbrev bare (k : keys.Keys) : keys.Keys := { k with «seal» := none }
theorem who_eq (k : keys.Keys) : bytes [UScalar.cast .U8 k.me] ++ bytes k.«name».val = who k := by
  rw [who, ← le_mod 1, ← show (UScalar.cast .U8 k.me).val = k.me.val % 256 ^ 1 from UScalar.cast_val_eq .., le_one]; rfl
theorem put_marks_spec (W : Words64) (out : alloc.vec.Vec U8) (hn : k.terms.n.val ≤ 31) (h : s.marks.val.length = k.terms.n.val)
    (ho : out.val.length < 2 ^ 60) : sealed.put_marks k s out ⦃ r => bytes r.val = bytes out.val ++ marks k s ⦄ := by
  have big := usize_max W
  unfold sealed.put_marks sealed.put_marks_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec U8) => r.val.length ≤ out.val.length + 64 * i ∧
    bytes r.val = bytes out.val ++ (((s.marks.val.map (bytes ·.val)).take i).eraseIdx k.me.val).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' x hl e ⟨h1, h2⟩
    simp only [sealed.put_marks_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    have next := erase_next (s.marks.val.map (bytes ·.val)) l.val k.me.val (by simp; omega)
    split
    · have ne : l.val ≠ k.me.val := by scalar_tac
      step as ⟨a, ha⟩
      step with extend_spec x a.to_slice (by simp; omega) as ⟨y, hy⟩
      exact ⟨_, rfl, by simp [hy]; omega, by rw [next, if_neg ne, hy, bytes_append, h2, ha]; simp⟩
    · have : l.val = k.me.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [next, if_pos this, List.append_nil, h2]⟩
  · rintro it it' x e ⟨-, h2⟩
    simp only [sealed.put_marks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [h])] at h2⟩
theorem body_bare (W : Words64) (h : FitBy on (bare k)) : keys.Keys.body k = keys.Keys.body (bare k) := by
  have : keys.Keys.stored_bytes k ⦃ _ => True ⦄ := by
    have := usize_max W
    have : k.terms.n.val ≤ 31 ∧ k.seeds.val.length ≤ 2 ^ 31 ∧ k.covers.val.length ≤ 2 ^ 31 := sizes' (k := bare k) h
    have : k.me.val < k.terms.n.val := h.me
    have tail : keys.TAIL.val = 193 := by unfold keys.TAIL; rfl
    unfold keys.Keys.stored_bytes
    rw [sealed_eq, bind_tc_ok]
    split <;> step*
  obtain ⟨a, ea, -⟩ := spec_imp_exists this
  obtain ⟨b, eb, -⟩ := spec_imp_exists (stored_bytes_spec' W _ h)
  unfold keys.Keys.body keys.Keys.written
  rw [ea, eb, bind_tc_ok, bind_tc_ok]
  rfl
theorem delta_spec (W : Words64) (h : FitBy on (bare k)) (m : Marked k) (e : k.«seal» = some s) :
    keys.Keys.digest k ⦃ r => bytes r.val.val = delta k ⦄ := by
  have big := usize_max W
  have hn : k.terms.n.val ≤ 31 := (sizes' h).1
  unfold keys.Keys.digest
  simp only [e, body_bare W h]
  step with body_spec W _ h as ⟨a, ha⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with sealed_spec as ⟨z, hz⟩
  simp only [whole, bind_tc_ok]
  unfold sealed.digest
  step as ⟨i, _⟩
  step as ⟨j, _⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    lift, bind_tc_ok, uncurry_apply_pair]
  step with short_spec s.key "seed-engine/print-mark" _ (by unfold Label; decide) as ⟨b, hb⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 j) b.to_slice (by simp; omega) as ⟨v, hv⟩
  step with put_marks_spec W v hn ((m s e).trans h.pairs) (by simp [hv]) as ⟨u, hu⟩
  step with digest_spec "seed-engine/sealed-form" _ (by unfold Label; decide) as ⟨d, hd⟩
  rw [hd, Deal.joined_two, deref_val, hu, hv, to_slice_val, hz, deref_val, deref_val, ha, delta, e, Option.elim_some, ← who_eq, List.append_assoc]
  simp [hb, Deal.joined_two, sealOf, storedBody, laidOut]
theorem engine_own (k : keys.Keys) (g : Array U8 64#usize) : sealed.Keys.own k g ⦃ r => r.map (bytes ·.val.val) =
    k.«seal».map fun s => short (bytes s.key.val) "seed-engine/own" (who k ++ bytes g.val) ⦄ := by
  unfold sealed.Keys.own
  cases k.«seal» with
  | none => simp
  | some s =>
    simp only [lift, bind_tc_ok, zeroize.Zeroizing.new]
    step with short_spec s.key "seed-engine/own" _ (by unfold Label; decide) as ⟨a, ha⟩
    simp [ha, ← who_eq, joined, Rust.parts]

end Refine.Frazil.Proof.Keys
