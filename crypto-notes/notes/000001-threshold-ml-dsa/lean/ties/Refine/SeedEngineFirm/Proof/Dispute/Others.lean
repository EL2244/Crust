import Refine.SeedEngineFirm.Proof.Dispute.Cache
import Refine.SeedEngineFirm.Proof.Vectors.InSlot
import Refine.SeedEngine.Proof.Relay.Codes
import Refine.SeedEngine.Proof.Short.Bytes
import Refine.SeedEngine.Proof.Lam.Base
import Refine.SeedEngineFirm.Proof.Pads
import Refine.SeedEngineFirm.Proof.Plans.Offsets
/-! # Calls on plans and pads that the search makes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

theorem nats_get {ty} {l : List (UScalar ty)} {k : ℕ} (h : k < l.length) : (nats l)[k]! = l[k].val := by
  rw [getElem!_pos (nats l) k (by simpa using h)]; simp [nats]
theorem bang_mem {α} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := getElem!_pos l i h ▸ List.getElem_mem h
theorem slice_at {α} [Inhabited α] {s : Slice α} {l} (e : s.val = l) (i : Usize) (h : i.val < l.length) :
    Slice.index_usize s i ⦃ x => x = l[i.val]! ⦄ := by
  subst e; exact spec_mono (Slice.index_usize_spec s i h) fun x e => by rw [e, getElem!_pos s.val _ h]
theorem zipIdx_eq {α} [Inhabited α] (l : List α) : l.zipIdx = (List.range l.length).map fun i => (l[i]!, i) :=
  List.ext_getElem (by simp) fun i h _ => by
    rw [List.getElem_map, List.getElem_range, getElem!_pos l i (by simpa using h), List.getElem_zipIdx, Nat.zero_add]
theorem filter_succ (p : ℕ → Bool) (k : ℕ) : (List.range (k + 1)).filter p = (List.range k).filter p ++ if p k then [k] else [] := by
  rw [List.range_succ, List.filter_append]; cases e : p k <;> simp [e]
theorem flatMap_filter {α β} (p : α → Prop) [DecidablePred p] (f : α → List β) (l : List α) :
    (l.flatMap fun a => if p a then f a else []) = (l.filter (p ·)).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih, List.filter_cons]; by_cases c : p a <;> simp [c]
theorem wipes8 : Polys.Wipes (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) := Polys.wipes_blanket ⟨_, rfl⟩
theorem wipes32 : Polys.Wipes (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) := Polys.wipes_blanket ⟨_, rfl⟩
theorem wipes_vec {α} {z : zeroize.Zeroize α} (h : Polys.Wipes z) : Polys.Wipes (alloc.vec.Vec.Insts.ZeroizeZeroize z) := fun a => by
  obtain ⟨b, e, -⟩ := spec_imp_exists (h.vec a)
  exact ⟨b, e⟩
theorem class_of_eq (ring : Ring) : program.firm.class ring = ok (classAt ring) := by cases ring <;> rfl
theorem classNo_at (ring : Ring) : classNo (classAt ring) = classOf ring := by cases ring <;> rfl
theorem classAt_inj {r r' : Ring} : classAt r = classAt r' ↔ classOf r = classOf r' :=
  ⟨fun h => by rw [← classNo_at, h, classNo_at], fun h => by rw [classAt, h, classAt]⟩
theorem classAt_bits {r : Ring} : classAt r = .Bits ↔ classOf r = 0 := classAt_inj (r' := .Bit)
theorem units_spec (n : Usize) : firm.pads.units n ⦃ r => r.val = units n.val ⦄ :=
  spec_mono (core.num.Usize.div_ceil_spec n 16#usize (by simp)) fun r h => by simpa [units, upto] using h
theorem small_deg {P : Plan} (h : Valid P.terms) : keys.Terms.small P.terms ⦃ e => e.m.val = deg P ⦄ :=
  spec_mono (small_spec _ h) fun _ e => e.2.1
/-- A value from its units. -/
theorem unit_value (W : Words64) (s : Slice U32) (n i gap : Usize) (h : ∀ x ∈ s.val, x.val < 2 ^ 16) (hi : i.val < 2 ^ 32) (hg : gap.val < 2 ^ 32)
    (hl : (if 16 < n.val then if gap.val = 0 then 2 * i.val + 1 else i.val + gap.val else i.val) < s.val.length) :
    firm.pads.value s n i gap ⦃ r => r.val = if 16 < n.val then
      (if gap.val = 0 then (nats s.val)[2 * i.val]! + (nats s.val)[2 * i.val + 1]! * 2 ^ 16
        else (nats s.val)[i.val]! + (nats s.val)[i.val + gap.val]! * 2 ^ 16) else (nats s.val)[i.val]! ⦄ := by
  have M := umax W
  unfold firm.pads.value
  refine spec_bind (Pₘ := fun r => r.1.val = (if gap.val = 0 then 2 * i.val else i.val) ∧
    r.2.val = if gap.val = 0 then 2 * i.val + 1 else i.val + gap.val) ?_ ?_
  · split
    · next c => have c : gap.val = 0 := by rw [c]; rfl
                step*
    · next c => have c : gap.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
                step*
                simp [*]
  rintro ⟨low, high⟩ ⟨e1, e2⟩
  dsimp only at e1 e2 ⊢
  split
  · next c =>
    have c : 16 < n.val := c
    rw [if_pos c] at hl ⊢
    have h1 : low.val < s.val.length := by split_ifs at * <;> omega
    have h2 : high.val < s.val.length := by split_ifs at * <;> omega
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨z, hz⟩
    step as ⟨z', hz'⟩
    step as ⟨y, hy⟩
    have b1 := h a (ha ▸ List.getElem_mem _)
    have b2 := h z (hz ▸ List.getElem_mem _)
    have : y.val = z.val * 2 ^ 16 := by
      rw [hy, hz', Nat.shiftLeft_eq, U64.size, U64.numBits]
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega
    rw [Scalar.or_high (k := 16) (v := z.val) (by rw [ha']; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega) this]
    have : a'.val = a.val := by rw [ha']; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega
    rw [this, ha, hz, ← nats_get h1, ← nats_get h2, e1, e2]
    split_ifs <;> rfl
  · next c =>
    have c : ¬ 16 < n.val := c
    rw [if_neg c] at hl ⊢
    step as ⟨a, ha⟩
    have b1 := h a (ha ▸ List.getElem_mem _)
    rw [nats_get hl, ← ha]
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega

end Refine.SeedEngineFirm.Dispute
