import Refine.SeedEngineFirm.Proof.Prove.Rows
/-! # Ranges, tests of equality and joined bits -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
variable {α : Type}
theorem slice_mut (v : Slice α) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ v ⦃ s back => s.val = (v.val.drop a.val).take (b.val - a.val) ∧
      ∀ s' : Slice α, s'.val.length = b.val - a.val → (back s').val = v.val.take a.val ++ s'.val ++ v.val.drop b.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v h hb) ?_
  rintro ⟨s, back⟩ ⟨e, -, eb⟩
  refine ⟨e, fun s' ls => ?_⟩
  have : (back s').val = v.val.setSlice! a.val s'.val := by rw [eb s']; simp
  have m : min s'.val.length (v.val.length - a.val) = s'.val.length := by omega
  rw [this]
  simp only [List.setSlice!, m, List.take_length]
  rw [ls, show a.val + (b.val - a.val) = b.val by omega]
theorem vec_mut (v : alloc.vec.Vec α) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) v ⟨a, b⟩ ⦃ s back =>
      s.val = (v.val.drop a.val).take (b.val - a.val) ∧
      ∀ s' : Slice α, s'.val.length = b.val - a.val → (back s').val = v.val.take a.val ++ s'.val ++ v.val.drop b.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (slice_mut v.slice a b h hb) ?_
  rintro ⟨s, back⟩ ⟨e, eb⟩
  exact (spec_ok _).2 ⟨e, eb⟩
theorem getD_splice (l s : List R) {a b : ℕ} (hb : b ≤ l.length) (h : a ≤ b) (hs : s.length = b - a) (n : ℕ) :
    (l.take a ++ s ++ l.drop b).getD n 0 = if a ≤ n ∧ n < b then s.getD (n - a) 0 else l.getD n 0 := by
  have la : (l.take a).length = a := by simp; omega
  by_cases c : n < a
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega), getD_take, if_pos c, if_neg (by omega)]
  by_cases c' : n < b
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega), la, if_pos (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), getD_drop, if_neg (by omega)]
    congr 1; simp; omega
theorem clone_vec (I : core.clone.Clone α) (h : ∀ a, I.clone a = ok a) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone I v ⦃ r => r = v ⦄ :=
  spec_bind (Slice.clone_spec fun x _ => h x) fun s e => (spec_ok _).2 (by rw [← e])
theorem all_eq (f : α × α → Result Bool) (h : ∀ a b, f (a, b) ⦃ r => (r = true ↔ a = b) ⦄) :
    ∀ l l' : List α, l.length = l'.length → List.allM f (l.zip l') ⦃ r => (r = true ↔ l = l') ⦄
  | [], [], _ => by simp [List.allM, pure]
  | a :: l, b :: l', e => by
    rw [List.zip_cons_cons, List.allM]
    refine spec_bind (h a b) fun c hc => ?_
    cases c with
    | true => exact spec_mono (all_eq f h l l' (by simpa using e)) fun r hr => by simp [hr, hc.1 rfl]
    | false => exact (spec_ok _).2 (by have := mt hc.2 (by simp); simp [this])
theorem vec_eq (I : core.cmp.PartialEq α α) (h : ∀ a b, I.eq a b ⦃ r => (r = true ↔ a = b) ⦄) (v w : alloc.vec.Vec α) :
    alloc.vec.partial_eq.PartialEqVec.eq I v w ⦃ r => (r = true ↔ v.val = w.val) ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · next e => exact all_eq _ h _ _ e
  · next e => exact (spec_ok _).2 ⟨nofun, fun k => absurd (congrArg List.length k) e⟩
theorem array_eq' {N : Usize} (I : core.cmp.PartialEq α α) (h : ∀ a b, I.ne a b ⦃ r => (r = true ↔ a ≠ b) ⦄) (v w : Array α N) :
    core.array.equality.PartialEqArray.eq I v w ⦃ r => (r = true ↔ v.val = w.val) ⦄ := by
  unfold core.array.equality.PartialEqArray.eq
  rw [if_pos (by simp)]
  exact all_eq _ (fun a b => spec_bind (h a b) fun c hc => (spec_ok _).2 (by simp [hc])) _ _ (by simp)
theorem nats_inj {ty} {a b : List (UScalar ty)} : nats a = nats b ↔ a = b :=
  (List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq).eq_iff
theorem or_zero (a b : U64) : (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by rw [UScalar.val_or, Nat.or_eq_zero_iff]
/-- A loop that joins bits. -/
theorem any_loop (body : Span × U64 → Result (ControlFlow (Span × U64) U64)) (p : ℕ → Prop) (b : Usize) (s : U64)
    (hs : ∀ (i : Usize) it it' x, i.val < b.val → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ v, r = cont (it', x ||| v) ∧ (v.val = 0 ↔ p i.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => (r.val = 0 ↔ s.val = 0 ∧ ∀ j < b.val, p j) ⦄ := by
  refine index_loop body (fun k x => x.val = 0 ↔ s.val = 0 ∧ ∀ j < k, p j) _ _ b s (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e g
    refine spec_mono (hs i it it' x hi e) ?_
    rintro _ ⟨v, rfl, hv⟩
    exact ⟨_, rfl, by rw [or_zero, g, hv, Nat.forall_lt_succ_right, and_assoc]⟩
  · intro it it' x e g
    exact spec_mono (hd it it' x e) fun r h => ⟨x, h, g⟩
theorem place_lt' {a b n m : ℕ} (ha : a < n) (hb : b < m) : a * m + b < n * m := by nlinarith
theorem place_div {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a ∧ (a * m + b) % m = b :=
  ⟨by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero], by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩

end Refine.SeedEngineFirm.Prove
