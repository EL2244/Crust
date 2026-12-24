import Refine.LargeEngine.Proof.Framed.Bits
import Refine.LargeEngine.Proof.Framed.Residues
/-! # A new frame -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {F : Frame} {ρ : Ring}

theorem clear_spec (v : alloc.vec.Vec (Usize × Usize)) (left : alloc.vec.Vec U8) {n w : ℕ} (hl : left.val.length = n)
    (hv : ∀ y ∈ v.val.map pairOf, y.1 < n ∧ y.2 < 8) (h0 : ∀ r < n, ∀ c < 8, (left.val[r]!.val.testBit c ↔ c < w)) :
    supply.Frame.new_loop ⟨0#usize, v.len⟩ v left ⦃ l => l.val.length = n ∧
      ∀ r < n, ∀ c < 8, (l.val[r]!.val.testBit c ↔ c < w ∧ (r, c) ∉ v.val.map pairOf) ⦄ := by
  unfold supply.Frame.new_loop
  refine index_loop _ (fun k (l : alloc.vec.Vec U8) => l.val.length = n ∧
    ∀ r < n, ∀ c < 8, (l.val[r]!.val.testBit c ↔ c < w ∧ (r, c) ∉ (v.val.take k).map pairOf)) _ _ _ _ (by simp) ⟨hl, by simpa using h0⟩ ?_ ?_
  · rintro i it it' l hi nx ⟨p1, p2⟩
    have hi : i.val < v.val.length := by simpa using hi
    obtain ⟨b1, b2⟩ := hv _ (List.mem_map_of_mem (List.getElem_mem hi))
    rw [← bang hi] at b1 b2
    simp only [pairOf] at b1 b2
    simp only [supply.Frame.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget v i hi, unc, lift,
      vmut l v.val[i.val]!.1 (by omega)]
    step as ⟨m, em, eb⟩
    refine ⟨_, rfl, by simpa using p1, fun r hr c hc => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, bang_set _ (by omega), List.take_add_one, List.getElem?_eq_getElem hi, ← bang hi, List.map_append,
      List.mem_append, not_or, ← and_assoc, ← p2 r hr c hc]
    have bit : (~~~m).val.testBit c = !decide (v.val[i.val]!.2.val = c) := by
      show (~~~m.bv).getLsbD c = _
      rw [BitVec.getLsbD_not, show m.bv.getLsbD c = m.val.testBit c from rfl, em, show U8.size = 2 ^ 8 by simp [U8.size, U8.numBits],
        Nat.testBit_mod_two_pow, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true hc, Bool.true_and, Bool.true_and]
    split
    · rename_i e
      rw [UScalar.val_and, Nat.testBit_and, bit, e, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact and_congr_right fun _ => not_congr ⟨fun z => List.mem_singleton.2 (Prod.ext rfl z.symm), fun z => (congrArg Prod.snd (List.mem_singleton.1 z)).symm⟩
    · rename_i e
      exact (and_iff_left fun z => e (congrArg Prod.fst (List.mem_singleton.1 z))).symm
  · rintro it it' l nx ⟨p1, p2⟩
    simp only [supply.Frame.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p1, by simpa using p2⟩
theorem extra_bits (nq : ρ ≠ .Q) (h : F.Informed ρ) :
    (F.columns .Bit).foldl (stepOf (wholeKind F.κ) (F.unknown .Bit).length (F.row .Bit)) [] = F.extra ρ := by
  have cols : F.columns ρ = F.columns .Bit := by rw [Frame.columns, coords_eq nq]; rfl
  have len := Informs.length_prime ρ F
  rw [Informs.prime_eq nq] at len
  cases e : wholeKind F.κ
  · rw [Frame.extra, Informs.prime_eq nq, cols]; rfl
  · rw [h.first ((of_decide_eq_true e).imp_right .inl), cols, ← len, ← take_fold]; rfl
theorem frame_new [Fact Words64] (ok : F.Ok ρ) (h : F.Informed ρ) (start : Usize) (hs : start.val = F.start) :
    supply.Frame.new F.t ρ F.κ start ⦃ r => IsFrame ρ r F ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  have := sizes ok.1
  have := coords_le ρ
  have tame := (tame_of ok.2.1).prime
  unfold supply.Frame.new
  refine spec_bind (Pₘ := fun r => r.val = F.free) ?_ fun free hf => ?_
  · have := room ok.1
    have := ok.1.corrupt
    unfold Frame.free
    cases F.κ <;> simp only [spec_ok]
    exact spec_mono (Usize.sub_spec (by omega)) fun _ h => h.1
  step as ⟨rest, er⟩
  simp only [ew, bind_tc_ok]
  step as ⟨i1, e1⟩
  have e1 : i1.val = 2 ^ coords ρ := by
    rw [e1, hw, Nat.shiftLeft_eq, show U16.size = 2 ^ 16 by simp [U16.size, U16.numBits]]
    simpa using Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (by omega) (show coords ρ < 16 by omega))
  have := Nat.two_pow_pos (coords ρ)
  step as ⟨i2, e2⟩
  step as ⟨all, ea⟩
  step as ⟨left, el, _⟩
  simp only [Ring.eq_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => Head r F ∧ r.left = left ∧ r.extra.val.map pairOf = F.extra ρ) ?_ fun out ⟨o1, o2, o3⟩ => ?_
  · by_cases q : ρ = .Q
    · subst q
      rw [decide_eq_true rfl, if_pos rfl, ← extra_Q h (by omega)]
      exact pick_residues_spec ⟨rfl, hs, hf⟩ ok.1 ok.2.2 tame rfl
    · rw [decide_eq_false q, if_neg (by simp), ← extra_bits q h]
      exact pick_bits_spec ⟨rfl, hs, hf⟩ ok.1 ok.2.2 (Informs.prime_eq q ▸ tame) rfl
  refine spec_bind (clear_spec (n := F.others) (w := coords ρ) out.extra out.left (by simp [o2, el]; omega)
    (fun y hy => (mem_extra (o3 ▸ hy)).imp_right fun c => by omega) fun r hr c hc => ?_) fun l ⟨l1, l2⟩ =>
      (spec_ok _).2 ⟨o1, o3, l1, fun r hr c hc => ?_⟩
  · rw [o2, el, Gauss.bang_replicate _ (by omega), ea, UScalar.cast_val_eq, e2, e1, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    simp [hc, UScalarTy.numBits]
  · rw [Roots.nats_get (l1 ▸ hr), l2 r hr c hc, o3]
    exact and_congr_right fun c => by rw [Frame.Left, block_div _ c, block_mod _ c]

end Refine.LargeEngine.Proof.Frames
