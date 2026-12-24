import Refine.GlazeProof.Witness.Game
import Refine.GlazeProof.Proof.GameRelation
import Rust.Glaze.Funs
import Glaze.Game.Proof.Figures.Tables
/-! # The premises of the bridge are met -/
noncomputable section
open Classical Rust
open _root_.Glaze.Game hiding Proof entry digit slack
open Common (Bytes Seed Dig)
set_option maxRecDepth 100000
namespace Refine.Glaze.Argument
section
open Finset
/-- A rotation whose matrix is zero. -/
def still : Rotation := ⟨Unit, PMF.pure (), fun _ => LinearIsometryEquiv.refl ℝ _, fun _ _ _ => 0⟩
theorem solves_zero (ρ : Row) (hρ : ρ ∈ rows) (Δ rules heavy) : let Γ : Setting := ⟨ρ, still, Δ, rules, heavy⟩
    let c : FullClaim Γ := ⟨0, 0, 0, ⟨(), fun _ _ => 0, 0, 0⟩, 0, 0, 0⟩
    c.w.rounded = 0 ∧ Tame c.w.rounded ∧ ∃ (x : Leaf) (y : Later), Solves ρ c.shown (x.witness y) := by
  intro Γ c
  have z : c.w.rounded = 0 := by funext i j; simp [c, Twist.rounded, Γ, still]
  have tame : Tame c.w.rounded := by
    intro a; rw [z]; simp; positivity
  let x : Leaf := (⟨0, 0, 0, 0⟩, (ρ.half : Score), 0)
  have t := Glaze.Game.Qty.tables 0 (by decide)
  have top : x.1.top Γ.ρ c.w c.c = 0 := by
    unfold Entry.top
    simp only [z, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero]
    decide
  have sh : x.1.shell c.w = 0 := by simp [Entry.shell, x, c, shell]
  have f1 : x.1.Fits := fun t => show |(0 : ℤ)| ≤ 3280 by norm_num
  have f2 : Short x.1.κ := fun t => by
    show |(0 : ℤ)| ≤ _
    split_ifs <;> norm_num
  have f3 : ∑ t, x.1.a t ^ 2 ≤ 4101 ^ 2 := by
    rw [show ∑ t, x.1.a t ^ 2 = 0 from sum_eq_zero fun t _ => show (0 : ℤ) ^ 2 = 0 by norm_num]; norm_num
  have f4 : 0 ≤ x.1.room Γ.ρ c.c := by
    have m : ∀ a : Fin 256 → ℤ, JointTest.polyMul a c.c = 0 := fun a => funext fun k =>
      sum_eq_zero fun e _ => mul_zero _
    unfold Entry.room
    rw [m, show ∑ t : Fin 256, (0 : Fin 256 → ℤ) t ^ 2 = 0 from sum_eq_zero fun t _ => show (0 : ℤ) ^ 2 = 0 by norm_num, sub_zero]
    exact sq_nonneg _
  have f5 : |x.1.top Γ.ρ c.w c.c| ≤ 21523360 := by rw [top]; norm_num
  have l0 : lowEnd 0 = 9725 := t.1
  have h0 : highEnd 0 = 15066 := t.2
  have f6 : (9725 : ℤ) - lowEnd (x.1.shell c.w) ∈ Set.Icc (0 : ℤ) 6560 := by rw [sh, l0]; norm_num
  have f7 : highEnd (x.1.shell c.w) - (9725 : ℤ) ∈ Set.Icc (0 : ℤ) 6560 := by rw [sh, h0]; norm_num
  have f8 : (c.o - x.2.1) + ((Γ.ρ.half + Γ.ρ.m₀ * 9725 * x.1.top Γ.ρ c.w c.c : ℤ) : Score) = ((0 : ℤ) : Score) := by
    rw [top, mul_zero, add_zero, Int.cast_zero]
    show (0 : Score) - (ρ.half : Score) + (ρ.half : Score) = 0
    ring
  have p : x.Proves c 9725 :=
    ⟨⟨⟨f1, f2, f3, f4, f5⟩, f6, f7, 0, by norm_num [Glaze.Game.slack], f8⟩, fun j => show (0 : Score) + 0 * _ = 0 by ring⟩
  obtain ⟨y, hy, -⟩ := (lifts Γ c hρ tame (fun k => show |(0 : ℤ)| ≤ 1 by norm_num)).2 x _ p
  exact ⟨z, tame, x, y, hy⟩
theorem proved_met (ρ : Row) (hρ : ρ ∈ rows) (Δ rules heavy) :
    let Γ : Setting := ⟨ρ, still, Δ, rules, heavy⟩
    ∃ (K : Naming Γ) (b : Name Γ) (c : FullClaim Γ) (d : Seed) (x : Opened) (w : Place → F), Tame c.w.rounded ∧
      WellFormed (inputOf K b c.shown d x) ∧ Meets (inputOf K b c.shown d x) w := by
  intro Γ
  obtain ⟨k1, k2, k3⟩ := row_small hρ
  let c : FullClaim Γ := ⟨0, 0, 0, ⟨(), fun _ _ => 0, 0, 0⟩, 0, 0, 0⟩
  obtain ⟨-, tame, x, y, hy⟩ := solves_zero ρ hρ Δ rules heavy
  let K : Naming Γ := ⟨fun _ => [], fun _ => [], fun l _ => l⟩
  let w : Place → F := fun q => if h : q.1 < 146 ∧ q.2 < 16 then x.witness y (⟨q.1, h.1⟩, ⟨q.2, h.2⟩) else 0
  have ow : onSpots w = x.witness y := by funext q; simp [onSpots, w]
  refine ⟨K, (0, ⟨0, k1⟩, 0), c, 0, 0, w, tame, ⟨?_, ?_, ?_, ?_, fun e he => ?_, k3, k2⟩, (sameRelation Γ K _ _ _ _ w).2 (ow ▸ hy)⟩
  · simp only [inputOf, FullClaim.shown, listed, List.length_map, lengths.1]
  · simp only [inputOf, FullClaim.shown, flat_length]
  · exact ZMod.val_lt (0 : ZMod 32)
  · exact ZMod.val_lt (0 : ZMod 32)
  · simp only [inputOf, FullClaim.shown] at he
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he
    exact ⟨show (-1 : ℤ) ≤ 0 by decide, show (0 : ℤ) ≤ 1 by decide⟩
theorem provedMet : ProvedMet := fun ρ hρ => ⟨still, proved_met ρ hρ⟩
end

open Aeneas Aeneas.Std glaze_proof
theorem ends :
    ((List.range 63).map fun t => (lowEnd t).toNat) = nats glaze.tables.LOW.val ∧
    ((List.range 63).map fun t => (highEnd t).toNat) = nats glaze.tables.HIGH.val := by
  have t : Glaze.Game.Tables := Glaze.Game.Qty.tables
  have l : nats glaze.tables.LOW.val = (List.range 63).map fun t => lowTable.getD t 0 := by
    unfold glaze.tables.LOW; decide
  have h : nats glaze.tables.HIGH.val = (List.range 63).map fun t => highTable.getD t 0 := by
    unfold glaze.tables.HIGH; decide
  rw [l, h]
  constructor <;> refine List.map_congr_left fun u hu => ?_
  · rw [(t u (List.mem_range.1 hu)).1]; simp
  · rw [(t u (List.mem_range.1 hu)).2]; simp
def w64 (n : ℕ) : U64 := ⟨BitVec.ofNat 64 n⟩
theorem w64_val {n : ℕ} (h : n < 2 ^ 64) : (w64 n).val = n := by
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem code_typed (Γ : Setting) (hρ : Γ.ρ ∈ rows) : ∃ (K : Naming Γ) (b : Name Γ) (s : Shown) (d : Seed) (x : Opened) (more : Bytes)
    (st : relation.Statement), InputOk st ∧ input st = { inputOf K b s d x with block := .ofFn d ++ more } := by
  obtain ⟨k1, k2, k3⟩ := row_small hρ
  have big := @usize_big
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 1035 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ b : ℕ, b = 66049 := ⟨_, rfl⟩
  let e : Slice U8 := .from [] (by simp)
  let y : F := (Γ.ρ.half : F) * 2 ^ 64
  have yl : y.val < Moulin.P := ZMod.val_lt y
  have yv : (w64 y.val).val = y.val := w64_val (yl.trans (by norm_num [Moulin.P]))
  have z0 : fp field.Fp.ZERO = 0 := by unfold fp field.Fp.ZERO; simp
  let K : Naming Γ := ⟨fun _ => [], fun _ => [], fun l _ => l⟩
  refine ⟨K, (0, ⟨0, k1⟩, 0), 0, 0, 0, List.replicate 16 0, ⟨e, .from (List.replicate 64 0#u8) (by simp; omega), 0#u64, .repeat _ 0#i8,
    .from (List.replicate r 0#i16) (by simp; omega), .repeat _ 0#u8, glaze.tables.LOW, glaze.tables.HIGH, .repeat _ field.Fp.ZERO,
    field.Fp.ZERO, .repeat _ field.Fp.ZERO, w64 Γ.ρ.b.toNat, w64 y.val, w64 Γ.ρ.m₀, e, .repeat _ 0#u8,
    .from (List.replicate a field.Fp.ZERO) (by simp; omega)⟩, ⟨fun w hw => ?_, ?_⟩, ?_⟩
  · have : w = field.Fp.ZERO ∨ w = w64 y.val := by
      simp only [List.mem_append, Array.repeat_val, Slice.from_val, List.mem_replicate, List.mem_cons, List.not_mem_nil] at hw
      tauto
    rcases this with rfl | rfl
    · exact zero_canon
    · show (w64 y.val).val < _
      rw [yv]; exact yl
  · simp only [e, Slice.length, Slice.from_val, List.length_nil, List.length_replicate]
    omega
  · simp only [input, inputOf, Input.mk.injEq, Slice.from_val, Array.repeat_val, ends.1, ends.2, List.map_replicate, z0, ints]
    refine ⟨rfl, by decide, rfl, ?_, ?_, by decide, trivial, trivial, ?_, trivial, ?_, w64_val (by omega), ?_, w64_val (by omega), rfl, by decide, ?_⟩
    · exact (List.eq_replicate_iff.2 ⟨by simp, fun c hc => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hc; rfl⟩).symm
    · exact (List.eq_replicate_iff.2 ⟨by rw [flat_length, hr], fun c hc => by rw [flat_eq] at hc; obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hc; rfl⟩).symm
    · exact (List.eq_replicate_iff.2 ⟨by simp, fun c hc => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hc; rfl⟩).symm
    · exact (List.eq_replicate_iff.2 ⟨by simp, fun c hc => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hc; rfl⟩).symm
    · unfold fp
      rw [yv, ZMod.natCast_zmod_val]
      have : (2 : F) ^ 64 ≠ 0 := pow_ne_zero _ (by decide)
      exact mul_div_cancel_right₀ _ this
    · refine (List.eq_replicate_iff.2 ⟨by simp only [listed, List.length_map, lengths.1, ha], fun c hc => ?_⟩).symm
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
      split_ifs <;> rfl
theorem codeTyped : CodeTyped := code_typed

end Refine.Glaze.Argument
