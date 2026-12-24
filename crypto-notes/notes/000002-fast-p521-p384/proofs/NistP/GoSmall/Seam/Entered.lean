import NistP.GoSmall.Seam.Touch
import NistP.GoSmall.Asm.Meet
/-! # Units can be entered -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Classical

/-- Code and constants are small. -/
def sane (p : Isa.Core.Program) : Bool := p.code.length < 2 ^ 32 && p.data.length < 2 ^ 10 && p.data.all fun d => 2 ^ 33 % d.align == 0 && d.size ≤ 2 ^ 32

/-- A unit can be entered with any arguments and any memory from 2^50 on. -/
theorem enter_met {p} (ok : sane p) : ∃ e, ∀ (arm : Bool) name entry, p.labels.lookup ("Lgo_" ++ String.toLower name) = some entry → ∀ (args : List W) (high : ℕ → BitVec 8), args.length ≤ 2 ^ 10 →
    ∃ σ : Isa.Core.State, (∀ a, 2 ^ 50 ≤ a → a < 2 ^ 64 → σ.mem (.ofNat 64 a) = high a) ∧
      ∀ kept changed : At → ℕ → Prop, (∀ a n, kept a n ∨ changed a n → a.1 = 0 ∧ 2 ^ 50 ≤ a.2 ∧ a.2 + n ≤ 2 ^ 63) → Enter arm e p name args kept changed σ := by
  simp only [sane, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hc, hd⟩, hD⟩ := ok
  obtain ⟨B, hB, Bd⟩ : ∃ B : ℕ, B = 8589934592 ∧ ∀ d ∈ p.data, d.align ∣ B := ⟨_, rfl, fun d m => Nat.dvd_of_mod_eq_zero (hD d m).1⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → W, ∀ j < 2 ^ 10, (A j).toNat = B * (j + 1) := ⟨fun j => .ofNat 64 (B * (j + 1)), fun j hj => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; subst hB; omega⟩
  have div (j o) (ho : o < B) : (B * (j + 1) + o) / B - 1 = j ∧ (B * (j + 1) + o) % B = o := by
    rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt ho, Nat.mod_eq_of_lt ho]; exact ⟨rfl, rfl⟩
  have low (j) (hj : j < 2 ^ 10) : B * (j + 1) ≤ 2 ^ 43 := by subst hB; omega
  refine ⟨⟨fun x => p.code[x.toNat]?.map (·, x + 1), fun | .code i => .ofNat 64 i | .data j => A j⟩, fun arm name entry label args high n => ?_⟩
  let ret : W := .ofNat 64 (2 ^ 46)
  let M : Isa.Core.Mem := fun x => if x.toNat < 2 ^ 44 then Isa.Core.byteOf ((p.data[x.toNat / B - 1]?.map (·.words)).getD []) (x.toNat % B)
    else if x.toNat < 2 ^ 50 then Asm.bytesOf ((ret :: args).getD · 0) (x.toNat - 2 ^ 45) else high x.toNat
  have spA : A64.spLoc ≠ A64.xLoc 30 ∧ A64.spLoc ≠ Isa.Core.Loc.mxcsr ∧ (4 : Isa.Core.Loc) ≠ Isa.Core.Loc.mxcsr ∧ A64.xLoc 30 ≠ A64.spLoc := by decide
  let R : Isa.Core.Loc → W := fun l => if l = (if arm then A64.spLoc else 4) then .ofNat 64 (2 ^ 45) else if l = Isa.Core.Loc.mxcsr ∧ !arm then 0x1f80 else ret
  have sp : R (if arm then A64.spLoc else 4) = .ofNat 64 (2 ^ 45) := if_pos rfl
  have stack (i) (hi : i ≤ 2 ^ 10) : Asm.word M (.ofNat 64 (2 ^ 45)) i = (ret :: args).getD i 0 := Asm.word_of (f := ((ret :: args).getD · 0)) fun j hj => by
    have : (BitVec.ofNat 64 (2 ^ 45) + BitVec.ofNat 64 (8 * i + j)).toNat = 2 ^ 45 + (8 * i + j) := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [M, this]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have consts (x : W × ℕ) (hx : 2 ^ 44 ≤ x.1.toNat) : Asm.Constants ⟨fun x => p.code[x.toNat]?.map (·, x + 1), fun | .code i => .ofNat 64 i | .data j => A j⟩ p M [x] := fun j d e => by
    have lt : j < 2 ^ 10 := (List.getElem?_eq_some_iff.1 e).1.trans hd
    have s := (hD d (List.mem_of_getElem? e)).2
    have b := hA j lt
    have l := low j lt
    refine ⟨?_, ?_, fun o ho => ?_, fun y hy => ?_⟩
    · exact b ▸ Nat.mod_eq_zero_of_dvd ((Bd d (List.mem_of_getElem? e)).mul_right _)
    · show (A j).toNat + _ ≤ _; omega
    · have c : (A j + BitVec.ofNat 64 o).toNat = B * (j + 1) + o := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have := div j o (by omega)
      show M (A j + _) = _
      simp only [M, c, this, e]
      rw [if_pos (by omega)]; rfl
    · cases List.mem_singleton.1 hy; exact .inr (by show (A j).toNat + _ ≤ _; omega)
  refine ⟨⟨R, M, .ofNat 64 entry⟩, fun a x y => ?_, fun kept changed hk => ⟨fun i ins hi => ?_, ⟨entry, label, rfl⟩, ?_, fun x => ?_, ?_, ?_⟩⟩
  · simp only [M, BitVec.toNat_ofNat, Nat.mod_eq_of_lt y]; rw [if_neg (by omega), if_neg (by omega)]
  · have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
    simp [Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, sp]
    rw [stack _ (by omega)]; simp [h2]
  · cases arm; · simp only [R]; rw [if_neg (by decide), if_pos (by decide)]; rfl
    cases x
  · have : (if arm then R (A64.xLoc 30) else Asm.word M (R 4) 0) = ret := by
      cases arm
      · exact (congrArg (Asm.word M · 0) sp).trans (stack 0 (by omega))
      · simp only [R, if_true]; rw [if_neg (by decide), if_neg (by simp)]
    dsimp only; rw [this, List.getElem?_eq_none (by simp only [ret, BitVec.toNat_ofNat]; omega)]; rfl
  · have t : (BitVec.ofNat 64 (2 ^ 45)).toNat = 2 ^ 45 := by decide
    dsimp only; rw [sp, t]
    have r : room ≤ 2 ^ 20 := by decide
    refine ⟨by omega, by omega, by split <;> decide, fun a k x => ?_, consts _ (by simp only [BitVec.toNat_ofNat]; omega), fun a k x => consts _ ?_⟩
    · have := hk a k x; unfold Apart; dsimp only; omega
    · have := hk a k (.inr x); simp only [BitVec.toNat_ofNat]; omega

theorem run_unique {e u σ a b n m l l'} (x : Isa.Core.run e n u σ = some (a, l)) (y : Isa.Core.run e m u σ = some (b, l')) (p : e.code a.rip = none) (q : e.code b.rip = none) : a = b := by
  have stop {s u n r} (c : e.code s.rip = none) : Isa.Core.run e (n + 1) u s ≠ some r := by simp [Isa.Core.run, Isa.Core.step, c]
  induction n generalizing m u σ l l' with
  | zero => cases x; cases m with
    | zero => cases y; rfl
    | succ m => exact absurd y (stop p)
  | succ n ih => cases m with
    | zero => cases y; exact absurd x (stop q)
    | succ m =>
      simp only [Isa.Core.run] at x y
      split at x; · cases x
      rename_i c; rw [c] at y; dsimp only at y
      split at x; · cases x
      split at y; · cases y
      cases x; cases y; exact ih ‹_› ‹_›

theorem Returns.unique {arm e p name args kept changed u own own' may may' σ a b} (E : Enter arm e p name args kept changed σ) (x : Returns arm e u own may σ a) (y : Returns arm e u own' may' σ b) : a = b := by
  obtain ⟨⟨_, _, x, -⟩, p, -⟩ := x
  obtain ⟨⟨_, _, y, -⟩, q, -⟩ := y
  have s := E.stops
  cases arm <;> exact run_unique x y (p.1 ▸ s) (q.1 ▸ s)

end NistP.GoSmall.Seam
