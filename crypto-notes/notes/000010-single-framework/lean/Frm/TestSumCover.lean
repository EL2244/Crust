import Frm.TestProg
import Frm.GatVec
/-! Tests of masks for conditional sums: products with errors, and the condition on masks. -/
namespace Frm.Test.SumCover
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Sum Frm.Lss

abbrev F := Zp 7

/-- The inner product, the extension by 0 and the entries of a table of masks. -/
theorem products : dot (fun t => (t + 2 : Rat)) [5, 7, 11] = 75 ∧ dot (fun _ => (1 : Rat)) [] = 0 ∧
    [0, 1, 2].map (ext fun t : Fin 2 => (t + 4 : Rat)) = [4, 5, 0] ∧
    [(0, 0), (1, 2), (0, 2), (2, 0), (1, 3)].map (fun p => covAt (N := 2) (n := 3) (fun g t => (10 * g + t + 1 : Rat)) p.1 p.2) = [1, 13, 3, 0, 0] ∧
    errs Int (⟨⟨(), [], [], fun _ => 0⟩, [((· 1), 3), ((· 2), 30)], true⟩ : GReq Nat Unit Int Int) (10 * ·) = [7, -10] := by
  decide +kernel

/-- The shift for one error e is δ / e on the first mask of the record and 0 on other records, and it is 0 if all errors are 0. -/
theorem bump_values : bump (N := 2) (n := 2) 1 [2] (6 : Rat) 1 0 = 3 ∧ bump (N := 2) (n := 2) 1 [2] (6 : Rat) 0 0 = 0 ∧
    bump (N := 2) (n := 2) 1 [0] (6 : Rat) 1 0 = 0 ∧ bump (N := 2) (n := 2) 1 [0, 2] (6 : Rat) 1 1 = 3 := by
  have k (e : List Rat) (t : Fin 2) (h : ∃ y ∈ e, y ≠ 0) : ∃ b, dot b e = 1 ∧ bump (N := 2) 1 e 6 1 t = 6 * b t :=
    ⟨_, Classical.choose_spec (dot_onto e h), by simp [bump, dot_onto e h]⟩
  obtain ⟨a, ha, ea⟩ := k [2] 0 (by simp)
  obtain ⟨b, hb, eb⟩ := k [0, 2] 1 (by simp)
  refine ⟨?_, by simp [bump], by simp [bump, dot], ?_⟩ <;> simp [dot] at * <;> grind

/-- The three kinds of masks in a field: entries, products, default masks and the lists of errors that fit. -/
theorem covers {D : Dist (Covers F 2 3)} (h : Flat F D) {D' : Dist (Fin 2 → Covers F 3 6)} (h' : Flat F D') :
    let V := fieldCover h .zero
    let V' := finCover h .zero
    let V'' := vecCover h' .zero
    let u : Covers F 2 3 := fun g t => if g = 1 ∧ t = 2 then 5 else 1
    (V.cov u 1 2 = 5 ∧ V.mul (V.cov u 1) [1, 2, 3] = 4 ∧ V.m0 0 = 0 ∧ V.fit 1 [1, 2, 3] ∧ ¬ V.fit 2 [] ∧ ¬ V.fit 1 [1, 2, 3, 4]) ∧
    (V'.cov u 1 2 = 5 ∧ V'.mul (V'.cov u 1) [1, 2, 3] = 4 ∧ V'.m0 0 = 0 ∧ V'.fit 1 [1, 2, 3] ∧ ¬ V'.fit 2 [] ∧ ¬ V'.fit 1 [1, 2, 3, 4]) ∧
    V''.m0 0 0 = 0 ∧ V''.fit 2 (.replicate 3 fun _ => 1) ∧ V''.fit 2 [fun _ => 1] ∧ ¬ V''.fit 3 [] ∧ ¬ V''.fit 2 (.replicate 4 fun _ => 1) ∧
      V''.mul (V''.cov (fun c g t => if c = 1 ∧ g = 1 ∧ t = 3 then 2 else 1) 1) [fun c => if c = 0 then 1 else 2, fun _ => 3] 1 = 5 := by
  simp only [fieldCover, finCover, vecCover]
  decide +kernel

abbrev B := Zp 2
/-- One mask for each of the records 0 and 1, with the given product, shift and records that fit. -/
abbrev Masks (mul : B → List B → B) (fit : Nat → Prop) (sh : Nat → B → B × B → B × B) : Prop :=
  ∃ V : Cover B (B × B) B (unif [(0, 0), (0, 1), (1, 0), (1, 1)]) .zero,
    V.cov = (fun u g => if g = 0 then u.1 else u.2) ∧ V.mul = mul ∧ V.fit = (fun g e => fit g ∧ e.length = 1) ∧ V.sh = fun g _ => sh g
def flip (g : Nat) (δ : B) (u : B × B) : B × B := if g = 0 then (u.1 + δ, u.2) else u

/-- A bit masks one error of record 0. Masks fail if the product with errors 0 is not 0, or if the shift changes the distribution, misses
the product or moves the mask of another record. -/
theorem cover_sides : Masks (· * ·.headD 0) (· = 0) flip ∧ ¬ Masks (fun a e => a * e.headD 0 + 1) (· = 0) flip ∧
    ¬ Masks (· * ·.headD 0) (fun _ => False) (fun g _ u => if g = 0 then (0, u.2) else u) ∧ ¬ Masks (· * ·.headD 0) (· < 2) flip ∧
    ¬ Masks (· * ·.headD 0) (· = 0) fun g δ u => if g = 0 then (u.1 + δ, u.2 + δ) else u := by
  have two : ∀ a : B, a = 0 ∨ a = 1 := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1)
  refine ⟨⟨⟨fun u g => if g = 0 then u.1 else u.2, (· * ·.headD 0), 0, fun a e h => ?_, fun g e => g = 0 ∧ e.length = 1, fun g _ => flip g, fun g e δ G => ?_, fun g e δ u f ⟨y, m, n⟩ => ?_, fun g e δ u g' n => ?_⟩, rfl, rfl, rfl, rfl⟩,
    fun ⟨V, c, m, f, s⟩ => ?_, fun ⟨V, c, m, f, s⟩ => ?_, fun ⟨V, c, m, f, s⟩ => ?_, fun ⟨V, c, m, f, s⟩ => ?_⟩
  · cases e with
    | nil => rcases two a with rfl | rfl <;> rfl
    | cons y e => cases h y (by simp); rcases two a with rfl | rfl <;> rfl
  · have e : (0 + 0 : B) = 0 ∧ (1 + 0 : B) = 1 ∧ (0 + 1 : B) = 1 ∧ (1 + 1 : B) = 0 := by decide
    unfold flip; split
    · rcases two δ with rfl | rfl <;> simp only [E, unif, List.map, Skel.lsum, e] <;> grind
    · rfl
  · obtain ⟨rfl, l⟩ := f
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 l
    cases List.mem_singleton.1 m
    cases (two y).resolve_left n
    simp only [flip, if_true, List.headD]; grind
  · by_cases e : g = 0 <;> simp_all [flip]
  · have := V.zero 0 [] nofun; rw [m] at this; exact absurd this (by decide)
  · have := V.pres 0 [] 0 fun u => ind (u.1 == 0); rw [s] at this; exact absurd this (by decide +kernel)
  · have := V.own 1 [1] 1 (0, 0) (by rw [f]; decide) ⟨1, by simp, by decide⟩; rw [c, m, s] at this; exact absurd this (by decide)
  · have := V.keep 0 [] 1 (0, 0) 1 (by decide); rw [c, s] at this; exact absurd this (by decide)

end Frm.Test.SumCover
