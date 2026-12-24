import Model.Batch.PackedProgram
import Model.Batch.PackedMask
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι] {A D O : Type}

/-- The one use of a dealt value in the check or in the second list: coefficient k of x_0, y_0, x'_0, y'_0, of a mask ĥ of
either fold or of a blind, the mask of u'_t, or a value that is listed as it is (a coin, an audited x̂) or never used. -/
inductive Role2 where
  | x0 (k : Nat) | y0 (k : Nat) | x0' (k : Nat) | y0' (k : Nat) | h1 (j k : Nat) | h2 (j k : Nat)
  | blS (k : Nat) | blW (k : Nat) | up (t : Nat) | keep

/-- The values on W, the second list and the check, on a fixed transcript. -/
structure Chk {X : Sys F ι A D} {wd : Nat} (Q : Send X wd) (E : Type) [Field E] where
  Xe : Ext F E
  P : Prog E
  Φ : Fold E
  f : Nat
  Dl : List ι
  CS : List ι
  CW : List ι
  nW : Nat
  srcW : Nat → Option (A × Fin wd)
  pubW : Nat → F → F
  ix : Nat → Nat
  iy : Nat → Nat
  ix' : Nat → Nat
  iy' : Nat → Nat
  ibS : Nat → Nat
  ibW : Nat → Nat
  ih1 : Nat → Nat → Nat
  ih2 : Nat → Nat → Nat
  nu : Nat
  uprods : Nat → List (Aff F × Aff F)
  umask : Nat → Nat
  role2 : A → Fin wd → Role2
  ς : E
  γ : E
  γ1 : E
  γ2 : E
  s1 : Nat → E
  s2 : Nat → E

namespace Chk
variable {X : Sys F ι A D} {wd : Nat} {Q : Send X wd} (C : Chk Q E)

def uval (t : Nat) (b : Nat → F → F) (x : F) : F := lsum (C.uprods t) fun p => p.1.fn b x * p.2.fn b x

def low (Q : Send X wd) (l n : Nat) : Prop := ∀ q, Q.src n = some q → Q.lvl q.1 q.2 < l
def lowW (l n : Nat) : Prop := ∀ q, C.srcW n = some q → Q.lvl q.1 q.2 < l
variable {C} {H : List ι}

theorem hon_D {pt : ι → F} {S D0 H : List ι} (hS : Distinct pt S) (hD : D0.Nodup) (hDS : D0 ⊆ S) (hH : H.Nodup) (hHS : H ⊆ S)
    {n : Nat} {G G' : F → F} (hG : IsPoly n G) (hG' : IsPoly n G') (hn : n ≤ D0.length)
    (c : ∀ j ∈ D0, j ∉ H → G' (pt j) = G (pt j)) (e : G' 0 = G 0) :
    lsum H (fun i => if i ∈ D0 then lag pt D0 i 0 * G' (pt i) else 0)
      = lsum H fun i => if i ∈ D0 then lag pt D0 i 0 * G (pt i) else 0 := by
  have f := interp_poly (hS.subset hD hDS) (hG'.sub hG) hn 0
  unfold interp at f
  rw [← lsum_congr (f := fun i => if i ∈ D0 then lag pt D0 i 0 * (G' (pt i) - G (pt i)) else 0) fun i hi => if_pos hi,
    ← lsum_subset hS.nodup hD hDS fun i _ hi => if_neg hi, lsum_subset hS.nodup hH hHS fun j _ hj => by
      split
      · rename_i hd; rw [c j hd hj]; grind
      · rfl] at f
  have g := lsum_sub H (fun i => if i ∈ D0 then lag pt D0 i 0 * G' (pt i) else 0)
    fun i => if i ∈ D0 then lag pt D0 i 0 * G (pt i) else 0
  rw [lsum_congr (g := fun i => (if i ∈ D0 then lag pt D0 i 0 * G' (pt i) else 0)
    - if i ∈ D0 then lag pt D0 i 0 * G (pt i) else 0) fun i _ => by split <;> grind, g] at f
  grind

theorem z1_congr (Φ : Fold E) (z : E) {g : E} {v v' : Nat → E} (e : ∀ j, 1 ≤ j → j < 2 * Φ.M1 - 1 → v j = v' j) (γ : E) :
    Φ.z1 g z v γ = Φ.z1 g z v' γ := by
  refine interp_congr (fun j hj => ?_) γ
  split
  · rw [lsum_congr fun i hi => congrArg (g ^ (i + 1) * ·) (e (i + 1) (by omega) (by have := List.mem_range.1 hi; omega))]
  · exact e j (by omega) (List.mem_range.1 hj)

theorem z2_congr (Φ : Fold E) (z : E) {v v' : Nat → E} (e : ∀ j, j ≠ 1 → j < 2 * Φ.M2 + 1 → v j = v' j) (γ : E) :
    Φ.z2 z v γ = Φ.z2 z v' γ := by
  refine interp_congr (fun j hj => ?_) γ
  split
  · rw [lsum_congr fun i hi => e (i + 2) (by omega) (by have := List.mem_range.1 hi; omega)]
  · rename_i hn; exact e j hn (List.mem_range.1 hj)

def embA (C : Chk Q E) (φ : Aff F) : Aff E := ⟨φ.terms.map fun p => (C.Xe.emb p.1, p.2), C.Xe.emb φ.const⟩

theorem embA_fn {φ : Aff F} {a : Nat → E → E} {b : Nat → F → F} {x : E} {y : F} (e : ∀ n, a n x = C.Xe.emb (b n y)) :
    (C.embA φ).fn a x = C.Xe.emb (φ.fn b y) := by
  simp only [embA, Aff.fn, lsum_map, C.Xe.hom.add, C.Xe.hom.lsum, C.Xe.hom.mul, e]

theorem emb_mix (n : Nat) (c0 : F) (a : Nat → F) (e : Nat) :
    C.Xe.emb (mix n c0 a e) = mix n (C.Xe.emb c0) (fun x => C.Xe.emb (a x)) e := by
  unfold mix had
  split
  · simp only [C.Xe.hom.mul, C.Xe.hom.lsum, C.Xe.hom.pow, C.Xe.hom.neg, C.Xe.hom.one]
  · rfl

end Chk
end MM.Packed
