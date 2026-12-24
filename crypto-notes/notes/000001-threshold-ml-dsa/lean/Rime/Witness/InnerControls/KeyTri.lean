import Rime.Witness.InnerControls.KeySpec
import Rime.Witness.Live.KeyRun
noncomputable section
namespace Rime.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
structure Tri where
  (dist : PieceDist) (pairs : Bool) (weight : Fin 3 → Finset (Fin 3) → Finset (Fin 3) → ℕ)
  (check : Fin 3 → Finset (Fin 3) → Pair → Bool) (redraw : Pair → Bool) (F : Prf)
abbrev Tri.y (z : Tri) : Toy := ⟨3, 2, z.dist, z.pairs, z.weight, z.check, z.redraw, {0}, 1, z.F⟩
variable (z : Tri)
theorem honest_iff (i : Party z.y.G) : Honest i ↔ i ≠ 0 := by simp [Honest]
theorem parties3 : parties z.y.G = [0, 1, 2] := rfl
theorem honest3 : honest z.y = [1, 2] := by simp [honest, parties3, honest_iff]
theorem stage3 (a) : stage (y := z.y) a = [(1, a 1), (2, a 2)] := by simp [stage, honest3]
def only (i : Fin 3) : PieceSet z.y.G := ⟨{i}, rfl⟩
theorem only_inj {i j} : only z i = only z j ↔ i = j := Subtype.ext_iff.trans singleton_inj
theorem parts3 : pieceSets z.y.G = [only z 0, only z 1, only z 2] := by
  change (List.range (2 ^ 3)).filterMap (fun m => let C := univ.filter fun i : Fin 3 => m.testBit i
    if h : #C = 1 then some (⟨C, h⟩ : {C : Finset (Fin 3) // #C = 1}) else none) = [⟨{0}, rfl⟩, ⟨{1}, rfl⟩, ⟨{2}, rfl⟩]
  decide
theorem lead3 : dealer (only z 0) = some 1 ∧ dealer (only z 1) = some 0 ∧ dealer (only z 2) = some 0 := ⟨rfl, rfl, rfl⟩
theorem led3 : dealtBy (G := z.y.G) 0 = [only z 1, only z 2] ∧ dealtBy (G := z.y.G) 1 = [only z 0] ∧ dealtBy (G := z.y.G) 2 = [] := by
  simp [dealtBy, parts3, lead3]
theorem mem_only {i j} : i ∈ (only z j).1 ↔ i = j := mem_singleton
theorem held3 : held (G := z.y.G) 1 = [only z 0, only z 2] := by simp [held, parts3, mem_only]
theorem sent3 : sent (G := z.y.G) 0 1 = [only z 2] ∧ sent (G := z.y.G) 0 2 = [only z 1] ∧ sent (G := z.y.G) 1 2 = [only z 0] := by
  simp [sent, led3, mem_only]
theorem above3 : above (G := z.y.G) 0 = [1, 2] ∧ above (G := z.y.G) 1 = [2] ∧ above (G := z.y.G) 2 = [] := by
  exact ⟨rfl, rfl, rfl⟩
theorem below3 : below (G := z.y.G) 1 = [0] ∧ below (G := z.y.G) 2 = [0, 1] := ⟨rfl, rfl⟩
theorem others3 : others (G := z.y.G) 1 = [0, 2] := rfl
theorem part3 (C : PieceSet z.y.G) : C = only z 0 ∨ C = only z 1 ∨ C = only z 2 := by simpa [parts3] using mem_parts C
theorem take_inj {m : ℕ} (h : m ≤ 64) : Injective (B.take (n := m) 64) := fun a b e => funext fun i => by
  simpa [B.take, B.slice] using congrFun e (i.castLE h)
theorem take_one {m : ℕ} (h : 0 < m) : B.take 64 (1 : B m) ≠ 0 := fun e => by simpa [B.take, B.slice, h] using congrFun e 0
theorem take_neg {m : ℕ} (h : 0 < m) : B.take 64 (-1 : B m) ≠ 0 := fun e => by simpa [B.take, B.slice, h] using congrFun e 0
theorem listed3 (j : Fin 3) : Listed (G := z.y.G) j (ids0 z.y j) (vs0 z.y) := listed0 (y := z.y) j
theorem fun_zero {α β : Type} [Zero β] : (fun _ : α => (0 : β)) = 0 := rfl
theorem key_one : (1 : Key) ≠ 0 := fun e => by simpa using congrFun e 0
theorem hide_one : hide (G := z.y.G) [1] 1 = [0] ∧ hide (G := z.y.G) [0] 1 = [1] :=
  ⟨hide_ones (k := 1) (by simp [Setting.width]; omega), hide_zeros (k := 1) (by simp [Setting.width]; omega)⟩
variable {G : Setting} {T : Signer G} {r : Rule}
theorem loadOff_eq (h : r ≠ .ids) (h' : r ≠ .images) : @loadOff G T (some r) = load := by
  funext P i x; simp only [loadOff, load, Option.some.injEq, h, h', false_or]
theorem checkOff_eq (h : r ≠ .certs) : @checkOff G T (some r) = check := by
  funext p d; simp only [checkOff, check, Option.some.injEq, h, false_or]
theorem unboxOff_eq (h : r ≠ .mac) : @unboxOff G T (some r) = unbox := by
  funext s g i b; simp only [unboxOff, unbox, Option.some.injEq, h, false_or]
end Rime.Control
