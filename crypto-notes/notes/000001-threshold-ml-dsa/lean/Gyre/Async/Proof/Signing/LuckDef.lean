import Gyre.Async.Proof.Model.PlanLine
import Gyre.Async.Statement.Game.Calls
open Common
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join
variable {L : Type} [Field L] [Algebra Fq L]

abbrev Tb (L : Type) := Place (V L) → V L
abbrev DT (L : Type) := Sid ℕ (V L) × ℕ × List Shape × List ℕ × List (List (Leaf ℕ (V L))) × List (V L)
abbrev KT (L : Type) := Sid ℕ (V L) × Step × ℕ × Option (Digest ℕ (V L)) × List (V L) × List (V L)
def rnds (rp : List (V L) → Place (V L)) (v : List (V L)) : List (Place (V L)) :=
  (List.range ((v.length - 1) / 2)).map fun b => rp (v.take (2 * b + 2))
def isD : Place (V L) → Prop | .deal _ _ _ h => h.shown = [] ∧ h.masked.length ≤ 56 | _ => False
abbrev zD (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L)))) : Place (V L) :=
  .deal s i 0 ⟨prev, N, ro.take s.n, [], []⟩
abbrev oD (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L)))) : Place (V L) :=
  .deal s i 3 ⟨prev, N, ro, [], []⟩
abbrev rD (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L)))) (v : List (V L)) :
    Place (V L) := .deal s i 1 ⟨prev, N, ro, v, []⟩
abbrev lD (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L)))) (v : List (V L)) :
    Place (V L) := .deal s i 2 ⟨prev, N, ro, v, []⟩
def preD : Place (V L) → List (Place (V L))
  | .deal s i n h => if n = 0 then [] else if n = 3 then [zD s i h.prev h.N h.roots] else
      zD s i h.prev h.N h.roots :: oD s i h.prev h.N h.roots :: rnds (rD s i h.prev h.N h.roots) h.masked
  | _ => []
def topD : DT L → Place (V L) := fun (s, i, prev, N, ro, v) =>
  if v.length ≤ 56 then lD s i prev N ro v else oD s i prev N ro
def isG : Place (V L) → Prop | .kings _ => True | _ => False
def isK : Place (V L) → Prop | .check _ _ _ _ pf => pf.hashes = [] ∧ pf.masked.length ≤ 58 | _ => False
def preK : Place (V L) → List (Place (V L))
  | .check s st j _ pf => rnds (fun v => .check s st j false ⟨pf.dg, [], pf.ts, v⟩) pf.masked
  | _ => []
def topK : KT L → Place (V L) := fun (s, st, j, dg, ts, v) =>
  if v.length ≤ 58 then .check s st j true ⟨dg, [], ts, v⟩ else .check s st j false ⟨dg, [], ts, v.take 58⟩
def OffBy (cls : Place (V L) → Prop) (τ τ' : Tb L) : Prop := ∀ y, ¬ cls y → τ' y = τ y
def thetaOf (m : ℕ) (a : V L) : Fin m → L := fun b => nth a b
def zetaOf (a : V L) : L := ((List.ofFn a).find? (· ≠ 1)).getD 0

abbrev claims (c : Ctx Fq (V L) ℕ) := Luck.Deal.coordClaims c (Luck.Deal.inAll (N := 3584) Fq L)
omit [Algebra Fq L] in
theorem rounds_le (s : Sid ℕ (V L)) (prev : List Shape) : rounds s prev ≤ 15 := by
  have hc : s.chunks ≤ 3 := by
    unfold Sid.chunks
    cases s.out with
    | none => simp
    | some o => simp only [Option.map_some, Option.getD_some, Body.chunks]; split_ifs <;> omega
  unfold rounds
  split_ifs
  · by_contra h
    exact absurd (Plan.two_pow_lt_of_lt_lg (not_le.1 h)) (by omega)
  · omega
omit [Algebra Fq L] in
theorem masks_le (s : Sid ℕ (V L)) (prev : List Shape) : masks s prev ≤ 34 := by
  have := rounds_le s prev
  unfold masks
  split_ifs <;> omega
end Gyre.Async.Base.Luck
