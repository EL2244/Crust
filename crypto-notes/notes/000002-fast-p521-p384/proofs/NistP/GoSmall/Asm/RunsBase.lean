import NistP.GoSmall.Asm.Elements
import NistP.GoSmall.Check.TriosRuns
import Isa.Word.Text
/-! # The functions of the lanes of products and sum -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Trace

fn_table runs from "runs.fn"

def runClasses (i : ℕ) : List ℕ := if i < 3 then [16, 16, 21] else [16, 16]
def runFormula {R : Type} [CommRing R] (i : ℕ) : List R → R
  | [a, b, _] => a * b
  | [a, b] => if i < 8 then a * b else if i < 10 then a + b else a - b
  | _ => 0
def Kind.laneIds (K : Kind) : List ℕ := [0, 1, 2, 8, 9, 10, 11] ++ if K.wide = 4 then [3, 4, 5, 6] else []

structure Lanes (K : Kind) (table : Trie Fn) : Prop where
  inlines : Inlines (meaning table) table
  copies : table.get 7 = some (copy K.limbs)
  maps : ∀ i ∈ K.laneIds, Maps K.vector K.prime ((meaning table).fn i) (runClasses i) 17 (runFormula i)

/-- All pieces of products pass, at some places in the code. -/
def Kind.Multiplies (K : Kind) (p : Program) (table : Trie Fn) : Prop := ∃ q : List ℕ, p.labels.lookup ("Lgo_products" ++ K.name) = some (q.headD 0) ∧
  (∀ S ∈ K.mulPlain q, S.Passes p table) ∧ (∀ x ∈ K.mulRuled q, x.1.Ruled x.2 p table) ∧ ∀ x ∈ K.mulCases, (K.multiply q x.1 x.2).Passes p table
def Kind.Sums (K : Kind) (p : Program) (table : Trie Fn) : Prop := ∃ q : List ℕ, p.labels.lookup ("Lgo_sum" ++ K.name) = some (q.headD 0) ∧
  ∀ minus, (K.sumHead q minus).Passes p table ∧ ∀ x ∈ K.sumRuled q minus, x.1.Ruled x.2 p table
def Kind.Moves (K : Kind) (p : Program) (table : Trie Fn) : Prop := ∃ q : List ℕ, p.labels.lookup ("Lgo_move" ++ K.name) = some (q.headD 0) ∧
  (∀ S ∈ K.movePlain q, S.Passes p table) ∧ ∀ x ∈ K.moveRuled q, x.1.Ruled x.2 p table

theorem Seg.Ruled.of {S : Seg} {R p table} (c k) (h : S.ruled R p table c k = true) : S.Ruled R p table :=
  ⟨c, (Bool.and_eq_true _ _ ▸ h).1, k, (Bool.and_eq_true _ _ ▸ h).2⟩
theorem all_get {α} [Inhabited α] {l : List α} {P : α → Prop} (n) (e : l.length = n) (h : ∀ i < n, P (l.getD i default)) : ∀ x ∈ l, P x := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simpa [hi] using h i (e ▸ hi)

end NistP.GoSmall.Asm.Arm
