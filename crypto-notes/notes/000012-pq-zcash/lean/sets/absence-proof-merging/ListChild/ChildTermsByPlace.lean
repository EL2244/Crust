import ListChild.ServiceChildTerms
/-! The terms at each place. -/
namespace LedgerRules.ChainCircuits.ChildRowRelation
def pl (t lam q ka : Nat) : List Pd := (terms.filter fun e => e.1.beq (((t*16 + lam)*8 + q)*8 + ka)).map (·.2)
/-- table A holds one-weight bits of this row only -/
theorem a_bits : ∀ e ∈ terms, e.1 < 1024 → e.1 % 8 = 0 ∧ e.2.vw = 1 ∧ e.2.src = 0 ∧ e.2.co = 1 := by decide +kernel
/-- the sum over rows is alone at place (15, 2) -/
theorem sum_alone : ∀ e ∈ terms, (e.2.src = 2 ∨ e.1 / 8 % 128 = 122) → e = (3024, ⟨275, 0, 255, 2, 1⟩) := by decide +kernel
def P3 (lam q ka : Nat) (a b c : List Pd) : Prop := pl 0 lam q 0 = a ∧ pl 1 lam q ka = b ∧ pl 2 lam q ka = c
instance : Decidable (P3 l q k a b c) := inferInstanceAs (Decidable (_ ∧ _))
def bt (w j : Nat) : Pd := ⟨w, 1, j, 0, 1⟩
def wd (w : Nat) (src := 0) : Pd := ⟨w, 0, 255, src, 1⟩
def cs (c : Nat) : Pd := ⟨0, 0, 255, 4, c⟩
def s4 (a : Nat) : List Pd := [bt 272 (4*a), bt 272 (4*a+1), bt 272 (4*a+2), bt 272 (4*a+3)]
theorem q1 : ∀ a < 13, ∀ q < 4, ∀ j < 4, P3 a q j [bt 272 (4*a+q)] [wd (16*(a+1)+4*q+j)] [] := by decide +kernel
theorem q2 : ∀ a < 14, ∀ j < 4, P3 a 4 j [bt 273 a] [wd (252+j)] [] := by decide +kernel
theorem q3 : P3 0 6 0 [] [] (s4 0 ++ [bt 273 0, bt 273 24]) ∧ P3 13 6 0 [] [] (s4 12 ++ [bt 273 13]) ∧
  ∀ a < 12, P3 (a+1) 6 0 [] [] (s4 a ++ s4 (a+1) ++ [bt 273 (a+1)]) := by decide +kernel
theorem q4 : ∀ j < 4, P3 14 0 j [bt 273 25] [wd (260+j)] [] ∧ P3 14 1 j [bt 273 26] [wd j 3] [] ∧
  P3 11 7 j [bt 273 24] [wd j 5] [wd (264+j)] ∧ P3 15 1 j [] [] [wd (256+j), wd (260+j) 1] ∧
  ∀ q < 4, P3 (12+q) 7 j [bt 273 (20+q)] [wd (252+j), wd (224+4*q+j)] [] := by decide +kernel
theorem q5 : ∀ a < 8, (∀ j < 4, P3 (8+a) 5 j [bt 276 a] [wd (476+j), wd (6+6*a+j) 3] []) ∧
  P3 a 5 4 [bt 274 a] [cs 1, bt 273 24] [] ∧ P3 (8+a) 5 4 [bt 276 a] [⟨10+6*a, 0, 255, 3, 16777216⟩, ⟨270, 0, 56, 0, 1⟩] [] ∧
  P3 a 7 0 [bt 275 a] [cs 1, bt 274 a] [] ∧ P3 a 7 1 [bt 275 a] [cs 1, bt 273 26] [] := by decide +kernel
def ka0 : Nat → Nat | 0 => 0xc834d39062495468 | 1 => 0xc7a47cdfc22b91cb | 2 => 0x3010611f3df79ad6 | _ => 0x773101c8e55a380e
theorem q9 : ∀ j < 4, P3 14 0 (4+j) [bt 273 25] [wd (404+j), wd (472+j)] [] ∧ P3 15 6 (4+j) [bt 273 24] [cs (ka0 j)] [wd (282 + (j+2) % 4)] ∧
  P3 15 4 j [] [] [wd (476+j), wd (472+j) 1] ∧ ∀ a < 4, P3 a 7 (2+j) [bt 275 a] [wd (404+j), wd (30+6*a+j) 3] [] := by decide +kernel
theorem qTag : ∀ a < 8, P3 a 5 5 [bt 274 a] [bt 273 26, bt 275 a] [] := by decide +kernel
theorem q6 : ∀ a < 3, ∀ j < 8, P3 (8+a) 7 j [bt 273 (16+a)] [wd (244+j), wd (4*a+j)] [] := by decide +kernel
theorem q7 : P3 11 7 4 [bt 273 24] [cs 0xab05000000000000] [wd 268] ∧ P3 11 7 5 [bt 273 24] [cs 0xab04000000000000] [wd 269] ∧
  P3 11 7 6 [bt 273 24] [cs 0xac00000000000000] [⟨270, 0, 128, 0, 1⟩] ∧ P3 11 7 7 [bt 273 24] [] [wd 271, ⟨270, 0, 7, 0, 4294967297⟩] ∧
  P3 15 6 0 [bt 273 24] [] [wd 280] ∧ P3 15 6 1 [bt 273 24] [cs 0x0000000a00000040] [wd 281] ∧
  P3 15 6 2 [bt 273 24] [cs 0xA54FF53A3C6EF372] [wd 286] ∧ P3 15 6 3 [bt 273 24] [cs 0xBB67AE856A09E667] [wd 287] ∧
  P3 15 3 0 [] [] [wd 404, wd 396, wd 399] ∧ P3 15 3 1 [] [] [wd 405, wd 397, wd 398] ∧
  ∀ a < 2, P3 15 3 (2+a) [] [] [wd (406+a), ⟨402+a, 0, 51, 0, 65536⟩, ⟨402+a, 0, 204, 0, 8198521646651277316⟩] := by decide +kernel
theorem q8 : P3 15 0 0 [] [] [bt 273 24, bt 273 16, bt 273 17, bt 273 18] ∧
  P3 15 0 1 [] [] [bt 273 20, bt 273 24, bt 273 21, bt 273 22, bt 273 23] ∧ P3 15 0 2 [] [] [bt 273 25, bt 273 26, bt 273 24] ∧
  P3 15 0 3 [] [] [bt 273 24, bt 411 63] ∧ P3 15 0 4 [] [] [bt 273 24, bt 415 63] ∧
  P3 15 1 4 [] [] [wd 274, wd 276, wd 274 1, wd 275 1] := by decide +kernel
end LedgerRules.ChainCircuits.ChildRowRelation
