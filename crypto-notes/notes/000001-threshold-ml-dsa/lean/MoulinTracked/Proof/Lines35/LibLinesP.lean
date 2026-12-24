import MoulinTracked.Proof.Lines35.LibSrc

open MeasureTheory Matrix Finset

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35

structure Prof where
  f : ℕ
  dirs : ℕ
  type0 : ℕ
  mixed : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  halve : Bool
  H : ℕ

namespace Prof
variable (p : Prof)
def plane : ℕ := p.f * p.f
def type2 : ℕ := p.type0 + p.mixed
def dropped : ℕ := p.mixed * p.plane - (p.c0 + p.c1 + p.c2)
def dirOf (n : ℕ) : ℕ × ℕ :=
  if n < p.type2 * p.plane - p.dropped then (n / p.plane, n % p.plane)
  else ((n + p.dropped) / p.plane, (n + p.dropped) % p.plane)
def kind (a i : ℕ) : ℕ :=
  if a < p.type0 then 0 else if p.type2 ≤ a then 2 else
    let j := (a - p.type0) * p.plane + i
    if j < p.c0 then 0 else if j < p.c0 + p.c1 then 1 else if j < p.c0 + p.c1 + p.c2 then 2 else 3
def kindN (n : ℕ) : ℕ := p.kind (p.dirOf n).1 (p.dirOf n).2
end Prof

def weights : ℕ → List (ℤ × ℕ)
  | 0 => [(7, 6), (8, 68), (9, 12), (11, 3)]
  | 1 => [(11, 1), (10, 8), (8, 76), (7, 4)]
  | _ => [(11, 1), (10, 8), (8, 76), (7, 4)]

def runW : List (ℤ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | (w, n) :: r, x => if x < n then w else runW r (x - n)

def weightOf (k x : ℕ) : ℤ := if k = 3 then 0 else if x < 4 then 1 else runW (weights k) (x - 4)

def PRO : Prof := ⟨139, 35, 21, 1, 1604, 0, 17322, true, 675840⟩
abbrev PtOf (p : Prof) := Fin 93 × Fin p.f × Fin p.f

variable (p : Prof) [NeZero p.f]

def Prof.pt (n : Fin p.H) (x : Fin 93) : PtOf p :=
  let a := (p.dirOf n).1
  let i := (p.dirOf n).2
  (x, ⟨(i / p.f + a * x) % p.f, Nat.mod_lt _ (Nat.pos_of_neZero _)⟩,
    ⟨(i % p.f + a * a * x) % p.f, Nat.mod_lt _ (Nat.pos_of_neZero _)⟩)

noncomputable def Prof.lines : PLines (Fin p.H) (PtOf p) 93 where
  pt := p.pt
  low := 4
  w n x := weightOf (p.kindN n) x
  h := if p.halve then 2 else 1
  σt := √(if p.halve then 2575222 else 10300888)

instance : NeZero PRO.f := ⟨by decide⟩

theorem PRO_H : PRO.H = PRO.dirs * PRO.plane - PRO.dropped := by decide

theorem kindN_le (p : Prof) (hp : 0 < p.plane) (hc : p.c0 + p.c1 + p.c2 ≤ p.mixed * p.plane) (n : ℕ) :
    p.kindN n ≤ 2 := by
  have e2 : p.type2 * p.plane = p.type0 * p.plane + p.mixed * p.plane := by
    unfold Prof.type2; exact Nat.add_mul _ _ _
  have e5 : p.dropped = p.mixed * p.plane - (p.c0 + p.c1 + p.c2) := rfl
  unfold Prof.kindN Prof.dirOf
  by_cases hn : n < p.type2 * p.plane - p.dropped
  · rw [if_pos hn]
    dsimp only
    unfold Prof.kind
    by_cases h0 : n / p.plane < p.type0
    · rw [if_pos h0]; omega
    rw [if_neg h0]
    by_cases h2 : p.type2 ≤ n / p.plane
    · rw [if_pos h2]
    rw [if_neg h2]
    dsimp only
    have e1 : (n / p.plane - p.type0) * p.plane = n / p.plane * p.plane - p.type0 * p.plane :=
      Nat.sub_mul _ _ _
    have e3 : n / p.plane * p.plane + n % p.plane = n := Nat.div_add_mod' n p.plane
    have e4 : p.type0 * p.plane ≤ n / p.plane * p.plane := Nat.mul_le_mul_right _ (by omega)
    rw [e1]
    split_ifs <;> omega
  · rw [if_neg hn]
    dsimp only
    unfold Prof.kind
    have hD : p.dropped ≤ p.type2 * p.plane := by omega
    have ht2 : p.type2 * p.plane ≤ n + p.dropped := by omega
    have hge : p.type2 ≤ (n + p.dropped) / p.plane := (Nat.le_div_iff_mul_le hp).2 ht2
    have h0 : ¬ (n + p.dropped) / p.plane < p.type0 := by unfold Prof.type2 at hge; omega
    rw [if_neg h0, if_pos hge]

theorem PRO_kind (n : ℕ) : PRO.kindN n ≤ 2 := kindN_le PRO (by decide) (by decide) n

end MoulinTracked.Proof.Signs35
