import Frm.AdEngInst
namespace Frm.Ad.Eng
open Lean.Grind
open Frm.Lss (msum msum_congr msum_zero msum_cons)
variable {K X O ι : Type} [Field K] [DecidableEq K] [Mod K X]

def dot : List K → List K → K
  | a :: u, b :: v => a * b + dot u v
  | _, _ => 0
/-- Subtract from the equation q the multiple of p that clears the first unknown, and drop this unknown. -/
def clear (p q : List K × K) : List K × K :=
  let t := q.1.headD 0 * (p.1.headD 0)⁻¹
  (List.zipWith (fun a b => a - t * b) q.1.tail p.1.tail, q.2 - t * p.2)
/-- **Gaussian elimination** on equations in n unknowns, each a list of n coefficients and a value. A step for one unknown passes once
over all coefficients. -/
def gauss : Nat → List (List K × K) → List K
  | 0, _ => []
  | n + 1, l => match l.find? (·.1.headD 0 ≠ 0) with
    | none => 0 :: gauss n (l.map fun q => (q.1.tail, q.2))
    | some p =>
      let y := gauss n (l.map (clear p))
      (p.2 - dot p.1.tail y) * (p.1.headD 0)⁻¹ :: y
omit [DecidableEq K] in
theorem dot_sub (t : K) : ∀ u v y : List K, u.length = v.length →
    dot (List.zipWith (fun a b => a - t * b) u v) y = dot u y - t * dot v y
  | [], [], _, _ => by simp only [List.zipWith_nil_left, dot]; grind
  | _ :: _, _ :: _, [], _ => by simp only [List.zipWith_cons_cons, dot]; grind
  | a :: u, b :: v, c :: y, h => by
    simp only [List.zipWith_cons_cons, dot, dot_sub t u v y (by simpa using h)]; grind
omit [DecidableEq K] in
theorem dot_head {n : Nat} {u : List K} (h : u.length = n + 1) (c : K) (y : List K) :
    dot u (c :: y) = u.headD 0 * c + dot u.tail y := by
  cases u with
  | nil => cases h
  | cons a u => rfl
theorem gauss_spec : ∀ (n : Nat) (l : List (List K × K)), (∀ p ∈ l, p.1.length = n) →
    (∃ y : List K, y.length = n ∧ ∀ p ∈ l, dot p.1 y = p.2) → ∀ p ∈ l, dot p.1 (gauss n l) = p.2
  | 0, l, hl, ⟨y, _, hy⟩ => fun p hp => by
    rw [← hy p hp, List.length_eq_zero_iff.1 (hl p hp)]; rfl
  | n + 1, l, hl, ⟨[], h, _⟩ => nomatch h
  | n + 1, l, hl, ⟨c :: y, ly, hy⟩ => by
    have tl : ∀ q ∈ l, q.1.tail.length = n := fun q hq => by rw [List.length_tail, hl q hq]; rfl
    have hy' : ∀ q ∈ l, q.1.headD 0 * c + dot q.1.tail y = q.2 := fun q hq => dot_head (hl q hq) c y ▸ hy q hq
    intro q hq
    unfold gauss
    cases hf : l.find? (·.1.headD 0 ≠ 0) with
    | none =>
      have z : ∀ q ∈ l, q.1.headD 0 = 0 := fun q h => by simpa using List.find?_eq_none.1 hf q h
      have := gauss_spec n (l.map fun q => (q.1.tail, q.2)) (fun r hr => by obtain ⟨r, h, rfl⟩ := List.mem_map.1 hr; exact tl r h)
        ⟨y, by simpa using ly, fun r hr => by
          obtain ⟨r, h, rfl⟩ := List.mem_map.1 hr
          have := hy' r h; rw [z r h] at this; show dot r.1.tail y = r.2; grind⟩ _ (List.mem_map.2 ⟨q, hq, rfl⟩)
      show dot q.1 (0 :: _) = _
      rw [dot_head (hl q hq), this]; grind
    | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have iv := Field.mul_inv_cancel (a := p.1.headD 0) (by simpa using List.find?_some hf)
      have ev : ∀ r ∈ l, ∀ v, dot (clear p r).1 v = dot r.1.tail v - r.1.headD 0 * (p.1.headD 0)⁻¹ * dot p.1.tail v :=
        fun r h v => dot_sub _ _ _ v ((tl r h).trans (tl p hp).symm)
      have := gauss_spec n (l.map (clear p))
        (fun r hr => by obtain ⟨r, h, rfl⟩ := List.mem_map.1 hr; simp only [clear, List.length_zipWith, tl r h, tl p hp, Nat.min_self])
        ⟨y, by simpa using ly, fun r hr => by
          obtain ⟨r, h, rfl⟩ := List.mem_map.1 hr
          have a := hy' r h; have b := hy' p hp
          rw [ev r h]; show _ = r.2 - r.1.headD 0 * (p.1.headD 0)⁻¹ * p.2; grind⟩ _ (List.mem_map.2 ⟨q, hq, rfl⟩)
      rw [ev q hq] at this
      change _ = q.2 - q.1.headD 0 * (p.1.headD 0)⁻¹ * p.2 at this
      show dot q.1 (_ :: _) = _
      rw [dot_head (hl q hq)]; grind

def single (K : Type) [Field K] [Mod K X] (g : Nat) (b : X) : Nat → X := fun a => if a = g then b else 0
/-- The combination of the vectors E with the coefficients y. -/
def combine : List (Nat → X) → List K → Nat → X
  | e :: E, c :: y, g => c ⋆ e g + combine E y g
  | _, _, _ => 0
/-- The vectors with one element of bs in one record below m. -/
def units (K : Type) [Field K] [Mod K X] (bs : List X) (m : Nat) : List (Nat → X) :=
  (List.range m).flatMap fun g => bs.map (single K g)
variable {m : Nat} {bs : List X}
omit [DecidableEq K] in
theorem lin_combine {G} {f : (Nat → X) → K} (hf : Lin K G f) : ∀ (E : List (Nat → X)) (y : List K), f (combine E y) = dot (E.map f) y
  | [], _ => hf.zero
  | _ :: _, [] => hf.zero
  | e :: E, c :: y => by
    show f (fun g => c ⋆ e g + combine E y g) = f e * c + dot (E.map f) y
    rw [hf.add, hf.smul, lin_combine hf E y]; show c * f e + _ = _; grind
omit [DecidableEq K] in
theorem combine_append : ∀ (E E' : List (Nat → X)) (y y' : List K), y.length = E.length →
    ∀ g, combine (E ++ E') (y ++ y') g = combine E y g + combine E' y' g
  | [], _, [], _, _, _ => (Mod.zero_add (K := K) _).symm
  | e :: E, E', c :: y, y', h, g => by
    show c ⋆ e g + combine (E ++ E') (y ++ y') g = c ⋆ e g + combine E y g + _
    rw [combine_append E E' y y' (by simpa using h), Mod.add_assoc (K := K)]
omit [DecidableEq K] in
theorem combine_single (κ : X → K) (g a : Nat) : ∀ bs : List X,
    combine (bs.map (single K g)) (bs.map κ) a = if a = g then msum K bs fun b => κ b ⋆ b else 0
  | [] => by show (0 : X) = _; split <;> rfl
  | b :: bs => by
    show κ b ⋆ single K g b a + combine (bs.map (single K g)) (bs.map κ) a = _
    rw [combine_single κ g a bs, single]; split
    · rfl
    · rw [Lss.smul_zero, Mod.zero_add (K := K)]
omit [DecidableEq K] in
/-- Below m, every vector is a combination of the units. -/
theorem units_span (hb : ∀ x : X, ∃ κ : X → K, x = msum K bs fun b => κ b ⋆ b) (v : Nat → X) :
    ∀ m, ∃ y : List K, y.length = (units K bs m).length ∧ ∀ a, combine (units K bs m) y a = if a < m then v a else 0
  | 0 => ⟨[], rfl, fun _ => rfl⟩
  | m + 1 => by
    obtain ⟨y, ly, hy⟩ := units_span hb v m
    obtain ⟨κ, e⟩ := hb (v m)
    have u : units K bs (m + 1) = units K bs m ++ bs.map (single K m) := by
      simp only [units, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨y ++ bs.map κ, by simp only [u, List.length_append, ly, List.length_map], fun a => ?_⟩
    rw [u, combine_append _ _ _ _ ly, hy, combine_single, ← e]
    by_cases c : a = m
    · subst c; rw [if_neg (Nat.lt_irrefl a), if_pos rfl, if_pos (Nat.lt_succ_self a), Mod.zero_add (K := K)]
    · rw [if_neg c, Key.add_zero K]; by_cases c' : a < m
      · rw [if_pos c', if_pos (by omega)]
      · rw [if_neg c', if_neg (by omega)]

/-- Each equation in O, read in the coordinates co, with its coefficients on the vectors E. -/
def rows (E : List (Nat → X)) (co : List (O → K)) (l : List (((Nat → X) → O) × O)) : List (List K × K) :=
  l.flatMap fun p => co.map fun c => (E.map fun e => c (p.1 e), c p.2)
/-- Evaluate each map once on each unit and coordinate, eliminate, and combine the units. -/
def solveK (bs : List X) (co : List (O → K)) (m : Nat) (l : List (((Nat → X) → O) × O)) : Nat → X :=
  combine (units K bs m) (gauss (units K bs m).length (rows (units K bs m) co l))

end Frm.Ad.Eng
