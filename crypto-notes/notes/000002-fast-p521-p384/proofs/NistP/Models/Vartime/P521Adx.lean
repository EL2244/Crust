import NistP.Models.Vartime.P521AdxHorner
import NistP.Formulas.Standard.Zaddu5m2s

/-!
# P-521, ADX design, variable time: the sum of a list of steps

All tables are affine.  The steps are read from the highest down; in the second form of the method, two steps at one
position are first added as affine points.  An inversion of zero, too many steps, or an exceptional addition give
`Z = 0`; `P521AdxLive` shows that nothing else does.
-/
namespace NistP.Models.Vartime.P521Adx
open NistP.Formulas NistP.Vartime Finset
open TurnOps (signed)

variable {C : Curve}

/-! ## Sums of pairs -/

/-- The sum of two affine points, from the inverse `i` of the difference of their x-coordinates. -/
def chord {F : Type} [Field F] (i : F) (p q : F × F) : F × F :=
  let l := i * (q.2 - p.2)
  (l ^ 2 - p.1 - q.1, l * (p.1 - (l ^ 2 - p.1 - q.1)) - p.2)

theorem chord_ok {P Q : C.Point} {p q : C.F × C.F} {i : C.F} (hP : IsAff P p.1 p.2) (hQ : IsAff Q q.1 q.2)
    (hi : i * (q.1 - p.1) = 1) : IsAff (P + Q) (chord i p q).1 (chord i p q).2 :=
  hP.add hQ (fun h => by simp [h] at hi) (by linear_combination (p.2 - q.2) * hi)

/-- One step of the way back through a chain of products: `w` is the inverse of the product `a d`. -/
theorem back_link {F : Type} [Field F] {w a d : F} (h : w * (a * d) = 1) : w * a * d = 1 ∧ w * d * a = 1 :=
  ⟨by linear_combination h, by linear_combination h⟩

/-! ## Tables of eight -/
section Eight
variable {F : Type} [Field F] (x y : F)

/-- `(2 i + 1) P` as `(X, Y)` and `2 P` as `(D, E)`, over `z`: the list `[X, Y, D, E, z]`. -/
def link : ℕ → List F
  | 0 =>
    let k := y ^ 2
    let l := 3 * (x ^ 2 - 1) / 2
    [x * k, k ^ 2, l ^ 2 - 2 * (x * k), l * (x * k - (l ^ 2 - 2 * (x * k))) - k ^ 2, y]
  | i + 1 =>
    let s := link i
    zaddu_5m2s.prog.eval [s.getD 2 0, s.getD 3 0, s.getD 0 0, s.getD 1 0, s.getD 4 0]

/-- The inverse of the denominator of link `7 - j`, from the inverse `w` of the last. -/
def back (w : F) : ℕ → F
  | 0 => w
  | j + 1 => back w j * ((link x y (6 - j)).getD 2 0 - (link x y (6 - j)).getD 0 0)

def eight (w : F) (i : ℕ) : F × F :=
  if i = 0 then (x, y) else
  let v := back x y w (7 - i)
  ((link x y i).getD 0 0 * v ^ 2, (link x y i).getD 1 0 * (v ^ 2 * v))

end Eight

private theorem link_ok {P : C.Point} {x y : C.F} (hP : IsAff P x y) (i : ℕ) : ∃ X Y D E z, link x y i = [X, Y, D, E, z] ∧
    (link x y (i + 1)).getD 4 0 = z * (D - X) ∧
    (z ≠ 0 → Rep.jac ((2 * (i : ℤ) + 1) • P) X Y z ∧ Rep.jac ((2 : ℤ) • P) D E z) := by
  have next : ∀ i X Y D E z, link x y i = [X, Y, D, E, z] → (link x y (i + 1)).getD 4 0 = z * (D - X) := by
    intro i X Y D E z e
    obtain ⟨_, _, _, _, z', e'⟩ := zaddu_5m2s.shape D E X Y z
    simp only [link, e, e', List.getD_cons_zero, List.getD_cons_succ]
    exact zaddu_5m2s.lines e' (by intros; subst_vars; rfl)
  induction i with
  | zero =>
    refine ⟨_, _, _, _, _, rfl, next 0 _ _ _ _ _ rfl, fun hy => ⟨⟨x, y, by simpa using hP, hy, rfl, by ring⟩, ?_⟩⟩
    have h2 := C.two_ne'
    have := hP.double (l := 3 * (x ^ 2 - 1) / 2 / y) (mul_ne_zero h2 hy) (by field_simp; ring)
    exact ⟨_, _, by rwa [two_zsmul], hy, by field_simp, by field_simp⟩
  | succ i ih =>
    obtain ⟨X, Y, D, E, z, e, hz, h⟩ := ih
    obtain ⟨X', Y', D', E', z', e'⟩ := zaddu_5m2s.shape D E X Y z
    have e₁ : link x y (i + 1) = [X', Y', D', E', z'] := by
      simp only [link, e, e', List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨_, _, _, _, _, e₁, next _ _ _ _ _ _ e₁, fun h' => ?_⟩
    rw [e₁] at hz
    obtain ⟨a, b⟩ := h (left_ne_zero_of_mul (show z * (D - X) ≠ 0 from hz ▸ h'))
    have o := not_or.1 fun c => h' (zaddu_5m2s.case1 C.two_ne' C.three_ne' b a e' c)
    obtain ⟨c, d⟩ := zaddu_5m2s.correct C.two_ne' C.three_ne' b a e' o.1 o.2
    exact ⟨by convert c using 1; push_cast; module, d⟩

/-- STATUS: If `w` is the inverse of the last denominator, the table holds `P, 3 P, .., 15 P` in affine coordinates. -/
theorem eight_ok {P : C.Point} {x y w : C.F} (hP : IsAff P x y) (hw : w * (link x y 7).getD 4 0 = 1) {i : ℕ}
    (hi : i < 8) : IsAff ((2 * (i : ℤ) + 1) • P) (eight x y w i).1 (eight x y w i).2 := by
  have inv : ∀ j ≤ 7, back x y w j * (link x y (7 - j)).getD 4 0 = 1 := by
    intro j hj
    induction j with
    | zero => exact hw
    | succ j ih =>
      obtain ⟨X, Y, D, E, z, e, hz, -⟩ := link_ok hP (6 - j)
      have := ih (by omega)
      rw [show 7 - j = 6 - j + 1 by omega, hz] at this
      rw [back, show 7 - (j + 1) = 6 - j by omega, e]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      linear_combination this
  unfold eight
  split
  · subst i; simpa using hP
  obtain ⟨X, Y, D, E, z, e, -, h⟩ := link_ok hP i
  have := inv (7 - i) (by omega)
  rw [show 7 - (7 - i) = i by omega, e] at this
  simp only [e, List.getD_cons_zero, List.getD_cons_succ] at this ⊢
  obtain ⟨u, v, a, -, rfl, rfl⟩ := (h fun h0 => by simp [h0] at this).1
  generalize back x y w (7 - i) = t at *
  rwa [show u * z ^ 2 * t ^ 2 = u * (t * z) ^ 2 by ring, show v * z ^ 3 * (t ^ 2 * t) = v * (t * z) ^ 3 by ring, this,
    one_pow, one_pow, mul_one, mul_one]

/-! ## The sum -/
section Model
variable {F : Type} [Field F] [DecidableEq F] (paired : Bool) (entry : ℕ → ℕ → F × F)

def point (s : PosStep) : F × F := entry s.table s.index

/-- The second point of a pair, with the product of the signs. -/
def mate (a b : PosStep) : F × F :=
  ((point entry b).1, if b.neg ^^ a.neg then -(point entry b).2 else (point entry b).2)

/-- Whether the first two steps are added as a pair; `c` pairs have been made. -/
def joins (c : ℕ) (a b : PosStep) : Bool := paired && a.pos == b.pos && c < 48

/-- Position, point and sign of each addition, the highest first. -/
def items : ℕ → List PosStep → List (ℕ × (F × F) × Bool)
  | _, [] => []
  | _, [a] => [(a.pos, point entry a, a.neg)]
  | c, a :: b :: r =>
    if joins paired c a b then
      (a.pos, chord ((point entry b).1 - (point entry a).1)⁻¹ (point entry a) (mate entry a b), a.neg) :: items (c + 1) r
    else (a.pos, point entry a, a.neg) :: items c (b :: r)

/-- No pair has equal x-coordinates. -/
def pairsOk : ℕ → List PosStep → Bool
  | c, a :: b :: r =>
    if joins paired c a b then (point entry b).1 ≠ (point entry a).1 && pairsOk (c + 1) r else pairsOk c (b :: r)
  | _, _ => true

/-- The number of single steps into the constant tables. -/
def copies : ℕ → List PosStep → ℕ
  | c, a :: b :: r => if joins paired c a b then copies (c + 1) r else a.table / 2 + copies c (b :: r)
  | _, [a] => a.table / 2
  | _, [] => 0

def lowest {α : Type} (l : List (ℕ × α)) : ℕ := (l.head?.map (·.1)).getD 0

/-- After each addition, the doublings down to the next position. -/
def gaps {α : Type} : List (ℕ × α) → List (α × ℕ)
  | [] => []
  | a :: r => (a.2, a.1 - lowest r) :: gaps r

/-- The sum of the steps; `ok` says that the inversion for the tables went through. -/
def coreSum (ok : Bool) (steps : List PosStep) : Jac F :=
  match items paired entry 0 steps.reverse with
  | [] => (0, 0, 0)
  | a :: r =>
    if 176 < steps.length ∨ 70 < copies paired 0 steps.reverse then (0, 0, 0) else
    let s := horner (a.2.1.1, if a.2.2 then -a.2.1.2 else a.2.1.2, 1) (a.1 - lowest r)
      ((gaps r).map fun e => (e.1.1, e.1.2, e.2))
    (s.1, s.2.1, if ok && pairsOk paired entry 0 steps.reverse then s.2.2 else 0)

end Model

section Proof
variable {A : Type} [AddCommGroup A]

private def weight (l : List (ℕ × A)) : A := (l.map fun g => (2 : ℤ) ^ g.1 • g.2).sum

private theorem gaps_fold : ∀ (l : List (ℕ × A)) (p : ℕ) (B : A), List.IsChain (· ≥ ·) (p :: l.map (·.1)) →
    (gaps l).foldl (fun S g => (2 : ℤ) ^ g.2 • (S + g.1)) ((2 : ℤ) ^ (p - lowest l) • B) = (2 : ℤ) ^ p • B + weight l
  | [], p, B, _ => by simp [gaps, lowest, weight]
  | a :: r, p, B, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    rw [gaps, List.foldl_cons, gaps_fold r a.1 _ h2, smul_add, smul_smul, ← pow_add]
    simp only [lowest, List.head?_cons, Option.map_some, Option.getD_some, weight, List.map_cons, List.sum_cons]
    rw [Nat.add_sub_cancel' h1, add_assoc]

private theorem total (P : ℕ → A) (m : ℕ) : ∀ l : List PosStep, (∀ s ∈ l, s.table < m) →
    ∑ t ∈ range m, tableValue l t • P t = (l.map fun s => (2 : ℤ) ^ s.pos • s.operand P).sum
  | [], _ => by simp [tableValue]
  | a :: l, h => by
    have := total P m l fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp only [tableValue, List.map_cons, List.sum_cons, add_smul, sum_add_distrib, ite_smul, zero_smul] at this ⊢
    rw [this, sum_ite_eq, ite_eq_left (mem_range.2 (h a (List.mem_cons_self ..))), PosStep.operand, smul_smul, mul_comm]

private theorem chain_of_rising : ∀ {l : List PosStep}, rising l → List.IsChain (fun a b => a.pos ≤ b.pos) l
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: b :: r, h => by
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons_cons h.1 (chain_of_rising h.2)

variable {paired : Bool} {entry : ℕ → ℕ → C.F × C.F} {T : ℕ → C.Point}

private abbrev Stands (e : ℕ × (C.F × C.F) × Bool) (g : ℕ × C.Point) : Prop :=
  e.1 = g.1 ∧ ∃ Q, IsAff Q e.2.1.1 e.2.1.2 ∧ g.2 = signed e.2.2 Q

private theorem operand_eq (s : PosStep) : s.operand T = signed s.neg ((2 * (s.index : ℤ) + 1) • T s.table) := by
  unfold PosStep.operand PosStep.digit signed
  cases s.neg <;> simp [← neg_smul]

private theorem items_ok (c : ℕ) (l : List PosStep)
    (h : ∀ s ∈ l, IsAff ((2 * (s.index : ℤ) + 1) • T s.table) (point entry s).1 (point entry s).2)
    (hp : pairsOk paired entry c l) (p : ℕ) (hs : List.IsChain (· ≥ ·) (p :: l.map (·.pos))) :
    ∃ l', List.Forall₂ Stands (items paired entry c l) l' ∧ List.IsChain (· ≥ ·) (p :: l'.map (·.1)) ∧
      weight l' = (l.map fun s => (2 : ℤ) ^ s.pos • s.operand T).sum := by
  fun_induction items paired entry c l generalizing p with
  | case1 => exact ⟨[], .nil, hs, rfl⟩
  | case2 c a =>
    exact ⟨[(a.pos, a.operand T)], .cons ⟨rfl, _, h a (by simp), operand_eq a⟩ .nil, hs, rfl⟩
  | case3 c a b r j ih =>
    simp only [pairsOk, j, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [joins, Bool.and_eq_true, beq_iff_eq] at j
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hs
    obtain ⟨l', f, g, w⟩ := ih (fun s hs => h s (by simp [hs])) hp.2 a.pos (j.1.2 ▸ (List.isChain_cons_cons.1 h2).2)
    have hb : IsAff (signed (b.neg ^^ a.neg) ((2 * (b.index : ℤ) + 1) • T b.table)) (mate entry a b).1 (mate entry a b).2 := by
      unfold mate
      cases (b.neg ^^ a.neg)
      exacts [h b (by simp), (h b (by simp)).neg]
    refine ⟨(a.pos, a.operand T + b.operand T) :: l', .cons ⟨rfl, _,
      chord_ok (h a (by simp)) hb (inv_mul_cancel₀ (sub_ne_zero.2 hp.1)), ?_⟩ f, .cons_cons h1 g, ?_⟩
    · simp only [operand_eq]
      cases a.neg <;> cases b.neg <;> simp [signed, add_comm]
    · simp only [weight, List.map_cons, List.sum_cons, zsmul_add, ← j.1.2, add_assoc] at w ⊢
      rw [w]
  | case4 c a b r j ih =>
    simp only [pairsOk, j] at hp
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hs
    obtain ⟨l', f, g, w⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) hp a.pos h2
    refine ⟨(a.pos, a.operand T) :: l', .cons ⟨rfl, _, h a (by simp), operand_eq a⟩ f, .cons_cons h1 g, ?_⟩
    simp only [weight, List.map_cons, List.sum_cons] at w ⊢
    rw [w]

private theorem gaps_stand : ∀ {l : List (ℕ × (C.F × C.F) × Bool)} {l' : List (ℕ × C.Point)}, List.Forall₂ Stands l l' →
    lowest l = lowest l' ∧ List.Forall₂ (fun e g => e.2.2 = g.2 ∧ ∃ Q, IsAff Q e.1.1 e.1.2 ∧ g.1 = signed e.2.1 Q)
      ((gaps l).map fun e => (e.1.1, e.1.2, e.2)) (gaps l')
  | _, _, .nil => ⟨rfl, .nil⟩
  | _, _, .cons h t => ⟨h.1, .cons ⟨by simp only [h.1, (gaps_stand t).1], h.2⟩ (gaps_stand t).2⟩

end Proof

/-- The tables hold odd multiples of the four points. -/
def EntriesOk (w : ℕ) (P₀ P₁ : C.Point) (sizes : List ℕ) (entry : ℕ → ℕ → C.F × C.F) : Prop :=
  ∀ t i, i < sizes.getD t 0 → IsAff ((2 * (i : ℤ) + 1) • tables w P₀ P₁ t) (entry t i).1 (entry t i).2

/-- STATUS: P-521, ADX design, variable time, with or without sums of pairs: if the tables are right whenever their inversion
went through, then for every list of steps that passes the check the field-level model gives `Z = 0` or Jacobian
coordinates of the sum. -/
theorem coreSum_correct {paired ok : Bool} {entry : ℕ → ℕ → C.F × C.F} {w : ℕ} {P₀ P₁ : C.Point} {sizes : List ℕ}
    (he : ok → EntriesOk w P₀ P₁ sizes entry) {steps : List PosStep} {ks : List ℤ} (hs : checkSteps sizes ks steps) :
    let r := coreSum paired entry ok steps
    SumResult w P₀ P₁ steps r.1 r.2.1 r.2.2 := by
  intro r hz
  have hne : steps ≠ [] := by rintro rfl; exact hz rfl
  obtain ⟨hall, hsum⟩ := runSteps_of_check hs hne (tables w P₀ P₁)
  refine ⟨hne, ?_⟩
  simp only [checkSteps, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hs
  rw [hsum, sum_congr rfl fun t ht => by rw [← hs.2 t (mem_range.1 ht)], total _ _ _ fun s h => (hall s h).1,
    ← List.sum_reverse, ← List.map_reverse]
  simp only [r, coreSum] at hz ⊢
  split at hz
  · exact absurd rfl hz
  rename_i a l e
  split at hz
  · exact absurd rfl hz
  rename_i hr
  simp only [hr, ite_false] at hz ⊢
  split at hz
  swap
  · exact absurd rfl hz
  rename_i hok
  rw [ite_eq_left hok]
  simp only [Bool.and_eq_true] at hok
  obtain ⟨top, htop⟩ : ∃ p, List.IsChain (· ≥ ·) (p :: steps.reverse.map (·.pos)) := by
    have : List.IsChain (· ≥ ·) (steps.reverse.map (·.pos)) := by
      rw [List.isChain_map, List.isChain_reverse]; exact chain_of_rising hs.1.1.2
    cases g : steps.reverse.map (·.pos) with
    | nil => exact ⟨0, .singleton _⟩
    | cons b _ => exact ⟨b, .cons_cons le_rfl (g ▸ this)⟩
  obtain ⟨l', f, g, hw⟩ := items_ok (T := tables w P₀ P₁) 0 steps.reverse
    (fun s h => he hok.1 _ _ (hall s (List.mem_reverse.1 h)).2) hok.2 top htop
  rw [e] at f
  obtain ⟨b, l'', ⟨e1, Q, hQ, e2⟩, f', rfl⟩ := List.forall₂_cons_left_iff.1 f
  have start : JacOk b.2 (a.2.1.1, if a.2.2 then -a.2.1.2 else a.2.1.2, 1) := fun _ => by
    rw [e2]
    cases a.2.2
    · exact ⟨_, _, hQ, one_ne_zero, by simp, by simp⟩
    · exact ⟨_, _, hQ.neg, one_ne_zero, by simp, by simp⟩
  obtain ⟨x, y, k, -, ex, ey⟩ := horner_ok start (a.1 - lowest l) (gaps_stand f').2 hz
  rw [e1, (gaps_stand f').1, gaps_fold _ _ _ (List.isChain_cons_cons.1 g).2] at k
  rw [← hw, ex, ey, mul_div_cancel_right₀ _ (pow_ne_zero 2 hz), mul_div_cancel_right₀ _ (pow_ne_zero 3 hz)]
  exact k

end NistP.Models.Vartime.P521Adx
