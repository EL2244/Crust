import NistP.Protocol.Vartime
import NistP.Models.Common.Chars
import NistP.Formulas.OverRep
import NistP.Formulas.Standard.DblJac3m5s
import NistP.Formulas.Standard.MaddJac8m3s
import NistP.Formulas.Addition.MaddTangentY10m3s
import NistP.Formulas.Doubling.SlopeEntryAffine2m3s
import NistP.Formulas.Doubling.SlopeEntry1m2s
import NistP.Formulas.Doubling.DblSlope3m4s
import NistP.Formulas.Doubling.DblSlopeLast2m1s

/-!
# P-521, ADX design, variable time: Horner's rule

The pieces of the loop on field elements, scaled as in one of three orders (the other two orders give the same
points in another scale), and the loop itself.  Nothing tests for exceptional
additions: they make `Z = 0`, and zero stays.  Each lemma says that a piece whose result has `Z ≠ 0` was right.
-/
namespace NistP.Models.Vartime.P521Adx
open NistP.Formulas NistP.Vartime

variable {C : Curve}

abbrev Jac (F : Type) := F × F × F

/-- The state within a run of doublings.  Of `y` and `z` only the product counts, of `H` only the square. -/
structure Slope (F : Type) where
  (u nu m y H z : F)

section Pieces
variable {F : Type} [Field F]

def single (s : Jac F) : Jac F :=
  let r := dbl_jac_3m5s.prog.eval [s.1, s.2.1, s.2.2]
  (r.getD 0 0, r.getD 1 0, r.getD 2 0)

def tangent (s : Jac F) : Slope F :=
  let r := slope_entry_affine_2m3s.prog.eval [s.1, s.2.1, s.2.2, 2⁻¹]
  ⟨r.getD 2 0 / 2, r.getD 0 0, r.getD 1 0, s.2.1, 2 * r.getD 3 0, s.2.2⟩

def chain (s : Slope F) : Slope F :=
  let r := dbl_slope_3m4s.prog.eval [s.nu, s.m, 2 * s.u, s.H / 2, s.y, s.z]
  ⟨r.getD 2 0 / 2, r.getD 0 0, r.getD 1 0, r.getD 4 0 / 2, -2 * r.getD 3 0, 2 * r.getD 5 0⟩

/-- The term `432 (m - ν ^ 2)` is zero on valid states; the method's values have it. -/
def leave (s : Slope F) : Jac F :=
  let r := dbl_slope_last_2m1s.prog.eval [s.nu, s.m, 2 * s.u, s.H / 2, s.y, s.z]
  (4 * r.getD 0 0, -8 * r.getD 1 0 + 432 * (s.m - s.nu ^ 2), 2 * r.getD 2 0)

def add (s : Jac F) (q : F × F) : Jac F :=
  let r := madd_jac_8m3s.prog.eval [s.1, s.2.1, s.2.2, q.1, q.2]
  (4 * r.getD 0 0, -8 * r.getD 1 0, -2 * r.getD 2 0)

def addChain (s : Jac F) (q : F × F) : Slope F :=
  let r := madd_tangent_y_10m3s.prog.eval [s.1, s.2.1, s.2.2, q.1, q.2]
  let t := slope_entry_1m2s.prog.eval r
  ⟨t.getD 2 0 / 2, t.getD 0 0, t.getD 1 0, -t.getD 4 0 / 8, 2 * t.getD 3 0, -8 * t.getD 5 0⟩

/-- `n ≥ 1` doublings; the point is negated if `n` is even. -/
def run (n : ℕ) (s : Slope F) : Jac F := leave (chain^[n - 1] s)

/-- The accumulator, and whether it holds minus the sum. -/
abbrev State (F : Type) := Jac F × Bool

def doublings (n : ℕ) (s : State F) : State F :=
  if n = 0 then s else if n = 1 then (single s.1, s.2) else (run n (tangent s.1), s.2 ^^ n % 2 == 0)

/-- The addition of the point `q`, or of its negative if `neg` is set, and `n` doublings. -/
def step (s : State F) (q : F × F) (neg : Bool) (n : ℕ) : State F :=
  let q' := (q.1, if neg ^^ s.2 then -q.2 else q.2)
  if n ≤ 1 then doublings n (add s.1 q', s.2) else (run n (addChain s.1 q'), s.2 ^^ n % 2 == 0)

def finish (s : State F) : Jac F := (s.1.1, if s.2 then -s.1.2.1 else s.1.2.1, s.1.2.2)

/-- `n` doublings, then for each member of the list an addition and doublings. -/
def horner (s : Jac F) (n : ℕ) (l : List ((F × F) × Bool × ℕ)) : Jac F :=
  finish (l.foldl (fun s e => step s e.1 e.2.1 e.2.2) (doublings n (s, false)))

end Pieces

/-- `Z = 0`, or the coordinates are those of `P`. -/
def JacOk (P : C.Point) (s : Jac C.F) : Prop := s.2.2 ≠ 0 → Rep.jac P s.1 s.2.1 s.2.2

def SlopeOk (P : C.Point) (s : Slope C.F) : Prop :=
  s.z ≠ 0 → ∃ k Y Z, Rep.jacSlope P s.nu s.m (2 * s.u) k Y Z ∧ s.H ^ 2 = 4 * k ^ 2 ∧ s.y * s.z = Y * Z

variable {P T : C.Point}

private theorem two_ne {P : C.Point} (h : P ≠ 0) : (2 : ℤ) • P ≠ 0 := C.small_smul_ne h (m := 2) (by norm_num) (by norm_num)

private theorem half2 (u : C.F) : 2 * (u / 2) = u := mul_div_cancel₀ u C.two_ne'

theorem single_ok {s : Jac C.F} (h : JacOk P s) : JacOk ((2 : ℤ) • P) (single s) := by
  obtain ⟨X, Y, Z⟩ := s
  obtain ⟨X', Y', Z', e⟩ := dbl_jac_3m5s.shape X Y Z
  simp only [JacOk, single, e, List.getD_cons_zero, List.getD_cons_succ] at h ⊢
  intro hz
  have j := h fun h0 => hz (dbl_jac_3m5s.case2 (b := 0) C.two_ne' C.three_ne' e h0)
  exact dbl_jac_3m5s.correct C.two_ne' C.three_ne' j e (two_ne j.over.1.ne_zero)

theorem tangent_ok {s : Jac C.F} (h : JacOk P s) : SlopeOk P (tangent s) := by
  obtain ⟨X, Y, Z⟩ := s
  obtain ⟨nu, m, U, k, e⟩ := slope_entry_affine_2m3s.shape X Y Z 2⁻¹
  simp only [JacOk, SlopeOk, tangent, e, List.getD_cons_zero, List.getD_cons_succ, half2] at h ⊢
  intro hz
  obtain ⟨x, y, a, -, rfl, rfl⟩ := h hz
  have h2 : (2 : C.F) * 2⁻¹ = 1 := mul_inv_cancel₀ C.two_ne'
  refine ⟨k, _, Z, ?_, by ring, rfl⟩
  refine slope_entry_affine_2m3s.lines e ?_
  intros; subst_vars
  exact ⟨x, y, a, hz, rfl, by linear_combination (Z ^ 2 - x * Z ^ 2) * (3 * (x * Z ^ 2) + 3 * Z ^ 2) * h2, rfl, rfl, by ring⟩

theorem chain_ok {s : Slope C.F} (h : SlopeOk P s) : SlopeOk ((-2 : ℤ) • P) (chain s) := by
  obtain ⟨u, nu, m, y, H, z⟩ := s
  obtain ⟨nu', m', U', k', Y', Z', X3, e⟩ := dbl_slope_3m4s.shape nu m (2 * u) (H / 2) y z
  simp only [SlopeOk, chain, e, List.getD_cons_zero, List.getD_cons_succ, half2] at h ⊢
  intro hz
  obtain ⟨k, Y, Z, j, hH, hy⟩ := h fun h0 =>
    hz (by rw [dbl_slope_3m4s.case2 (a := 0) (b := 0) C.two_ne' C.three_ne' e h0, mul_zero])
  have hk : (H / 2) ^ 2 = k ^ 2 := by have := C.two_ne'; field_simp; linear_combination hH
  obtain ⟨n₂, m₂, U₂, k₂, Y₂, Z₂, X₂, e₂⟩ := dbl_slope_3m4s.shape nu m (2 * u) k Y Z
  have : nu' = n₂ ∧ m' = m₂ ∧ U' = U₂ ∧ k' = k₂ ∧ Y' = Y₂ ∧ Z' = Z₂ :=
    dbl_slope_3m4s.lines e fun _ a0 a1 a2 a3 a4 _ a6 a7 => dbl_slope_3m4s.lines e₂ fun _ b0 b1 b2 b3 b4 _ b6 b7 => by
      have : Y' = Y₂ := by rw [a1, b1, a0, b0]; linear_combination 8 * hk
      subst this
      obtain rfl : k' = k₂ := a2.trans b2.symm
      obtain rfl : nu' = n₂ := by rw [a3, b3, a0, b0]
      obtain rfl : m' = m₂ := a4.trans b4.symm
      exact ⟨rfl, rfl, a6.trans b6.symm, rfl, rfl, by rw [a7, b7, hy]⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
  obtain ⟨_, _, a, -⟩ := id j
  exact ⟨_, _, _, (dbl_slope_3m4s.correct C.two_ne' C.three_ne' j e₂ (two_ne a.ne_zero)).1, by ring,
    by have := C.two_ne'; field_simp⟩

theorem leave_ok {s : Slope C.F} (h : SlopeOk P s) : JacOk ((2 : ℤ) • P) (leave s) := by
  obtain ⟨u, nu, m, y, H, z⟩ := s
  obtain ⟨X', Y', Z', e⟩ := dbl_slope_last_2m1s.shape nu m (2 * u) (H / 2) y z
  simp only [SlopeOk, JacOk, leave, e, List.getD_cons_zero, List.getD_cons_succ] at h ⊢
  intro hz
  obtain ⟨k, Y, Z, j, hH, hy⟩ := h fun h0 =>
    hz (by rw [dbl_slope_last_2m1s.case2 (a := 0) (b := 0) C.two_ne' C.three_ne' e h0, mul_zero])
  have hk : (H / 2) ^ 2 = k ^ 2 := by have := C.two_ne'; field_simp; linear_combination hH
  obtain ⟨X₂, Y₂, Z₂, e₂⟩ := dbl_slope_last_2m1s.shape nu m (2 * u) k Y Z
  have : X' = X₂ ∧ Y' = Y₂ ∧ Z' = Z₂ :=
    dbl_slope_last_2m1s.lines e fun a0 a1 a2 => dbl_slope_last_2m1s.lines e₂ fun b0 b1 b2 =>
      ⟨a0.trans b0.symm, by rw [a1, b1]; linear_combination 216 * hk, by rw [a2, b2, hy]⟩
  obtain ⟨rfl, rfl, rfl⟩ := this
  obtain ⟨_, _, a, -, -, -, hm, -⟩ := id j
  obtain ⟨x', y', b, -, e1, e2⟩ := dbl_slope_last_2m1s.correct C.two_ne' C.three_ne' j e₂ (two_ne a.ne_zero)
  exact ⟨x', -y', by simpa using b.neg, hz, by rw [e1]; ring, by rw [e2, hm]; ring⟩

private theorem apart {X Y Z x y : C.F} (j : Rep.jac P X Y Z) (hT : IsAff T x y) (h : x * Z ^ 2 - X ≠ 0) :
    P ≠ T ∧ P ≠ -T := by
  obtain ⟨x', y', a, hz, rfl, -⟩ := j
  have : x' ≠ x := fun e => h (by rw [e, sub_self])
  exact ⟨fun e => this ((a.x_eq_iff hT).2 (.inl e)), fun e => this ((a.x_eq_iff hT).2 (.inr e))⟩

theorem add_ok {s : Jac C.F} {q : C.F × C.F} (h : JacOk P s) (hT : IsAff T q.1 q.2) : JacOk (P + T) (add s q) := by
  obtain ⟨X, Y, Z⟩ := s
  obtain ⟨X', Y', Z', e⟩ := madd_jac_8m3s.shape X Y Z q.1 q.2
  simp only [JacOk, add, e, List.getD_cons_zero, List.getD_cons_succ] at h ⊢
  intro hz
  have : Z' = Z * (q.1 * Z ^ 2 - X) := madd_jac_8m3s.lines e (by intros; subst_vars; rfl)
  have hz' := right_ne_zero_of_mul hz
  rw [this] at hz'
  have j := h (left_ne_zero_of_mul hz')
  have o := apart j hT (right_ne_zero_of_mul hz')
  obtain ⟨x', y', b, -, e1, e2⟩ := madd_jac_8m3s.correct C.two_ne' C.three_ne' j ⟨_, _, hT, rfl, rfl⟩ e o.1 o.2
  exact ⟨x', y', b, hz, by rw [e1]; ring, by rw [e2]; ring⟩

theorem addChain_ok {s : Jac C.F} {q : C.F × C.F} (h : JacOk P s) (hT : IsAff T q.1 q.2) :
    SlopeOk (P + T) (addChain s q) := by
  obtain ⟨X, Y, Z⟩ := s
  obtain ⟨X', Y', Z', L, e⟩ := madd_tangent_y_10m3s.shape X Y Z q.1 q.2
  obtain ⟨nu, m, U, k, Y₂, Z₂, e₂⟩ := slope_entry_1m2s.shape X' Y' Z' L
  simp only [JacOk, SlopeOk, addChain, e, e₂, List.getD_cons_zero, List.getD_cons_succ, half2] at h ⊢
  intro hz
  have z₁ : Z' = (q.1 * Z ^ 2 - X) * Z := madd_tangent_y_10m3s.lines e (by intros; subst_vars; rfl)
  have z₂ : Z₂ = 2 * Z' := slope_entry_1m2s.lines e₂ (by intros; assumption)
  have hz' := right_ne_zero_of_mul (z₂ ▸ right_ne_zero_of_mul hz)
  rw [z₁] at hz'
  have j := h (right_ne_zero_of_mul hz')
  have o := apart j hT (left_ne_zero_of_mul hz')
  obtain ⟨x', y', b, hz₁, e1, e2, e3⟩ :=
    madd_tangent_y_10m3s.correct C.two_ne' C.three_ne' j ⟨_, _, hT, rfl, rfl⟩ e o.1 o.2
  refine ⟨k, Y₂, Z₂, slope_entry_1m2s.correct C.two_ne' C.three_ne' ⟨x', y', b, hz₁, e1,
    mul_left_cancel₀ C.two_ne' (by rw [e2]; ring)⟩ e3 e₂, by ring, ?_⟩
  have : (8 : C.F) ≠ 0 := by rw [show (8 : C.F) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 C.two_ne'
  field_simp

open TurnOps (signed signed_dbls)

theorem run_ok {s : Slope C.F} {flip : Bool} (h : SlopeOk (signed flip P) s) {n : ℕ} (hn : 1 ≤ n) :
    JacOk (signed (flip ^^ n % 2 == 0) ((2 : ℤ) ^ n • P)) (run n s) := by
  have all : ∀ d, SlopeOk ((-2 : ℤ) ^ d • signed flip P) (chain^[d] s) := fun d => by
    induction d with
    | zero => simpa using h
    | succ d ih => rw [Function.iterate_succ_apply', pow_succ', mul_smul]; exact chain_ok ih
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have := leave_ok (all d)
  rw [signed_dbls] at this
  rw [show ((d + 1) % 2 == 0) = (d % 2 == 1) by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega, pow_succ', mul_smul]
  revert this
  cases (flip ^^ d % 2 == 1) <;> simp only [signed, run, Nat.add_sub_cancel, ite_true, zsmul_neg'] <;> exact id

/-- `Z = 0`, or the state stands for `P`. -/
def StateOk (P : C.Point) (s : State C.F) : Prop := JacOk (signed s.2 P) s.1

theorem doublings_ok {s : State C.F} (h : StateOk P s) (n : ℕ) : StateOk ((2 : ℤ) ^ n • P) (doublings n s) := by
  unfold doublings
  split
  · subst n; simpa using h
  split
  · subst n
    have := single_ok h
    revert this
    cases e : s.2 <;> simp only [StateOk, signed, pow_one, ite_true, zsmul_neg'] <;> exact id
  · exact run_ok (tangent_ok h) (by omega)

theorem step_ok {s : State C.F} {q : C.F × C.F} (h : StateOk P s) (hT : IsAff T q.1 q.2) (neg : Bool) (n : ℕ) :
    StateOk ((2 : ℤ) ^ n • (P + signed neg T)) (step s q neg n) := by
  have e : signed s.2 P + signed (neg ^^ s.2) T = signed s.2 (P + signed neg T) := by
    cases s.2 <;> cases neg <;> simp [signed, add_comm]
  have hq : IsAff (signed (neg ^^ s.2) T) q.1 (if neg ^^ s.2 then -q.2 else q.2) := by
    cases (neg ^^ s.2)
    exacts [hT, hT.neg]
  unfold step
  simp only
  split
  · exact doublings_ok (s := (_, s.2)) (show JacOk _ _ from e ▸ add_ok h hq) n
  · exact run_ok (e ▸ addChain_ok h hq) (by omega)

/-- STATUS: P-521, ADX design, variable time: the loop over a list of affine points, signs and numbers of doublings gives
`Z = 0` or Jacobian coordinates of the value of the same loop in the group. -/
theorem horner_ok {s : Jac C.F} (h : JacOk P s) (n : ℕ) {l : List ((C.F × C.F) × Bool × ℕ)}
    {l' : List (C.Point × ℕ)}
    (hl : List.Forall₂ (fun e g => e.2.2 = g.2 ∧ ∃ T, IsAff T e.1.1 e.1.2 ∧ g.1 = signed e.2.1 T) l l') :
    JacOk (l'.foldl (fun A g => (2 : ℤ) ^ g.2 • (A + g.1)) ((2 : ℤ) ^ n • P)) (horner s n l) := by
  have h0 : StateOk ((2 : ℤ) ^ n • P) (doublings n (s, false)) := doublings_ok (s := (s, false)) h n
  unfold horner
  generalize doublings n (s, false) = t at h0
  generalize (2 : ℤ) ^ n • P = A at h0
  induction hl generalizing t A with
  | nil =>
    intro hz
    obtain ⟨x, y, a, -, e1, e2⟩ := h0 hz
    obtain ⟨t, _ | _⟩ := t
    · exact ⟨x, y, a, hz, e1, e2⟩
    · exact ⟨x, -y, by simpa [signed] using a.neg, hz, e1, by simp [finish, show t.2.1 = _ from e2]⟩
  | cons hab _ ih =>
    obtain ⟨e, T, hT, g⟩ := hab
    exact ih _ _ (by simp only [← e, g]; exact step_ok h0 hT _ _)

end NistP.Models.Vartime.P521Adx
