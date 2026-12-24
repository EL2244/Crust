import Common.Tools.Rounding
import Graupel.Proof.Top.LivePlan
open Common Common.Negacyclic
/-! # Graupel: the hint recovers the high part that the challenge hashed -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common

/-! ## One coefficient -/
/-- For some integers that stand for p and u, p is 2 ^ 14 u / q within t / 2. -/
def Near (t : ℕ) (p : ZMod (2 ^ 14)) (u : Fq) : Prop :=
  ∃ n m : ℤ, p = n ∧ u = m ∧ |32768 * m - 16760834 * n| ≤ 8380417 * t

theorem Near.add {t t' p p' u u'} (h : Near t p u) (h' : Near t' p' u') : Near (t + t') (p + p') (u + u') := by
  obtain ⟨n, m, rfl, rfl, e⟩ := h
  obtain ⟨n', m', rfl, rfl, e'⟩ := h'
  refine ⟨n + n', m + m', (Int.cast_add _ _).symm, (Int.cast_add _ _).symm, ?_⟩
  rw [abs_le] at *
  omega

theorem Near.sum {ι : Type} (S : Finset ι) {p : ι → ZMod (2 ^ 14)} {u : ι → Fq} (h : ∀ j, Near 1 (p j) (u j)) :
    Near #S (∑ j ∈ S, p j) (∑ j ∈ S, u j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp, by simp⟩
  | insert j S hj ih => rw [sum_insert hj, sum_insert hj, card_insert_of_notMem hj, add_comm #S]; exact (h j).add ih

theorem near_round (u : Vec 6 Fq) (i : Fin (6 * 256)) : Near 1 (round14 u i) (u i) := by
  refine ⟨((2 ^ (14 + 1) * (u i).val + q) / (2 * q) : ℕ), (u i).val, (Int.cast_natCast _).symm, by simp, ?_⟩
  generalize (u i).val = x
  rw [abs_le]
  simp only [q]
  omega

/-- A value is close to 523,776 times the bucket of a sum of at most 130 rounded parts. -/
theorem Near.bucket {t p u} (h : Near t p u) (ht : t ≤ 130) :
    ∃ e : ℤ, |e| ≤ 295135 ∧ u = 523776 * (((((p + 512).val / 1024 : ℕ) : ZMod 16).val : ℕ) : Fq) + e := by
  obtain ⟨n, m, rfl, rfl, e⟩ := h
  have hv : (((n : ZMod (2 ^ 14)) + 512).val : ℤ) = (n + 512) % 16384 := by
    have := ZMod.val_intCast (n := 2 ^ 14) (n + 512)
    push_cast at this
    exact this
  generalize ((n : ZMod (2 ^ 14)) + 512).val = v at hv
  have hb : ((v / 1024 : ℕ) : ZMod 16).val = v / 1024 := ZMod.val_cast_of_lt (by omega)
  rw [hb, abs_le] at *
  refine ⟨m - 8380417 * ((n + 512) / 16384) - 523776 * (v / 1024 : ℕ), ?_, ?_⟩
  · rw [abs_le]; omega
  · generalize v / 1024 = b
    push_cast
    rw [q_zero]; ring

/-! ## Vectors -/
theorem app_total {ι : Type} (A : Mat) (S : Finset ι) (y : ι → Vec 5 Fq) : A.app (∑ j ∈ S, y j) = ∑ j ∈ S, A.app (y j) := by
  funext i
  simp only [Mat.app, ringMul, Finset.sum_apply, mul_sum]
  rw [eq_comm, sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- A times a unit vector is a column of A. -/
theorem app_unit (A : Mat) (j : Fin 5) : A.app (Pi.single (finProdFinEquiv (j, (0 : Fin 256))) 1) = column A j := by
  funext c
  simp only [Mat.app, ringMul, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one,
    mul_zero, ite_and, column]
  simp

theorem app_offset (A : Mat) (k : Fin 8192) :
    A.app (offset k) = rot (k.val : ZMod 512) (column A 0) + rot (k.val / 512 : ℕ) (column A 1) := by
  rw [offset, app_add, rot_eq, rot_eq, app_scale, app_scale, ← rot_eq, ← rot_eq, ← app_unit, ← app_unit]
  rfl

/-- The claim over plain vectors: y and n are the two parts of the signers' nonce shares. -/
theorem hint_back (pk : PK) (σ : Pair) (S : Finset Party) (y : Party → Vec 5 Fq) (n pad : Party → Vec 6 Fq)
    (c : Challenge) (k : Fin 8192) {t : Vec 6 Fq} {w : Rounded} (key : t = _root_.Common.image pk.A σ)
    (hw : w = ∑ j ∈ S, round14 (pk.A.app (y j) + n j + pad j)) (pads : ∑ j ∈ S, pad j = 0)
    (short : size (centred (∑ j ∈ S, n j + scale c (modq σ.2) - scale c (t - fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)))) ≤ 228000)
    (z : Vec 5 Fq) (hz : z = ∑ j ∈ S, y j + scale c (modq σ.1) + offset k) (i : Fin (6 * 256)) :
    useHint (hint pk c (highPart pk.A w k) z i) ((pk.A.app z - scale c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i) =
      highPart pk.A w k i := by
  have hu : (pk.A.app z - scale c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) =
      ∑ j ∈ S, (pk.A.app (y j) + n j + pad j) + rot (k.val : ZMod 512) (column pk.A 0) +
        rot (k.val / 512 : ℕ) (column pk.A 1) -
        (∑ j ∈ S, n j + scale c (modq σ.2) - scale c (t - fun i => ((pk.t1 i).val * 2 ^ 13 : Fq))) := by
    rw [hz, app_add, app_add, app_total, app_scale, app_offset, scale_sub, key, _root_.Common.image, scale_add, sum_add_distrib,
      sum_add_distrib, pads]
    abel
  have few : #S ≤ 128 := (card_le_univ S).trans (Fintype.card_fin 128).le
  obtain ⟨e, he, hb⟩ := (((Near.sum S fun j => near_round (pk.A.app (y j) + n j + pad j) i).add
    (near_round (rot (k.val : ZMod 512) (column pk.A 0)) i)).add
    (near_round (rot (k.val / 512 : ℕ) (column pk.A 1)) i)).bucket (by omega)
  have hx := size_le_iff.1 short i
  generalize ∑ j ∈ S, n j + scale c (modq σ.2) - scale c (t - fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) = X at hu hx
  simp only [centred] at hx
  rw [abs_le] at he
  refine useHint_back (e := e - (X i).valMinAbs) ?_ (by omega) (by omega) decide_eq_true_iff
  rw [hu, hw]
  simp only [roundedHigh, offsetPoint, Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hb ⊢
  push_cast
  linear_combination hb

variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {s : Scene E}

theorem hint_recovers (h : s.Formed F T N) (key : s.κ.table.t = _root_.Common.image s.κ.table.A s.κ.s)
    (pads : ∑ j ∈ s.S, padValue F (s.p j) s.S .w ⟨s.rid, s.a, 0⟩ = 0) (fits : s.Fits F) :
    let pk := s.κ.table.pk; let z := ∑ j ∈ s.S, (s.kept j).y + scale s.c (modq s.κ.s.1) + offset s.k
    (fun i => useHint (hint pk s.c (highPart pk.A s.w s.k) z i)
      ((pk.A.app z - scale s.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i)) = highPart pk.A s.w s.k :=
  funext (hint_back s.κ.table.pk s.κ.s s.S _ _ _ s.c s.k key h.w pads fits.2.1 _ rfl)
end Graupel.Live
