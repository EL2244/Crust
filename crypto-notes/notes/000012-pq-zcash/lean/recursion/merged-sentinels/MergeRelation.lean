import Mathlib
import WorldAlgebra
import IntervalWeights

/-! Steps (2) and (3) in the proof of Lemma 10, and its skip case. Every clause of the relation that is used appears as a
hypothesis; noise sizes are per key. -/
namespace MergeReading
open Finset IntervalWeights WorldAlgebra Classical
variable {Car V A U X U' X' Pk Dg : Type*} [AddCommGroup Car] [AddCommGroup V] [AddCommGroup A]
  [NormedAddCommGroup U] [NormedAddCommGroup X] [NormedAddCommGroup U'] [NormedAddCommGroup X']

section
variable (enc : Pk → X) (Dec : X → Pk) (Δ Λ R Bx B : ℝ) (ψ : X →+ X') (valid : Pk → Prop) (eps : Pk → U')
/-- The predicate Q, for xE' = x E', phx = ph^x(F) and y = φ(ω E) - ph^o(F). enc π is Δπ, and eps π is the formula for e_i at the view π. -/
def Q (xE' : X) (phx : X') (y : U') : Prop :=
  ∃ π, valid π ∧ ‖xE' - enc π‖ ≤ Bx ∧ ‖phx - ψ xE'‖ ≤ B ∧ ‖eps π - y‖ ≤ B
/-- a fault is a miss -/
theorem fault_miss (hDec : ∀ z π, ‖z - enc π‖ < Δ / 2 → Dec z = π) (hΔ : 2 * (Λ + Bx) < Δ) (xE xE' : X) (phx : X') (y : U')
    (q : Q enc Bx B ψ valid eps xE' phx y) (short : ‖ψ xE - phx‖ ≤ R)
    (fault : ¬ (valid (Dec xE) ∧ ‖eps (Dec xE) - y‖ ≤ B)) :
    Λ < ‖xE - xE'‖ ∧ ‖ψ (xE - xE')‖ ≤ R + B := by
  obtain ⟨π, v, n, b, c⟩ := q
  constructor
  · by_contra l
    have : ‖xE - enc π‖ < Δ / 2 := by linarith [norm_sub_le_norm_sub_add_norm_sub xE xE' (enc π)]
    rw [hDec _ _ this] at fault; exact fault ⟨v, c⟩
  · rw [map_sub]; linarith [norm_sub_le_norm_sub_add_norm_sub (ψ xE) phx (ψ xE')]
/-- a hit is a long step -/
theorem hit_long (xE xE' : X) (phx : X') (y : U') (q : Q enc Bx B ψ valid eps xE' phx y)
    (out : ¬ ‖ψ (xE - xE')‖ ≤ R + B) : ¬ ‖ψ xE - phx‖ ≤ R := by
  obtain ⟨π, v, n, b, c⟩ := q
  intro sm; apply out
  rw [map_sub]; linarith [norm_sub_le_norm_sub_add_norm_sub (ψ xE) phx (ψ xE')]
/-- in the skip case a fault needs a large difference -/
theorem skip_large (hDec : ∀ z π, ‖z - enc π‖ < Δ / 2 → Dec z = π) (hΔ : 2 * Λ < Δ) (hB : 0 ≤ B) (xE : X) (π' : Pk)
    (v : valid π') (fault : ¬ (valid (Dec xE) ∧ ‖eps (Dec xE) - eps π'‖ ≤ B)) : Λ < ‖xE - enc π'‖ := by
  by_contra l
  rw [hDec xE π' (by linarith [not_lt.1 l])] at fault; exact fault ⟨v, by simpa⟩
end

/-- The copied carrier reads correctly, with B_x = 2f bx and B = 2f bK + 2 bJ. -/
theorem rel_Q (Γ : V →+ Car) (Sel : V →+ X) (ρ : ℕ → X →+ U) (x : Car →+ X) (om : ℕ → Car →+ U)
    (φ : U →+ U') (ψ : X →+ X') (d : ℕ → A →+ U') (dX : A →+ X') (i top : ℕ) (ht : i < top)
    (K : ℕ → ℝ → V → Car) (J : ℕ → Dg → A) (Gd : Dg → Car) (th : ℝ) (t0 : 0 ≤ th) (t1 : th < 1)
    (shortV : V → Prop) (shortE : Dg → Prop) (eo : ℕ → ℝ → V → U) (ex : ℕ → ℝ → V → X)
    (bK bx bJ : ℝ)
    -- planting
    (pO : ∀ l a v, om (i+1) (K l a v) = (if th < a then msgO Γ Sel ρ om i (i+1) l v else 0) + eo l a v)
    (pX : ∀ l a v, x (K l a v) = (if th < a then msgX Γ Sel x i l v else 0) + ex l a v)
    (nO : ∀ l a v, shortV v → ‖φ (eo l a v)‖ ≤ bK) (nX : ∀ l a v, shortV v → ‖ex l a v‖ ≤ bx)
    (pJ : ∀ l ≤ i+1, ∀ e, shortE e → ‖d l (J l e) - φ (om l (Gd e))‖ ≤ bJ)
    (pJx : ∀ e, shortE e → ‖dX (J (i+1) e) - ψ (x (Gd e))‖ ≤ bJ)
    -- verifier's checks on ALL slots
    (f : ℕ) (a : ℕ → ℝ) (a0 : a 0 = 0) (a1 : a f = 1) (mono : ∀ c < f, a c ≤ a (c+1))
    (l : ℕ → ℕ) (hl : ∀ c < f, l c < i + 1)
    -- the relation
    (enc : Pk → X) (Fof : Pk → A) (ok : ℕ → Pk → Prop) (π : ℕ → Pk) (ec : ℕ → Dg) (v : ℕ → V)
    (e : Dg) (Fp : A)
    (ch : ∀ c < f, ok c (π c) ∧ Fof (π c) = J (l c) (ec c) ∧ shortE (ec c) ∧ shortV (v c) ∧
      Sel (v c) = enc (π c) ∧ Γ (v c) = Gd (ec c))
    (he : shortE e) (hF : Fp = J (i+1) e)
    (hE : Gd e = ∑ c ∈ range f, (K (l c) (a (c+1)) (v c) - K (l c) (a c) (v c)))
    (k : ℕ) (hk : k < f) (k0 : a k ≤ th) (k1 : th < a (k+1)) (E : Car) :
    Q enc (2 * f * bx) (2 * f * bK + 2 * bJ) ψ (ok k)
      (fun p => eps ρ φ om d i top (l k) E (Fof p) (enc p)) (x (Gd e)) (dX Fp)
      (φ (om top E) - d (i+1) Fp) := by
  obtain ⟨k', -, -, -, un, ro⟩ := reads_on (om (i+1)) K _ eo th pO a f a0 a1 mono t0 t1 l v
  obtain rfl := un k hk k0 k1
  obtain ⟨k', -, -, -, un, rx⟩ := reads_on x K _ ex th pX a f a0 a1 mono t0 t1 l v
  obtain rfl := un k hk k0 k1
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := ch k hk
  have lk := hl k hk
  have bd {T : Type _} [NormedAddCommGroup T] (g g' : ℕ → T) (b : ℝ) (h : ∀ c < f, ‖g c‖ ≤ b ∧ ‖g' c‖ ≤ b) :
      ‖∑ c ∈ range f, (g c - g' c)‖ ≤ 2 * f * b := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2 * b) fun c hc => ?_).trans (by simp; linarith))
    have := h c (mem_range.1 hc)
    linarith [norm_sub_le (g c) (g' c)]
  -- bd again, for a group in another universe
  have bd' {T : Type _} [NormedAddCommGroup T] (g g' : ℕ → T) (b : ℝ) (h : ∀ c < f, ‖g c‖ ≤ b ∧ ‖g' c‖ ≤ b) :
      ‖∑ c ∈ range f, (g c - g' c)‖ ≤ 2 * f * b := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2 * b) fun c hc => ?_).trans (by simp; linarith))
    have := h c (mem_range.1 hc)
    linarith [norm_sub_le (g c) (g' c)]
  rw [← hE] at ro rx
  have j1 := pJ (i+1) le_rfl e he
  have b := bd' (fun c => φ (eo (l c) (a (c+1)) (v c))) (fun c => φ (eo (l c) (a c) (v c))) bK
    fun c hc => ⟨nO _ _ _ (ch c hc).2.2.2.1, nO _ _ _ (ch c hc).2.2.2.1⟩
  refine ⟨π k, c1, ?_, (hF ▸ pJx e he).trans (by linarith [(norm_nonneg _).trans j1, (norm_nonneg _).trans b]), ?_⟩
  · rw [msgX, if_pos (by omega), c5] at rx
    rw [rx, add_sub_cancel_left]
    exact bd (fun c => ex (l c) (a (c+1)) (v c)) (fun c => ex (l c) (a c) (v c)) bx
      fun c hc => ⟨nX _ _ _ (ch c hc).2.2.2.1, nX _ _ _ (ch c hc).2.2.2.1⟩
  · have w := (witness Γ Sel ρ x φ ψ om d dX i top (l k) ht E (Gd e) Fp (Fof (π k)) (v k)
      _ _ _ _ (add_sub_cancel _ _).symm ro (add_sub_cancel _ _).symm (add_sub_cancel _ _).symm).1
    have j2 := pJ (l k) lk.le _ c3
    rw [c5] at w
    show ‖eps ρ φ om d i top (l k) E (Fof (π k)) (enc (π k)) - _‖ ≤ _
    rw [w, c2, c6, hF, map_sum]
    simp only [map_sub]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add j1 b)) j2).trans ?_
    linarith
end MergeReading
#print axioms MergeReading.rel_Q
#print axioms MergeReading.fault_miss
#print axioms MergeReading.hit_long
#print axioms MergeReading.skip_large
