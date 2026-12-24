import Nunatak.Band.Proof.Dealer.Envelopes
import Nunatak.Band.Proof.Dealer.View
/-! # The marks of a coefficient along its window

Along a window of the nonce, the lift `t` of a coefficient of `ψ` to the integers steps by 8, and along a window of the
commitment the lift of a coefficient of `ψ'` steps by 16; the lifts stay within a margin of `[0, q)`. Each arc is then
`ψ` less the place `m` of the two sent values in their cells, and it is inside exactly when `t - m` is, with no wrap.
Where an arc is inside, the tests of hints read `t - m`. So each mark reads only which of a few thresholds the index
has passed: four for `ψ`, ten for `ψ'`, and the envelopes hold. -/
noncomputable section
namespace Nunatak.Band.Dealer
open Classical Finset Common Common.Regularity
open scoped BigOperators

/-- The place of a value in its cell of width `2^w`. -/
def nOf (w : ℕ) (v : Fq) : ℤ := ((v.val % 2 ^ w : ℕ) : ℤ)
/-- The length of the cell of width `2^w` of a value. -/
def lOf (w : ℕ) (v : Fq) : ℤ := (cellAt w (v.val / 2 ^ w)).2

theorem cell_facts (w : ℕ) (v : Fq) : 0 ≤ nOf w v ∧ nOf w v + 1 ≤ lOf w v ∧ lOf w v ≤ 2 ^ w ∧
    ((cellAt w (v.val / 2 ^ w)).1 : Fq) = v - (nOf w v : Fq) := by
  have hv : v.val < q := ZMod.val_lt v
  have hd := Nat.div_add_mod v.val (2 ^ w)
  have hm := Nat.mod_lt v.val (show 0 < 2 ^ w by positivity)
  unfold nOf lOf cellAt
  dsimp only
  refine ⟨Int.natCast_nonneg _, ?_, min_le_left _ _, ?_⟩
  · have hd' : (2 : ℤ) ^ w * ((v.val / 2 ^ w : ℕ) : ℤ) + ((v.val % 2 ^ w : ℕ) : ℤ) = v.val := by exact_mod_cast hd
    have hm' : ((v.val % 2 ^ w : ℕ) : ℤ) < 2 ^ w := by exact_mod_cast hm
    have hv' : (v.val : ℤ) < q := by exact_mod_cast hv
    refine le_min (by omega) ?_
    have : ((q : ℕ) : ℤ) = (q : ℤ) := rfl
    omega
  · rw [eq_sub_iff_add_eq]
    calc _ = (((2 ^ w * (v.val / 2 ^ w) + v.val % 2 ^ w : ℕ) : ℤ) : Fq) := by push_cast; ring
      _ = ((v.val : ℕ) : Fq) := by rw [hd]; simp
      _ = v := ZMod.natCast_zmod_val v

/-- The places of both sent values in their cells, and the sum of the lengths of the cells. -/
def mOf (w : ℕ) (vA vB : Fq) : ℤ := nOf w vA + nOf w vB
def lenOf (w : ℕ) (vA vB : Fq) : ℤ := lOf w vA + lOf w vB

theorem q_int : ((q : ℕ) : ℤ) = 8380417 := by norm_num [q]

theorem m_facts (w : ℕ) (vA vB : Fq) : 0 ≤ mOf w vA vB ∧ mOf w vA vB + 2 ≤ lenOf w vA vB ∧
    lenOf w vA vB ≤ 2 * 2 ^ w := by
  obtain ⟨a0, a1, a2, -⟩ := cell_facts w vA
  obtain ⟨b0, b1, b2, -⟩ := cell_facts w vB
  unfold mOf lenOf
  omega

/-- **The arc of a lift.** With `ψ` the class of `t`, the arc starts at `t - m` read in `[0, q)`. -/
theorem arcOf_lift (w : ℕ) (vA vB : Fq) (t : ℤ) :
    arcOf w ((t : Fq) - vA - vB) vA vB =
      ((t - mOf w vA vB) % (q : ℤ), (t - mOf w vA vB) % (q : ℤ) + lenOf w vA vB - 2) := by
  obtain ⟨-, -, -, hA⟩ := cell_facts w vA
  obtain ⟨-, -, -, hB⟩ := cell_facts w vB
  have e : (t : Fq) - vA - vB + ((cellAt w (vA.val / 2 ^ w)).1 : Fq) + ((cellAt w (vB.val / 2 ^ w)).1 : Fq) =
      ((t - mOf w vA vB : ℤ) : Fq) := by
    rw [hA, hB, mOf]
    push_cast
    ring
  simp only [arcOf, arc]
  rw [e, ZMod.val_intCast]
  simp only [lenOf, lOf]
  ring_nf

/-- **A coefficient of `ψ`:** its arc is inside exactly when the lift less the place is, with no wrap. -/
theorem insideZ_lift (w : ℕ) (hw : w ≤ 18) (vA vB : Fq) {t : ℤ} (h0 : -1632 ≤ t) (h1 : t < q + 1632) :
    InsideZ (arcOf w ((t : Fq) - vA - vB) vA vB) ↔
      1632 + mOf w vA vB ≤ t ∧ t - mOf w vA vB + lenOf w vA vB - 2 < q - 1632 := by
  obtain ⟨m0, m1, m2⟩ := m_facts w vA vB
  have p : (2 : ℤ) ^ w ≤ 2 ^ 18 := pow_le_pow_right₀ (by norm_num) hw
  rw [arcOf_lift]
  unfold InsideZ
  dsimp only
  rw [q_int] at *
  constructor <;> intro h <;> omega

/-- **A coefficient of `ψ'`:** the same with the margin of `ψ'`. -/
theorem insideR_lift (w : ℕ) (hw : w ≤ 17) (vA vB : Fq) {t : ℤ} (h0 : -3264 ≤ t) (h1 : t < q + 3264) :
    InsideR (arcOf w ((t : Fq) - vA - vB) vA vB) ↔
      3264 + mOf w vA vB ≤ t ∧ t - mOf w vA vB + lenOf w vA vB - 2 < q - 3264 := by
  obtain ⟨m0, m1, m2⟩ := m_facts w vA vB
  have p : (2 : ℤ) ^ w ≤ 2 ^ 17 := pow_le_pow_right₀ (by norm_num) hw
  rw [arcOf_lift]
  unfold InsideR
  dsimp only
  rw [q_int] at *
  constructor <;> intro h <;> omega

/-- Where the lift less the place lies in `[0, q)`, the arc is read with no wrap. -/
theorem arcOf_lift_of {w : ℕ} {vA vB : Fq} {t : ℤ} (h0 : 0 ≤ t - mOf w vA vB) (h1 : t - mOf w vA vB < q) :
    arcOf w ((t : Fq) - vA - vB) vA vB = (t - mOf w vA vB, t - mOf w vA vB + lenOf w vA vB - 2) := by
  rw [arcOf_lift, Int.emod_eq_of_lt h0 h1]

/-- The mark of a coefficient of `ψ` at its lift. -/
theorem zMark_lift (vA vB : Fq) {t : ℤ} (h0 : -1632 ≤ t) (h1 : t < q + 1632) :
    zMark ((t : Fq) - vA - vB) vA vB =
      (decide ¬(1632 + mOf 18 vA vB ≤ t ∧ t - mOf 18 vA vB + lenOf 18 vA vB - 2 < q - 1632),
        decide (1632 + mOf 6 vA vB ≤ t ∧ t - mOf 6 vA vB + lenOf 6 vA vB - 2 < q - 1632)) := by
  simp only [zMark, insideZ_lift 18 le_rfl vA vB h0 h1, insideZ_lift 6 (by norm_num) vA vB h0 h1]

section R
variable (w1 : ZMod 16) (δ uC : ℤ) (vA vB : Fq)

/-- The coarse and the fine arc of a lift, with no wrap. -/
def cArc (t : ℤ) : ℤ × ℤ := (t - mOf 17 vA vB, t - mOf 17 vA vB + lenOf 17 vA vB - 2)
def fArc (t : ℤ) : ℤ × ℤ := (t - mOf 6 vA vB, t - mOf 6 vA vB + lenOf 6 vA vB - 2)
/-- The coarse and the fine arc of a lift are inside. -/
def cIn (t : ℤ) : Prop := 3264 + mOf 17 vA vB ≤ t ∧ t - mOf 17 vA vB + lenOf 17 vA vB - 2 < q - 3264
def fIn (t : ℤ) : Prop := 3264 + mOf 6 vA vB ≤ t ∧ t - mOf 6 vA vB + lenOf 6 vA vB - 2 < q - 3264
/-- A lift joins the band. -/
def inB (t : ℤ) : Prop := ¬ cIn vA vB t ∨ (mayAt w1 δ uC (cArc vA vB t) ∧ ¬ mustAt w1 δ uC (cArc vA vB t))

/-- The mark of a coefficient of `ψ'` at its lift. -/
theorem rMark_lift {t : ℤ} (h0 : -3264 ≤ t) (h1 : t < q + 3264) :
    rMark w1 δ uC ((t : Fq) - vA - vB) vA vB =
      (decide (inB w1 δ uC vA vB t), decide (fIn vA vB t),
        decide (if inB w1 δ uC vA vB t then fIn vA vB t ∧ mayAt w1 δ uC (fArc vA vB t)
          else mayAt w1 δ uC (cArc vA vB t))) := by
  have hC := insideR_lift 17 le_rfl vA vB h0 h1
  have hF := insideR_lift 6 (by norm_num) vA vB h0 h1
  obtain ⟨c0, c1, c2⟩ := m_facts 17 vA vB
  obtain ⟨f0, f1, f2⟩ := m_facts 6 vA vB
  have eC (h : cIn vA vB t) : arcOf 17 ((t : Fq) - vA - vB) vA vB = cArc vA vB t :=
    arcOf_lift_of (by unfold cIn at h; omega) (by unfold cIn at h; rw [q_int] at *; norm_num at c2; omega)
  have eF (h : fIn vA vB t) : arcOf 6 ((t : Fq) - vA - vB) vA vB = fArc vA vB t :=
    arcOf_lift_of (by unfold fIn at h; omega) (by unfold fIn at h; rw [q_int] at *; norm_num at f2; omega)
  have hinB : inBandR w1 δ uC ((t : Fq) - vA - vB) vA vB ↔ inB w1 δ uC vA vB t := by
    unfold inBandR inB
    by_cases h : cIn vA vB t
    · have hi : InsideR (cArc vA vB t) := by rw [← eC h]; exact hC.2 h
      rw [eC h]
      simp only [hi, h, not_true_eq_false, false_or]
    · have h' : ¬ InsideR (arcOf 17 ((t : Fq) - vA - vB) vA vB) := fun x => h (hC.1 x)
      simp only [h, h', not_false_eq_true, true_or]
  have third : (if inBandR w1 δ uC ((t : Fq) - vA - vB) vA vB then
      InsideR (arcOf 6 ((t : Fq) - vA - vB) vA vB) ∧ mayAt w1 δ uC (arcOf 6 ((t : Fq) - vA - vB) vA vB)
      else mayAt w1 δ uC (arcOf 17 ((t : Fq) - vA - vB) vA vB)) ↔
      (if inB w1 δ uC vA vB t then fIn vA vB t ∧ mayAt w1 δ uC (fArc vA vB t) else mayAt w1 δ uC (cArc vA vB t)) := by
    by_cases hb : inB w1 δ uC vA vB t
    · rw [if_pos (hinB.2 hb), if_pos hb]
      constructor
      · rintro ⟨a, b⟩
        have a' : fIn vA vB t := hF.1 a
        rw [eF a'] at b
        exact ⟨a', b⟩
      · rintro ⟨a, b⟩
        rw [← eF a] at b
        exact ⟨hF.2 a, b⟩
    · rw [if_neg (mt hinB.1 hb), if_neg hb]
      have hc : cIn vA vB t := by
        by_contra no
        exact hb (Or.inl no)
      rw [eC hc]
  simp only [rMark]
  refine Prod.ext (decide_eq_decide.2 hinB) (Prod.ext (decide_eq_decide.2 hF) (decide_eq_decide.2 third))

end R

/-- A fine cell starts no earlier in its value and ends no later than the coarse cell around it. -/
theorem fine_le_coarse (vA vB : Fq) : mOf 6 vA vB ≤ mOf 18 vA vB ∧
    lenOf 6 vA vB - mOf 6 vA vB ≤ lenOf 18 vA vB - mOf 18 vA vB := by
  have one (v : Fq) : nOf 6 v ≤ nOf 18 v ∧ lOf 6 v - nOf 6 v ≤ lOf 18 v - nOf 18 v := by
    have hv : v.val < q := ZMod.val_lt v
    simp only [nOf, lOf, cellAt, q] at *
    norm_num
    omega
  obtain ⟨a0, a1⟩ := one vA
  obtain ⟨b0, b1⟩ := one vB
  unfold mOf lenOf
  constructor <;> omega

/-- The four thresholds of a coefficient of `ψ` along its window. -/
def zQ (vA vB : Fq) (t0 : ℤ) : Fin 4 → ℕ → Prop :=
  ![fun j => 1632 + mOf 18 vA vB ≤ t0 + 8 * (j : ℤ),
    fun j => (q : ℤ) - 1632 ≤ t0 + 8 * (j : ℤ) - mOf 18 vA vB + lenOf 18 vA vB - 2,
    fun j => 1632 + mOf 6 vA vB ≤ t0 + 8 * (j : ℤ),
    fun j => (q : ℤ) - 1632 ≤ t0 + 8 * (j : ℤ) - mOf 6 vA vB + lenOf 6 vA vB - 2]

theorem zQ_rising (vA vB : Fq) (t0 : ℤ) (i : Fin 4) : Rising (zQ vA vB t0 i) := by
  intro j j' h hj
  have h' : (j : ℤ) ≤ j' := by exact_mod_cast h
  fin_cases i <;> simp only [zQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;> omega

/-- The marks from four propositions. -/
def zOf (P0 P1 P2 P3 : Prop) : Bool × Bool := (decide ¬(P0 ∧ ¬P1), decide (P2 ∧ ¬P3))

theorem zMark_zQ (vA vB : Fq) (t0 : ℤ) (j : ℕ) (h0 : -1632 ≤ t0 + 8 * (j : ℤ)) (h1 : t0 + 8 * (j : ℤ) < q + 1632) :
    zMark (((t0 + 8 * j : ℤ) : Fq) - vA - vB) vA vB =
      zOf (zQ vA vB t0 0 j) (zQ vA vB t0 1 j) (zQ vA vB t0 2 j) (zQ vA vB t0 3 j) := by
  rw [zMark_lift vA vB h0 h1]
  simp only [zOf, zQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, not_le]

/-- **The envelope of a window of the nonce**, for the marks of a coefficient of `ψ` whose lift steps by 8. -/
theorem envelope_z (vA vB : Fq) (φ : Fq → Fq) (ystart t0 : ℤ) {cnt : ℕ} (hc1 : 1047552 ≤ cnt) (hc2 : cnt ≤ 1047553)
    (ht0 : -1632 ≤ t0) (ht1 : t0 ≤ 1639) (ht2 : t0 + 8 * ((cnt : ℤ) - 1) < q + 1632)
    (hφ : ∀ j : ℕ, j < cnt → φ (((ystart + j : ℤ) : Fq)) = ((t0 + 8 * j : ℤ) : Fq)) :
    Envelope psiDY (span ystart cnt) (fun y => zMark (φ y - vA - vB) vA vB) := by
  obtain ⟨c0, c1, c2⟩ := m_facts 18 vA vB
  obtain ⟨f0, f1, f2⟩ := m_facts 6 vA vB
  obtain ⟨g0, g1⟩ := fine_le_coarse vA vB
  have key (j : ℕ) (hj : j < cnt) : zMark (φ (((ystart + j : ℤ) : Fq)) - vA - vB) vA vB =
      zOf (zQ vA vB t0 0 j) (zQ vA vB t0 1 j) (zQ vA vB t0 2 j) (zQ vA vB t0 3 j) := by
    have hj' : (j : ℤ) ≤ (cnt : ℤ) - 1 := by omega
    rw [hφ j hj]
    exact zMark_zQ vA vB t0 j (by omega) (by omega)
  set j1 : ℕ := ((1632 + mOf 18 vA vB - t0 + 7) / 8).toNat with hj1
  have hj1a : (j1 : ℤ) ≤ 65944 := by rw [hj1]; norm_num at c2; omega
  have hj1b : 1632 + mOf 18 vA vB ≤ t0 + 8 * (j1 : ℤ) := by rw [hj1]; omega
  have hj1c : t0 + 8 * (j1 : ℤ) ≤ max t0 (1639 + mOf 18 vA vB) := by rw [hj1]; omega
  refine envelope_nonce ystart hc1 hc2 _ (zQ vA vB t0) (zQ_rising vA vB t0)
    (fun j j' hj hj' hQ => ?_) (Ico j1 (j1 + 981552)) (fun j hj => ?_) (fun j hj j' hj' i => ?_) ?_
  · show zMark (φ (((ystart + j : ℤ) : Fq)) - vA - vB) vA vB = zMark (φ (((ystart + j' : ℤ) : Fq)) - vA - vB) vA vB
    rw [key j hj, key j' hj', propext (hQ 0), propext (hQ 1), propext (hQ 2), propext (hQ 3)]
  · rw [mem_Ico] at hj
    exact mem_range.2 (by omega)
  · rw [mem_Ico] at hj hj'
    have hq := q_int
    norm_num at c2 f2
    fin_cases i <;> simp only [zQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      constructor <;> intro _ <;> omega
  · rw [Nat.card_Ico]
    omega

section RQ
variable (w1 : ZMod 16) (δ uC : ℤ) (vA vB : Fq) (t0 : ℤ)

/-- The ten thresholds of a coefficient of `ψ'` along its window: the bounds of the coarse and of the fine inside
test, and the halves of the tests of hints on the coarse arc and of the first on the fine arc. -/
def rQ : Fin 10 → ℕ → Prop :=
  ![fun j => 3264 + mOf 17 vA vB ≤ t0 + 16 * (j : ℤ),
    fun j => (q : ℤ) - 3264 ≤ t0 + 16 * (j : ℤ) - mOf 17 vA vB + lenOf 17 vA vB - 2,
    fun j => 3264 + mOf 6 vA vB ≤ t0 + 16 * (j : ℤ),
    fun j => (q : ℤ) - 3264 ≤ t0 + 16 * (j : ℤ) - mOf 6 vA vB + lenOf 6 vA vB - 2,
    fun j => 261888 < ((t0 + 16 * (j : ℤ) - mOf 17 vA vB + lenOf 17 vA vB - 2) + (w1.val : ℤ) - 8 * (G : ℤ) - uC) / 16 + δ,
    fun j => (if w1 = 0 then -261889 else -261888 : ℤ) <
      -((30 + uC + 8 * (G : ℤ) - (w1.val : ℤ) - (t0 + 16 * (j : ℤ) - mOf 17 vA vB)) / 16) + δ,
    fun j => 261888 < -((30 + uC + 8 * (G : ℤ) - (w1.val : ℤ) - (t0 + 16 * (j : ℤ) - mOf 17 vA vB)) / 16) + δ,
    fun j => (if w1 = 0 then -261889 else -261888 : ℤ) <
      ((t0 + 16 * (j : ℤ) - mOf 17 vA vB + lenOf 17 vA vB - 2) + (w1.val : ℤ) - 8 * (G : ℤ) - uC) / 16 + δ,
    fun j => 261888 < ((t0 + 16 * (j : ℤ) - mOf 6 vA vB + lenOf 6 vA vB - 2) + (w1.val : ℤ) - 8 * (G : ℤ) - uC) / 16 + δ,
    fun j => (if w1 = 0 then -261889 else -261888 : ℤ) <
      -((30 + uC + 8 * (G : ℤ) - (w1.val : ℤ) - (t0 + 16 * (j : ℤ) - mOf 6 vA vB)) / 16) + δ]

theorem rQ_rising (i : Fin 10) : Rising (rQ w1 δ uC vA vB t0 i) := by
  intro j j' h hj
  have h' : (j : ℤ) ≤ j' := by exact_mod_cast h
  generalize (if w1 = 0 then -261889 else -261888 : ℤ) = bot at *
  fin_cases i <;> simp only [rQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;> omega

/-- The marks from ten propositions. -/
def rOf (P : Fin 10 → Prop) : Bool × Bool × Bool :=
  (decide (¬(P 0 ∧ ¬P 1) ∨ ((P 4 ∨ ¬P 5) ∧ ¬(P 6 ∨ ¬P 7))), decide (P 2 ∧ ¬P 3),
    decide (if ¬(P 0 ∧ ¬P 1) ∨ ((P 4 ∨ ¬P 5) ∧ ¬(P 6 ∨ ¬P 7)) then (P 2 ∧ ¬P 3) ∧ (P 8 ∨ ¬P 9) else P 4 ∨ ¬P 5))

theorem rMark_rQ (j : ℕ) (h0 : -3264 ≤ t0 + 16 * (j : ℤ)) (h1 : t0 + 16 * (j : ℤ) < q + 3264) :
    rMark w1 δ uC (((t0 + 16 * j : ℤ) : Fq) - vA - vB) vA vB = rOf fun i => rQ w1 δ uC vA vB t0 i j := by
  rw [rMark_lift w1 δ uC vA vB h0 h1]
  simp only [rOf, rQ, inB, cIn, fIn, mayAt, mustAt, cArc, fArc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, not_le, not_lt]
  exact Prod.ext (decide_eq_decide.2 Iff.rfl) (Prod.ext (decide_eq_decide.2 Iff.rfl)
    (decide_eq_decide.2 (iff_of_eq (ite_congr rfl (fun _ => rfl) (fun _ => rfl)))))

end RQ

/-- **The envelope of a window of the commitment**, for the marks of a coefficient of `ψ'` whose lift steps by 16. -/
theorem envelope_r (w1 : ZMod 16) (δ uC : ℤ) (vA vB : Fq) (φ : Fq → Fq) (wst t0 : ℤ) {cnt : ℕ} (hc1 : 523776 ≤ cnt)
    (hc2 : cnt ≤ q) (ht0 : -3264 ≤ t0) (ht1 : t0 + 16 * ((cnt : ℤ) - 1) < q + 3264)
    (hφ : ∀ j : ℕ, j < cnt → φ (((wst + j : ℤ) : Fq)) = ((t0 + 16 * j : ℤ) : Fq)) :
    Envelope psiDW (span wst cnt) (fun w => rMark w1 δ uC (φ w - vA - vB) vA vB) := by
  have key (j : ℕ) (hj : j < cnt) : rMark w1 δ uC (φ (((wst + j : ℤ) : Fq)) - vA - vB) vA vB =
      rOf fun i => rQ w1 δ uC vA vB t0 i j := by
    have hj' : (j : ℤ) ≤ (cnt : ℤ) - 1 := by omega
    rw [hφ j hj]
    exact rMark_rQ w1 δ uC vA vB t0 j (by omega) (by omega)
  refine envelope_commit wst hc1 hc2 _ (rQ w1 δ uC vA vB t0) (rQ_rising w1 δ uC vA vB t0)
    (fun j j' hj hj' hQ => ?_)
  show rMark w1 δ uC (φ (((wst + j : ℤ) : Fq)) - vA - vB) vA vB =
    rMark w1 δ uC (φ (((wst + j' : ℤ) : Fq)) - vA - vB) vA vB
  rw [key j hj, key j' hj']
  congr 1
  funext i
  exact propext (hQ i)

end Nunatak.Band.Dealer
