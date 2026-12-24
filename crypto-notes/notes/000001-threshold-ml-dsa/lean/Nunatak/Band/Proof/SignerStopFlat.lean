import Nunatak.Band.Proof.SignerStopClass
import Nunatak.Band.Proof.SignerFlat
/-! # A stopped attempt: the view is fixed on classes, and the centre is flat

The classes of the stopped refinement keep the coarse cells of both sent values, so they keep the band and the cells that a
stopped view shows; an opened view meets no test here. On a fixed pattern the centre is the value that the hidden nonce
piece and the sent value fix, less the shift of the commitment, which is uniform given them. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

section StopSeen
variable {H : Bytes → Out} {mu : Bytes} {A : Mat} {s : Pair} {n : Named}

theorem div_baseZs (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    vZ H mu A s n ω i / 2 ^ 18 = baseZs H mu A s n ω i / 2 ^ 18 := by
  unfold baseZs hidZs; omega

theorem div_baseRs (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    vR H mu A s n ω k / 2 ^ 17 = baseRs H mu A s n ω k / 2 ^ 17 := by
  unfold baseRs hidRs hidR0; split_ifs <;> omega

theorem sender_ne_none (hJ : n.J ≠ 2) {α : Type} (f : Signer → α) : (sender n.J).map f ≠ none := by
  unfold sender
  rcases Nunatak.piece_cases n.J with h | h | h
  · simp [h]
  · simp [h]
  · exact absurd h hJ

variable (hJ : n.J ≠ 2)
include hJ

theorem tops_congr_s {ω ω' : Draw n × Offsets} (h : stopKey H mu A s n ω' = stopKey H mu A s n ω) :
    topsOf (sSent H mu A s n ω') = topsOf (sSent H mu A s n ω) := by
  obtain ⟨hw, hz, hZ, hR⟩ := stopKey_eq h
  obtain ⟨-, hoth⟩ := shared_congr hJ hw hz
  funext j
  rcases signer_cases hJ j with hj | hj
  · subst hj
    simp only [topsOf, topOf]
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · have e1 : ((sSent H mu A s n ω' (jS n)).1 i).val = vZ H mu A s n ω' i := rfl
      have e2 : ((sSent H mu A s n ω (jS n)).1 i).val = vZ H mu A s n ω i := rfl
      dsimp only
      rw [e1, e2, div_baseZs ω' i, div_baseZs ω i, hZ i]
    · have e1 : ((sSent H mu A s n ω' (jS n)).2 k).val = vR H mu A s n ω' k := rfl
      have e2 : ((sSent H mu A s n ω (jS n)).2 k).val = vR H mu A s n ω k := rfl
      dsimp only
      rw [e1, e2, div_baseRs ω' k, div_baseRs ω k, (hR k).2]
  · simp only [topsOf, hoth j hj]

theorem band_congr_s {ω ω' : Draw n × Offsets} (h : stopKey H mu A s n ω' = stopKey H mu A s n ω) :
    sBand H mu A s n ω' = sBand H mu A s n ω := by
  obtain ⟨hw, hz, -, -⟩ := stopKey_eq h
  simp only [sBand, bandAt, (shared_congr hJ hw hz).1, tops_congr_s hJ h]

/-- **A test that reads only stopped views is fixed on the stopped classes.** -/
theorem test_congr_s (D : Seen → ℝ) (hD0 : ∀ x, x.fine ≠ none → D x = 0) {ω ω' : Draw n × Offsets}
    (h : stopKey H mu A s n ω' = stopKey H mu A s n ω) :
    D (flatSeen H mu A (image A s) n (sView H mu A s n ω') ω'.2) =
      D (flatSeen H mu A (image A s) n (sView H mu A s n ω) ω.2) := by
  obtain ⟨hw, hz, -, -⟩ := stopKey_eq h
  have hb := band_congr_s hJ h
  by_cases hm : members (sBand H mu A s n ω) ≤ 190
  · have f1 : (flatSeen H mu A (image A s) n (sView H mu A s n ω) ω.2).fine ≠ none := by
      rw [flatSeen_eq hJ]; simp only [if_pos hm]
      exact sender_ne_none hJ _
    have f2 : (flatSeen H mu A (image A s) n (sView H mu A s n ω') ω'.2).fine ≠ none := by
      rw [flatSeen_eq hJ, hb]; simp only [if_pos hm]
      exact sender_ne_none hJ _
    rw [hD0 _ f1, hD0 _ f2]
  · have acc : ∀ ω₀ : Draw n × Offsets, ¬ members (sBand H mu A s n ω₀) ≤ 190 →
        ¬ Accepts (sShared H mu A s n ω₀) (topsOf (sSent H mu A s n ω₀))
          (finesOf (sShared H mu A s n ω₀) (sSent H mu A s n ω₀)) := fun ω₀ hm₀ hA => hm₀ hA.1
    rw [flatSeen_eq hJ, flatSeen_eq hJ, hb, if_neg hm, if_neg hm, decide_eq_false (acc ω hm),
      decide_eq_false (acc ω' (by rw [hb]; exact hm)), hw, hz, tops_congr_s hJ h]

end StopSeen

section StopFlat
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

/-- The window's value of the hidden nonce piece. -/
def nWin (x : {x // x ∈ fib17 n.J n.X n.g}) (i : Fin (5 * 256)) : ℤ :=
  repFrom 8 (aZ n i) (rem3 8 17 (at3 (update n.X n.J x.1) i))

theorem nZ_vZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    nZ H mu A s n ω i (vZ H mu A s n ω i) = nWin n ω.1.1 i := by
  obtain ⟨⟨⟨x, hx⟩, e, u⟩, ζ⟩ := ω
  set X := update n.X n.J x with hX
  set P := at3 X i with hP
  have hPu : P = update (at3 n.X i) n.J (x i) := at3_update n.X n.J x i
  have hwin : aZ n i ≤ nWin n ⟨x, hx⟩ i ∧ nWin n ⟨x, hx⟩ i < aZ n i + q := by
    simp only [nWin]; rw [← hX, ← hP, hPu, aZ]
    exact (cover3 8 17 (Or.inl rfl) n.J (at3 n.X i)).2.1 (x i)
  have hsum : ((P 0).val : Fq) + ((P 1).val : Fq) + ((P 2).val : Fq) = (nWin n ⟨x, hx⟩ i : Fq) :=
    sum_val_eq 8 17 (Or.inl rfl) (aZ n i) P
  unfold nZ
  rw [sent_sub_t, view_psi]
  simp only [psiOf, add_sub_cancel_right]
  rw [← liftW_eq hwin.1 hwin.2, ← hsum]
  simp only [hP, at3, Fin.sum_univ_three]
  rfl

theorem nZ_via (ω : Draw n × Offsets) (i : Fin (5 * 256)) (v : ℕ) :
    nZ H mu A s n ω i v = liftW (aZ n i) ((v : Fq) - (vZ H mu A s n ω i : Fq) + (nWin n ω.1.1 i : Fq)) := by
  rw [← nZ_vZ H mu A s n ω i]
  unfold nZ
  rw [liftW_cast]
  ring_nf

/-- What the stopped run's lengths read: the hidden nonce piece's window values and the sent value. -/
def zOfS (x : {x // x ∈ fib17 n.J n.X n.g}) (v : ModPair) :
    (Fin (5 * 256) → ℕ × ℕ × ℤ) × (Fin (6 * 256) → ℕ) :=
  (fun i => let b : ℕ := (v.1 i).val - 8 * ((v.1 i).val % 2 ^ 18 / 8)
      let N : ℤ := liftW (aZ n i) ((b : Fq) - v.1 i + (nWin n x i : Fq))
      (winZ0 b, splitZ (aZ n i) N (winZ0 b), shiftZ (N + (n.g i).val - dZ n i)),
    fun k => winR0 ((v.2 k).val - 16 * ((v.2 k).val % 2 ^ 17 / 16)))

theorem zS_eq (ω : Draw n × Offsets) : zS H mu A s n ω = zOfS n ω.1.1 (sSent H mu A s n ω (jS n)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => rfl)
  have hv : ((vZ H mu A s n ω i : ℕ) : Fq) = (sSent H mu A s n ω (jS n)).1 i := ZMod.natCast_zmod_val _
  have hn : n0Z H mu A s n ω i = liftW (aZ n i) (((baseZs H mu A s n ω i : ℕ) : Fq) - (sSent H mu A s n ω (jS n)).1 i +
      (nWin n ω.1.1 i : Fq)) := by
    rw [n0Z, nZ_via, hv]
  show (winZ0 (baseZs H mu A s n ω i), splitZ (aZ n i) (n0Z H mu A s n ω i) (winZ0 (baseZs H mu A s n ω i)),
    shiftZ (n0Z H mu A s n ω i + (n.g i).val - dZ n i)) = _
  rw [hn]
  rfl


/-- The centre that a pattern of the commitment gives, at the hidden nonce piece, the sent value and the shift. -/
def centreS (πR : Vec 6 (Fin 2)) (x : {x // x ∈ fib17 n.J n.X n.g}) (v : ModPair) (e : Vec 6 Fq) : Vec 6 Fq :=
  -A.app (fun i => offZ ((zOfS n x v).1 i) ((v.1 i).val % 2 ^ 18 / 8)) - e +
    fun k => (((if πR k = 1 then 0 else (v.2 k).val % 2 ^ 17 / 16) : ℕ) : Fq)

theorem centre_eq_s (ω : Draw n × Offsets) :
    (stoppedRun H mu A s n).centre ω =
      centreS A n (typeS H mu A s n ω) ω.1.1 (sSent H mu A s n ω (jS n)) ω.1.2.1 := by
  have hy : cYs H mu A s n ω = drawY n ω.1 - fun i => offZ (zZs H mu A s n ω i) (hidZs H mu A s n ω i) := by
    funext i; rw [Pi.sub_apply, y_split_s H mu A s n ω i]; ring
  have hw : cWs H mu A s n ω = drawW A n ω.1 - fun k => (hidRs H mu A s n ω k : Fq) := by
    funext k; rw [Pi.sub_apply, w_split_s H mu A s n ω k]; ring
  have hz : zZs H mu A s n ω = (zOfS n ω.1.1 (sSent H mu A s n ω (jS n))).1 := congrArg Prod.fst (zS_eq H mu A s n ω)
  have hr : (fun k => (hidRs H mu A s n ω k : Fq)) = fun k => (((if typeS H mu A s n ω k = 1 then 0 else
      ((sSent H mu A s n ω (jS n)).2 k).val % 2 ^ 17 / 16) : ℕ) : Fq) := by
    funext k
    by_cases hc : CrossS H mu A s n ω k
    · rw [if_pos ((typeS_iff ω k).2 hc), ((baseRs_of ω k).2 hc).2]
    · rw [if_neg fun h => hc ((typeS_iff ω k).1 h), ((baseRs_of ω k).1 hc).2]; rfl
  show A.app (cYs H mu A s n ω) - cWs H mu A s n ω = _
  rw [hy, hw, drawW, app_sub, hr, centreS, ← hz]
  have e1 : (fun i => offZ (zZs H mu A s n ω i) (hidZs H mu A s n ω i)) =
      fun i => offZ (zZs H mu A s n ω i) (((sSent H mu A s n ω (jS n)).1 i).val % 2 ^ 18 / 8) := rfl
  rw [e1]
  abel

variable (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)
include hJ hs

/-- **The centre of the stopped run is flat.** -/
theorem stopFlat : (stoppedRun H mu A s n).Flat := by
  intro z π φ hφ
  refine (expect_le_expect (g := fun ω => φ (centreS A n π.2 ω.1.1 (sSent H mu A s n ω (jS n)) ω.1.2.1))
    fun ω _ => ?_).trans ?_
  · split_ifs with h
    · rw [centre_eq_s H mu A s n, show typeS H mu A s n ω = π.2 from congrArg Prod.snd h]
    · exact hφ _
  rw [expect_eq_sum_div_card, sum_filter, card_filter]
  set c : {x // x ∈ fib17 n.J n.X n.g} → ModPair → Vec 6 Fq := fun x v => centreS A n π.2 x v 0 with hc
  have hcen (x : {x // x ∈ fib17 n.J n.X n.g}) (v : ModPair) (e : Vec 6 Fq) : centreS A n π.2 x v e = c x v - e := by
    simp only [hc, centreS]; abel
  have key : (∑ p : Draw n, ∑ ζ : Offsets, if zOfS n p.1 (ζ (jS n)) = z then
        φ (centreS A n π.2 p.1 (ζ (jS n)) p.2.1) else 0) /
      (∑ p : Draw n, ∑ ζ : Offsets, if zOfS n p.1 (ζ (jS n)) = z then (1 : ℝ) else 0) ≤ 𝔼 b, φ b := by
    obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (Fintype.card Dither : ℝ) := ⟨_, rfl⟩
    set Zc := ∑ x : {x // x ∈ fib17 n.J n.X n.g}, ∑ ζ : Offsets, if zOfS n x (ζ (jS n)) = z then (1 : ℝ) else 0 with hZc
    have hnum : ∑ p : Draw n, ∑ ζ : Offsets, (if zOfS n p.1 (ζ (jS n)) = z then
        φ (centreS A n π.2 p.1 (ζ (jS n)) p.2.1) else 0) = U * (∑ b, φ b) * Zc := by
      simp only [hcen]
      rw [Fintype.sum_prod_type, hZc, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun ζ _ => ?_
      split_ifs
      · rw [Fintype.sum_prod_type]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        rw [← mul_sum, sum_sub_shift (c x (ζ (jS n))) φ, hU]; ring
      · simp
    have hden : ∑ p : Draw n, ∑ ζ : Offsets, (if zOfS n p.1 (ζ (jS n)) = z then (1 : ℝ) else 0) =
        U * (q : ℝ) ^ 1536 * Zc := by
      rw [Fintype.sum_prod_type, hZc, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun ζ _ => ?_
      split_ifs
      · rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod, Nat.cast_mul,
          card_pow_fq (6 * 256), hU,
          show (q : ℝ) ^ (6 * 256) = (q : ℝ) ^ 1536 from congrArg (fun m : ℕ => (q : ℝ) ^ m) rfl]
        ring
      · simp
    rw [hnum, hden, Fintype.expect_eq_sum_div_card, card_pow_fq (6 * 256)]
    rcases eq_or_ne Zc 0 with hz | hz
    · rw [hz]; simp only [mul_zero, zero_div]
      exact div_nonneg (sum_nonneg fun b _ => hφ b) (by positivity)
    · have hU0 : U ≠ 0 := by rw [hU]; positivity
      have hq : (q : ℝ) ^ 1536 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by decide))
      rw [show U * (∑ b, φ b) * Zc / (U * (q : ℝ) ^ 1536 * Zc) = (∑ b, φ b) / (q : ℝ) ^ 1536 by field_simp]
  refine le_of_eq_of_le ?_ key
  refine congrArg₂ (· / ·) ?_ ?_
  · convert sum_sent H mu A s n hJ hs (fun p x => if zOfS n p.1 x = z then φ (centreS A n π.2 p.1 x p.2.1) else 0)
      using 3
    show zS H mu A s n _ = z ↔ _
    rw [zS_eq]
  · push_cast
    convert sum_sent H mu A s n hJ hs (fun p x => if zOfS n p.1 x = z then (1 : ℝ) else 0) using 3
    show zS H mu A s n _ = z ↔ _
    rw [zS_eq]

end StopFlat
end Nunatak.Band
