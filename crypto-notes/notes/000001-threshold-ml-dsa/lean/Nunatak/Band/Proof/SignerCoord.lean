import Nunatak.Band.Proof.Coords
import Nunatak.Proof.OneLaw.Cover
/-! # The coordinates of one coefficient: the window of the nonce and of the commitment

A hidden nonce piece in its fiber is fixed by the representative `N` of the remainder of the three pieces, which lies in a
window of `q` integers. Read modulo `q` the three pieces sum to `N`, so `ψ = N + 8 c s₁`, and the nonce is
`⌊(N + g - U)/8⌋ - G` for the dithers `U` of the two known pieces. Likewise the commitment's hidden piece is fixed by its
rounding `w₁` and its representative `N'`; the pieces sum to `N'` modulo `q`, so `ψ' = N' - 16 c s₂`, and the commitment is
`G w₁ + ⌊(N' + w₁ - U' - 8G)/16⌋` for the dithers `U'` of the two known pieces. -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak (rnd3 rem3 start3 cover3 sum_val_eq at3 at3_update)
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

/-- The nonce of one coefficient from its representative, over the integers. -/
theorem nonce_of_rep {a0 a1 a2 g N t : ℤ} {d0 d1 d2 m0 m1 m2 : ℤ} (hd0 : 0 ≤ d0 ∧ d0 < 8) (h0 : a0 = 8 * m0 + d0) (h1 : a1 = 8 * m1 + d1) (h2 : a2 = 8 * m2 + d2)
    (hs : a0 + a1 + a2 = q * g + N + 8 * q * t) :
    ∃ n : ℤ, m0 + m1 + m2 - 2 * G * g - G = (N + g - d1 - d2) / 8 - G + q * n ∧ d0 = (N + g - d1 - d2) % 8 := by
  refine ⟨t, ?_, ?_⟩ <;> simp only [G, q] at * <;> omega

/-- The commitment of one coefficient from its representative, over the integers: with `X'_K = 16 W_K + u_K` (and `8G` more
in the third piece) modulo `16q`, and the pieces summing to `q w₁ + N'` modulo `16q`. -/
theorem commit_of_rep {v0 v1 v2 W0 W1 W2 u0 u1 u2 w N t : ℤ}
    (h0 : v0 = (16 * W0 + u0) % (16 * q)) (h1 : v1 = (16 * W1 + u1) % (16 * q))
    (h2 : v2 = (16 * W2 + u2 + 8 * G) % (16 * q)) (hs : v0 + v1 + v2 = q * w + N + 16 * q * t) :
    ∃ n : ℤ, W0 + W1 + W2 = G * w + (N + w - 8 * G - u0 - u1 - u2) / 16 + q * n ∧
      16 ∣ N + w - 8 * G - u0 - u1 - u2 := by
  refine ⟨t + (16 * W0 + u0) / (16 * q) + (16 * W1 + u1) / (16 * q) + (16 * W2 + u2 + 8 * G) / (16 * q), ?_, ?_⟩ <;>
    simp only [G, q] at * <;> omega

/-! ## The refined view of a signer -/

/-- The lift of a value of `Fq` into the window of `q` integers from `a`. -/
def liftW (a : ℤ) (z : Fq) : ℤ := a + ((z - (a : Fq)).val : ℤ)

theorem liftW_mem (a : ℤ) (z : Fq) : a ≤ liftW a z ∧ liftW a z < a + q := by
  have := ZMod.val_lt (z - (a : Fq))
  unfold liftW
  constructor <;> omega

theorem liftW_cast (a : ℤ) (z : Fq) : ((liftW a z : ℤ) : Fq) = z := by
  unfold liftW
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id, add_sub_cancel]

/-- A value of the window is the lift of its class. -/
theorem liftW_eq {a N : ℤ} (h0 : a ≤ N) (h1 : N < a + q) : liftW a (N : Fq) = N := by
  refine Nunatak.window_inj (liftW_mem a _) ⟨h0, h1⟩ (liftW_cast a _)

section Key
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

/-- The signer that sends the hidden part, for a signer who lacks piece `A` or `B`. -/
def jS : Signer := if n.J = 0 then 0 else 1

/-- The view, the challenge, the parts, the test's shared values, the sent values and the band of the ideal run. -/
def sView (ω : Draw n × Offsets) : View := idealView H mu A s n ω.1
def sChal (ω : Draw n × Offsets) : Fin 256 → ℤ := Gyre.Online.cOf H mu (sView H mu A s n ω).1
def sParts (ω : Draw n × Offsets) : Piece → ModPair := n.parts A (sChal H mu A s n ω) (sView H mu A s n ω)
def sShared (ω : Draw n × Offsets) : Shared :=
  sharedOf (image A s) (sChal H mu A s n ω) (sParts H mu A s n ω) ω.2 (sView H mu A s n ω).1 (ditherInt (n.u 2))
def sSent (ω : Draw n × Offsets) : Signer → ModPair := sentOf (sParts H mu A s n ω) ω.2
def sBand (ω : Draw n × Offsets) : Places := bandAt (sShared H mu A s n ω) (sSent H mu A s n ω)
/-- The sent value of the hidden part on each coefficient of `ψ` and of `ψ'`. -/
def vZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) : ℕ := ((sSent H mu A s n ω (jS n)).1 i).val
def vR (ω : Draw n × Offsets) (k : Fin (6 * 256)) : ℕ := ((sSent H mu A s n ω (jS n)).2 k).val
/-- The shift from `ψ` to the sent value, and from `ψ'`. -/
def tZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) : Fq :=
  (sSent H mu A s n ω (jS n)).1 i - (sView H mu A s n ω).2.2 i
def tR (ω : Draw n × Offsets) (k : Fin (6 * 256)) : Fq :=
  (sSent H mu A s n ω (jS n)).2 k - (sView H mu A s n ω).2.1 k
/-- The start of the window of the nonce, and of the commitment, on each coefficient. -/
def aZ (i : Fin (5 * 256)) : ℤ := start3 17 n.J (at3 n.X i)
def aR (k : Fin (6 * 256)) : ℤ :=
  start3 16 n.J (fun K => x'Of K (wOf A K n.g (n.X K) 0) (n.u K) k)
/-- The window's value of `ψ - 8 c s₁` at a sent value `v`, and of `ψ' + 16 c s₂`. -/
def nZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) (v : ℕ) : ℤ :=
  liftW (aZ n i) ((v : Fq) - tZ H mu A s n ω i - 8 * scale (sChal H mu A s n ω) (modq s.1) i)
def nR (ω : Draw n × Offsets) (k : Fin (6 * 256)) (v : ℕ) : ℤ :=
  liftW (aR A n k) ((v : Fq) - tR H mu A s n ω k + 16 * scale (sChal H mu A s n ω) (modq s.2) k)
/-- The fine cell of a sent value, of width 64, and its length, which is 1 for the last value `q - 1`. -/
def fineStart (v : ℕ) : ℕ := 64 * (v / 64)
def fineLen (v : ℕ) : ℕ := min 64 (q - fineStart v)
/-- The fine cell of the hidden part does not wrap in the window. -/
def FitsZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) : Prop :=
  nZ H mu A s n ω i (fineStart (vZ H mu A s n ω i)) + (fineLen (vZ H mu A s n ω i) - 1) < aZ n i + q
def FitsR (ω : Draw n × Offsets) (k : Fin (6 * 256)) : Prop :=
  nR H mu A s n ω k (fineStart (vR H mu A s n ω k)) + (fineLen (vR H mu A s n ω k) - 1) < aR A n k + q

end Key

/-- The nonce from its representative, with the hidden piece in any place. -/
theorem nonce_of_rep' (J : Piece) {a m d : Piece → ℤ} {g N t : ℤ} (hd : ∀ K, 0 ≤ d K ∧ d K < 8)
    (ha : ∀ K, a K = 8 * m K + d K) (hs : ∑ K, a K = q * g + N + 8 * q * t) :
    ∃ n : ℤ, ∑ K, m K - 2 * G * g - G = (N + g - (∑ K, d K - d J)) / 8 - G + q * n := by
  simp only [Fin.sum_univ_three] at hs ⊢
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  have e0 := ha 0; have e1 := ha 1; have e2 := ha 2
  refine ⟨t, ?_⟩
  obtain rfl | rfl | rfl := Nunatak.piece_cases J <;> simp only [G, q] at * <;> omega

theorem ediv_sub_of_dvd {X u : ℤ} (h : 16 ∣ X - u) (h0 : 0 ≤ u) (h1 : u < 16) : (X - u) / 16 = X / 16 := by
  omega

/-- The dithers of the known nonce pieces on a coefficient. -/
def dZ (n : Named) (i : Fin (5 * 256)) : ℤ := ∑ K ∈ univ.erase n.J, ((n.X K i).val % 8 : ℕ)

section Coeff
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

theorem view_psi (ω : Draw n × Offsets) :
    (sView H mu A s n ω).2.2 = psiOf (update n.X n.J ω.1.1.1) (sChal H mu A s n ω) s := rfl

theorem sent_sub_t (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    ((vZ H mu A s n ω i : ℕ) : Fq) - tZ H mu A s n ω i = (sView H mu A s n ω).2.2 i := by
  simp only [vZ, tZ, ZMod.natCast_val, ZMod.cast_id', id, sub_sub_cancel]

/-- **The nonce of the ideal run on one coefficient**, from the window's value at the sent value. -/
theorem yZ_eq (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    drawY n ω.1 i = (((nZ H mu A s n ω i (vZ H mu A s n ω i) + (n.g i).val - dZ n i) / 8 - G : ℤ) : Fq) := by
  obtain ⟨⟨⟨x, hx⟩, e, u⟩, ζ⟩ := ω
  set X := update n.X n.J x with hX
  have hg : gOf X = n.g := mem_fib17.1 hx
  set P := at3 X i with hP
  have hPu : P = update (at3 n.X i) n.J (x i) := at3_update n.X n.J x i
  set a0 := aZ n i with ha0
  set N := repFrom 8 a0 (rem3 8 17 P) with hN
  have hwin : a0 ≤ N ∧ N < a0 + q := by
    rw [hN, hPu, ha0, aZ]
    exact (cover3 8 17 (Or.inl rfl) n.J (at3 n.X i)).2.1 (x i)
  have hsum : ((P 0).val : Fq) + ((P 1).val : Fq) + ((P 2).val : Fq) = (N : Fq) := sum_val_eq 8 17 (Or.inl rfl) a0 P
  have hnz : nZ H mu A s n ((⟨x, hx⟩, e, u), ζ) i (vZ H mu A s n ((⟨x, hx⟩, e, u), ζ) i) = N := by
    unfold nZ
    rw [sent_sub_t, view_psi]
    simp only [psiOf, add_sub_cancel_right]
    rw [← liftW_eq hwin.1 hwin.2, ← hsum]
    simp only [hP, at3, Fin.sum_univ_three]
    rfl
  rw [hnz]
  have hdvd := Nunatak.rep_dvd_of (n := 8 * q) a0 (P 0) (P 1) (P 2) q (rnd 8 17 (P 0) (P 1) (P 2)).val
  obtain ⟨t, ht⟩ := hdvd
  have hrnd : (rnd 8 17 (P 0) (P 1) (P 2)).val = (n.g i).val := by
    rw [← hg]; rfl
  have hNdef : N = a0 + ((P 0 + P 1 + P 2 - ((q : ℕ) : ZMod (8 * q)) *
      (((rnd 8 17 (P 0) (P 1) (P 2)).val : ℕ) : ZMod (8 * q)) - (a0 : ZMod (8 * q))).val : ℤ) := rfl
  have hs : ∑ K, ((P K).val : ℤ) = q * ((n.g i).val : ℤ) + N + 8 * q * t := by
    rw [Fin.sum_univ_three, hNdef, ← hrnd]
    push_cast at ht ⊢
    linarith
  obtain ⟨m, hm⟩ := nonce_of_rep' n.J (a := fun K => ((P K).val : ℤ)) (m := fun K => (((P K).val / 8 : ℕ) : ℤ))
    (d := fun K => (((P K).val % 8 : ℕ) : ℤ)) (fun K => ⟨by positivity, by omega⟩) (fun K => by omega) hs
  have hd : ∑ K, (((P K).val % 8 : ℕ) : ℤ) - (((P n.J).val % 8 : ℕ) : ℤ) = dZ n i := by
    rw [dZ, ← sum_erase_add _ _ (mem_univ n.J), add_sub_cancel_right]
    refine sum_congr rfl fun K hK => ?_
    rw [hP, at3, hX, update_of_ne (ne_of_mem_erase hK)]
  rw [hd] at hm
  have hg' : gOf (update n.X n.J x) i = n.g i := congrFun hg i
  simp only [drawY, nonceOf, modq, top]
  rw [hg', show (∑ K, (((update n.X n.J x K i).val / 8 : ℕ) : ℤ)) = ∑ K, (((P K).val / 8 : ℕ) : ℤ) from rfl, hm]
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]


/-- The dithers of the known pieces of the commitment on a coefficient. -/
def dR (n : Named) (k : Fin (6 * 256)) : ℤ := ∑ K ∈ univ.erase n.J, ((n.u K k : ℕ) : ℤ)

theorem view_psi' (ω : Draw n × Offsets) :
    (sView H mu A s n ω).2.1 = psi'Of (commitE A (update n.X n.J ω.1.1.1) (update n.u n.J ω.1.2.2) n.J ω.1.2.1)
      (sChal H mu A s n ω) s := rfl

theorem sent_sub_t' (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    ((vR H mu A s n ω k : ℕ) : Fq) - tR H mu A s n ω k = (sView H mu A s n ω).2.1 k := by
  simp only [vR, tR, ZMod.natCast_val, ZMod.cast_id', id, sub_sub_cancel]

/-- The high bits of the ideal run's view. -/
theorem view_w1 (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    (sView H mu A s n ω).1 k = rnd 16 16 (commitE A (update n.X n.J ω.1.1.1) (update n.u n.J ω.1.2.2) n.J ω.1.2.1 0 k)
      (commitE A (update n.X n.J ω.1.1.1) (update n.u n.J ω.1.2.2) n.J ω.1.2.1 1 k)
      (commitE A (update n.X n.J ω.1.1.1) (update n.u n.J ω.1.2.2) n.J ω.1.2.1 2 k) := rfl

/-- **The commitment of the ideal run on one coefficient**, from the window's value at the sent value. -/
theorem wR_eq (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    drawW A n ω.1 k = (((G : ℤ) * ((sView H mu A s n ω).1 k).val +
      (nR H mu A s n ω k (vR H mu A s n ω k) + ((sView H mu A s n ω).1 k).val - 8 * G - dR n k) / 16 : ℤ) : Fq) := by
  obtain ⟨⟨⟨x, hx⟩, e, u⟩, ζ⟩ := ω
  set X := update n.X n.J x with hX
  have hg : gOf X = n.g := mem_fib17.1 hx
  set C := commitE A X (update n.u n.J u) n.J e with hC
  set P := at3 C k with hP
  have hknown : ∀ K, K ≠ n.J → C K k = x'Of K (wOf A K n.g (n.X K) 0) (n.u K) k := fun K hK => by
    rw [hC, commitE_of_ne A X n.u hK, commitE, if_neg hK, hg, hX, update_of_ne hK]
  have hPu : P = update (fun K => x'Of K (wOf A K n.g (n.X K) 0) (n.u K) k) n.J (C n.J k) := by
    funext K
    by_cases hK : K = n.J
    · subst hK; simp [hP, at3]
    · rw [update_of_ne hK, hP, at3, hknown K hK]
  set a0 := aR A n k with ha0
  set N := repFrom 16 a0 (rem3 16 16 P) with hN
  have hwin : a0 ≤ N ∧ N < a0 + q := by
    rw [hN, hPu, ha0, aR]
    exact (cover3 16 16 (Or.inr rfl) n.J _).2.1 (C n.J k)
  have hsum : ((P 0).val : Fq) + ((P 1).val : Fq) + ((P 2).val : Fq) = (N : Fq) :=
    sum_val_eq 16 16 (Or.inr rfl) a0 P
  have hnr : nR H mu A s n ((⟨x, hx⟩, e, u), ζ) k (vR H mu A s n ((⟨x, hx⟩, e, u), ζ) k) = N := by
    unfold nR
    rw [sent_sub_t', view_psi']
    simp only [psi'Of, sub_add_cancel]
    rw [← liftW_eq hwin.1 hwin.2, ← hsum]
    simp only [hP, at3, Fin.sum_univ_three]
    rfl
  rw [hnr]
  set W : Piece → Vec 6 Fq := fun K => wOf A K (gOf X) (X K) (if K = n.J then -e else 0) with hW
  set uu := update n.u n.J u with huu
  have hCK (K : Piece) : ((C K k).val : ℤ) =
      (16 * ((W K k).val : ℤ) + ((uu K k : ℕ) : ℤ) + if K = 2 then 8 * G else 0) % (16 * q) := by
    have : C K k = ((16 * (W K k).val + (uu K k : ℕ) + if K = 2 then 8 * G else 0 : ℕ) : ZMod (16 * q)) := by
      simp only [hC, commitE, x'Of, hW]
      split_ifs <;> push_cast <;> ring
    rw [this, ZMod.val_natCast]
    split_ifs <;> push_cast <;> rfl
  have hw1 : (sView H mu A s n ((⟨x, hx⟩, e, u), ζ)).1 k = rnd 16 16 (P 0) (P 1) (P 2) := view_w1 H mu A s n _ k
  obtain ⟨t, ht⟩ := Nunatak.rep_dvd_of (n := 16 * q) a0 (P 0) (P 1) (P 2) q (rnd 16 16 (P 0) (P 1) (P 2)).val
  have hNdef : N = a0 + ((P 0 + P 1 + P 2 - ((q : ℕ) : ZMod (16 * q)) *
      (((rnd 16 16 (P 0) (P 1) (P 2)).val : ℕ) : ZMod (16 * q)) - (a0 : ZMod (16 * q))).val : ℤ) := rfl
  have hs : ((P 0).val : ℤ) + (P 1).val + (P 2).val = q * ((rnd 16 16 (P 0) (P 1) (P 2)).val : ℤ) + N + 16 * q * t := by
    rw [hNdef]
    push_cast at ht ⊢
    linarith
  have h0 : ((P 0).val : ℤ) = (16 * ((W 0 k).val : ℤ) + ((uu 0 k : ℕ) : ℤ)) % (16 * q) := by
    have := hCK 0; simp only [show ¬((0 : Piece) = 2) by decide, if_false, Nat.cast_zero, add_zero] at this; exact this
  have h1 : ((P 1).val : ℤ) = (16 * ((W 1 k).val : ℤ) + ((uu 1 k : ℕ) : ℤ)) % (16 * q) := by
    have := hCK 1; simp only [show ¬((1 : Piece) = 2) by decide, if_false, Nat.cast_zero, add_zero] at this; exact this
  have h2 : ((P 2).val : ℤ) = (16 * ((W 2 k).val : ℤ) + ((uu 2 k : ℕ) : ℤ) + 8 * G) % (16 * q) := by
    have := hCK 2; simp only [if_true] at this; push_cast at this ⊢; exact this
  obtain ⟨m, hm, hdiv⟩ := commit_of_rep h0 h1 h2 hs
  have hsumW : drawW A n ((⟨x, hx⟩, e, u), ζ).1 k = ∑ K, W K k := by
    simp only [drawW, drawY, hW]
    rw [← sum_wE A X n.J e]
    simp only [Finset.sum_apply]
  have hu : ∑ K, ((uu K k : ℕ) : ℤ) = ((u k : ℕ) : ℤ) + dR n k := by
    rw [dR, ← add_sum_erase _ _ (mem_univ n.J), huu, update_self]
    congr 1
    exact sum_congr rfl fun K hK => by rw [update_of_ne (ne_of_mem_erase hK)]
  have hu16 := (u k).isLt
  rw [hsumW, hw1]
  have e1 : ∑ K, W K k = ((∑ K, ((W K k).val : ℤ) : ℤ) : Fq) := by
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
  rw [e1, Fin.sum_univ_three, hm]
  simp only [Fin.sum_univ_three] at hu
  have hsub : N + ((rnd 16 16 (P 0) (P 1) (P 2)).val : ℤ) - 8 * G - ((uu 0 k : ℕ) : ℤ) - ((uu 1 k : ℕ) : ℤ) -
      ((uu 2 k : ℕ) : ℤ) = (N + ((rnd 16 16 (P 0) (P 1) (P 2)).val : ℤ) - 8 * G - dR n k) - ((u k : ℕ) : ℤ) := by
    linarith
  rw [hsub] at hdiv ⊢
  have hu16' : ((u k : ℕ) : ℤ) < 16 := by omega
  rw [ediv_sub_of_dvd hdiv (Int.natCast_nonneg _) hu16', Int.cast_add, Int.cast_mul (q : ℤ),
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]


theorem pieceOf_jS (hJ : n.J ≠ 2) : pieceOf (jS n) = n.J := by
  unfold jS
  obtain h | h | h := Nunatak.piece_cases n.J
  · rw [if_pos h, h]; rfl
  · rw [if_neg (by rw [h]; decide), h]; rfl
  · exact absurd h hJ

/-- The shift from `ψ` to the sent value reads only the challenge and the offsets. -/
theorem tZ_eq (hJ : n.J ≠ 2) (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    tZ H mu A s n ω i = (ω.2 (jS n)).1 i -
      ∑ K ∈ univ.erase n.J, (part A n.g K (n.X K) (n.u K) (sChal H mu A s n ω) (n.key K)).1 i := by
  have h1 : sSent H mu A s n ω (jS n) = sParts H mu A s n ω n.J + ω.2 (jS n) := by
    rw [show sSent H mu A s n ω (jS n) = sParts H mu A s n ω (pieceOf (jS n)) + ω.2 (jS n) from rfl, pieceOf_jS n hJ]
  have h2 : sParts H mu A s n ω n.J = ((sView H mu A s n ω).2.2, (sView H mu A s n ω).2.1) -
      ∑ K ∈ univ.erase n.J, part A n.g K (n.X K) (n.u K) (sChal H mu A s n ω) (n.key K) := by
    rw [sParts, Named.parts, complete, update_self]
  rw [tZ, h1, h2, Prod.fst_add, Prod.fst_sub, Prod.fst_sum, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  ring

theorem tR_eq (hJ : n.J ≠ 2) (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    tR H mu A s n ω k = (ω.2 (jS n)).2 k -
      ∑ K ∈ univ.erase n.J, (part A n.g K (n.X K) (n.u K) (sChal H mu A s n ω) (n.key K)).2 k := by
  have h1 : sSent H mu A s n ω (jS n) = sParts H mu A s n ω n.J + ω.2 (jS n) := by
    rw [show sSent H mu A s n ω (jS n) = sParts H mu A s n ω (pieceOf (jS n)) + ω.2 (jS n) from rfl, pieceOf_jS n hJ]
  have h2 : sParts H mu A s n ω n.J = ((sView H mu A s n ω).2.2, (sView H mu A s n ω).2.1) -
      ∑ K ∈ univ.erase n.J, part A n.g K (n.X K) (n.u K) (sChal H mu A s n ω) (n.key K) := by
    rw [sParts, Named.parts, complete, update_self]
  rw [tR, h1, h2, Prod.snd_add, Prod.snd_sub, Prod.snd_sum, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  ring

theorem liftW_add {a : ℤ} {z : Fq} {d : ℕ} (h : liftW a z + d < a + q) : liftW a (z + d) = liftW a z + d := by
  have hm := liftW_mem a z
  have e : ((liftW a z + d : ℤ) : Fq) = z + d := by push_cast; rw [liftW_cast]
  rw [← e]
  exact liftW_eq (by omega) h

theorem nZ_add (ω : Draw n × Offsets) (i : Fin (5 * 256)) (v d : ℕ)
    (h : nZ H mu A s n ω i v + d < aZ n i + q) : nZ H mu A s n ω i (v + d) = nZ H mu A s n ω i v + d := by
  unfold nZ at *
  rw [← liftW_add h]
  refine congrArg _ ?_
  push_cast
  ring

theorem nR_add (ω : Draw n × Offsets) (k : Fin (6 * 256)) (v d : ℕ)
    (h : nR H mu A s n ω k v + d < aR A n k + q) : nR H mu A s n ω k (v + d) = nR H mu A s n ω k v + d := by
  unfold nR at *
  rw [← liftW_add h]
  refine congrArg _ ?_
  push_cast
  ring

end Coeff
end Nunatak.Band
