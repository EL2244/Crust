import Nunatak.Band.Proof.Coords
import Nunatak.Band.Proof.Dealer.View
import Nunatak.Band.Proof.Dealer.Pieces
/-! # The dealer's view in the coordinates of the ideal run

The dealer lacks piece `C`. Fix the hidden dither `u'_C` and the dither `d` of the hidden nonce piece. Then each
coefficient of `ψ` is an affine function of the same coefficient of the nonce `y`, each coefficient of `ψ'` an affine
function of the same coefficient of the commitment `w = A y + e`, and the high bits `w₁` are read coefficient by
coefficient from `w`. So the view is a function of the high bits and of one mark for each coefficient of `y` and of
`w`, which is the form of `piecesV`. -/
noncomputable section
namespace Nunatak.Band.Dealer
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

/-- The known pieces `W_A` and `W_B` of the commitment, and their points `X'`. -/
def wA : Vec 6 Fq := wOf A 0 n.g (n.X 0) 0
def wB : Vec 6 Fq := wOf A 1 n.g (n.X 1) 0
def xA' : Vec 6 (ZMod (16 * q)) := x'Of 0 (wA A n) (n.u 0)
def xB' : Vec 6 (ZMod (16 * q)) := x'Of 1 (wB A n) (n.u 1)
/-- The hidden point `X'_C` at a coefficient `w` of the whole commitment and the hidden dither `u`. -/
def xC' (u : Dither) (k : Fin (6 * 256)) (w : Fq) : ZMod (16 * q) := x'Of 2 (fun _ => w - wA A n k - wB A n k) u k
/-- The high bits of a coefficient of the commitment. -/
def cellW (u : Dither) (k : Fin (6 * 256)) (w : Fq) : ZMod 16 := rnd 16 16 (xA' A n k) (xB' A n k) (xC' A n u k w)

/-- The challenge at the high bits `a`. -/
def chal (a : Vec 6 (ZMod 16)) : Fin 256 → ℤ := Gyre.Online.cOf H mu a
/-- The parts `A` and `B` plus their offsets: the values that the signers cut into cells. -/
def sentA (a : Vec 6 (ZMod 16)) : ModPair := part A n.g 0 (n.X 0) (n.u 0) (chal H mu a) (n.key 0) + n.offsets 0
def sentB (a : Vec 6 (ZMod 16)) : ModPair := part A n.g 1 (n.X 1) (n.u 1) (chal H mu a) (n.key 1) + n.offsets 1
/-- The sum of the dithers of the three nonce pieces, with `d` the hidden one. -/
def dsum (d : Vec 5 (ZMod 8)) (i : Fin (5 * 256)) : ℤ := (dither (n.X 0) i).val + (dither (n.X 1) i).val + (d i).val
/-- `ψ = 8 (y + G) + U - g + 8 c s₁` at a coefficient. -/
def psiAt (d : Vec 5 (ZMod 8)) (a : Vec 6 (ZMod 16)) (i : Fin (5 * 256)) (y : Fq) : Fq :=
  8 * (y + G) + (dsum n d i : Fq) - ((n.g i).val : Fq) + 8 * scale (chal H mu a) (modq s.1) i
/-- `ψ' = X'_A + X'_B + X'_C - 16 c s₂` at a coefficient. -/
def psi'At (u : Dither) (a : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) (w : Fq) : Fq :=
  ((xA' A n k).val : Fq) + ((xB' A n k).val : Fq) + ((xC' A n u k w).val : Fq) - 16 * scale (chal H mu a) (modq s.2) k

/-- The mark of a coefficient of the nonce. -/
def fz (d : Vec 5 (ZMod 8)) (a : Vec 6 (ZMod 16)) (i : Fin (5 * 256)) (y : Fq) : Bool × Bool :=
  zMark (psiAt H mu s n d a i y - (sentA H mu A n a).1 i - (sentB H mu A n a).1 i) ((sentA H mu A n a).1 i)
    ((sentB H mu A n a).1 i)
/-- The mark of a coefficient of the commitment. -/
def gr (u : Dither) (a : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) (w : Fq) : Bool × Bool × Bool :=
  rMark (a k) (scale (chal H mu a) (low (image A s)) k) (ditherInt u k)
    (psi'At H mu A s n u a k w - (sentA H mu A n a).2 k - (sentB H mu A n a).2 k) ((sentA H mu A n a).2 k)
    ((sentB H mu A n a).2 k)
/-- The dealer's view from the high bits and the marks. -/
def viewD (x : Vec 6 (ZMod 16) × Vec 5 (Bool × Bool) × Vec 6 (Bool × Bool × Bool)) : Seen :=
  seenOf x.1 n.offsets x.2.1 x.2.2
/-- The dealer's view in coordinates. -/
def seenC (d : Vec 5 (ZMod 8)) (u : Dither) (y : Vec 5 Fq) (w : Vec 6 Fq) : Seen :=
  viewD n (viewV (cellW A n u) (fz H mu A s n d) (gr H mu A s n u) y w)

/-- What an attempt's values show to the dealer, with the true hidden dither. -/
def seenTrue (v : View) (u : Dither) : Seen :=
  (shownOf (image A s) (Gyre.Online.cOf H mu v.1) 2 (n.parts A (Gyre.Online.cOf H mu v.1) v) n.offsets v.1
    (ditherInt u)).1

theorem val_add_mod8 (z : ZMod (8 * q)) : (z.val : Fq) = 8 * ((z.val / 8 : ℕ) : Fq) + ((z.val : ZMod 8).val : Fq) := by
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.div_add_mod z.val 8]
  rw [Nat.cast_add, Nat.cast_mul]
  norm_num

/-- `ψ` of an attempt in the coordinates of the nonce. -/
theorem psiOf_eq (hJ : n.J = 2) (x : NoncePiece) (hx : gOf (update n.X n.J x) = n.g) (c : Fin 256 → ℤ)
    (a : Vec 6 (ZMod 16)) (hc : c = chal H mu a) (i : Fin (5 * 256)) :
    psiOf (update n.X n.J x) c s i = psiAt H mu s n (dither x) a i (nonceOf (update n.X n.J x) i) := by
  subst hc
  rw [hJ] at hx ⊢
  have h0 : update n.X 2 x 0 = n.X 0 := update_of_ne (by decide) _ _
  have h1 : update n.X 2 x 1 = n.X 1 := update_of_ne (by decide) _ _
  have h2 : update n.X 2 x 2 = x := update_self _ _ _
  have hg : gOf (update n.X 2 x) i = n.g i := congrFun hx i
  have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  simp only [psiOf, psiAt, nonceOf, modq, dsum, Fin.sum_univ_three, h0, h1, h2, hg, top, dither]
  rw [val_add_mod8 (n.X 0 i), val_add_mod8 (n.X 1 i), val_add_mod8 (x i)]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  have e : (8 : Fq) * (2 * (G : Fq) * ((n.g i).val : Fq)) + ((n.g i).val : Fq) = ((q : ℕ) : Fq) * ((n.g i).val : Fq) := by
    simp only [G, q]; push_cast; ring
  rw [hq, zero_mul] at e
  linear_combination e

theorem erase_two : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide

theorem complete_two (f : Piece → ModPair) (S : ModPair) :
    complete 2 f S 0 = f 0 ∧ complete 2 f S 1 = f 1 ∧ complete 2 f S 2 = S - (f 0 + f 1) := by
  refine ⟨update_of_ne (by decide) _ _, update_of_ne (by decide) _ _, ?_⟩
  rw [complete, update_self, erase_two, sum_pair (by decide)]

theorem x'Of_apply_congr {K : Piece} {w w' : Vec 6 Fq} {u : Vec 6 (Fin 16)} {k : Fin (6 * 256)} (h : w k = w' k) :
    x'Of K w u k = x'Of K w' u k := by
  simp only [x'Of, h]

section Ideal
variable {H mu A s n}

/-- The hidden piece of the shifted commitment, at a coefficient. -/
theorem wOf_two (hJ : n.J = 2) (x : NoncePiece) (hx : gOf (update n.X n.J x) = n.g) (e : Vec 6 Fq) (k : Fin (6 * 256)) :
    wOf A 2 n.g x (-e) k = (A.app (nonceOf (update n.X n.J x)) + e) k - wA A n k - wB A n k := by
  have h := congrFun (sum_wE A (update n.X n.J x) n.J e) k
  rw [hJ] at h hx ⊢
  simp only [Fin.sum_univ_three, Finset.sum_apply, hx, update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    update_of_ne (show (1 : Fin 3) ≠ 2 by decide), update_self, if_neg (show (0 : Fin 3) ≠ 2 by decide),
    if_neg (show (1 : Fin 3) ≠ 2 by decide), if_true] at h
  rw [← h]
  simp only [wA, wB]
  ring

theorem commitE_zero_eq (hJ : n.J = 2) (x : NoncePiece) (hx : gOf (update n.X n.J x) = n.g) (e : Vec 6 Fq)
    (u : Dither) : commitE A (update n.X n.J x) (update n.u n.J u) n.J e 0 = xA' A n := by
  rw [hJ] at hx ⊢
  simp only [commitE, hx, update_of_ne (show (0 : Fin 3) ≠ 2 by decide), if_neg (show (0 : Fin 3) ≠ 2 by decide), xA', wA]
theorem commitE_one_eq (hJ : n.J = 2) (x : NoncePiece) (hx : gOf (update n.X n.J x) = n.g) (e : Vec 6 Fq)
    (u : Dither) : commitE A (update n.X n.J x) (update n.u n.J u) n.J e 1 = xB' A n := by
  rw [hJ] at hx ⊢
  simp only [commitE, hx, update_of_ne (show (1 : Fin 3) ≠ 2 by decide), if_neg (show (1 : Fin 3) ≠ 2 by decide), xB', wB]
theorem commitE_two_eq (hJ : n.J = 2) (x : NoncePiece) (hx : gOf (update n.X n.J x) = n.g) (e : Vec 6 Fq)
    (u : Dither) (k : Fin (6 * 256)) : commitE A (update n.X n.J x) (update n.u n.J u) n.J e 2 k =
      xC' A n u k ((A.app (nonceOf (update n.X n.J x)) + e) k) := by
  have w2 := wOf_two (A := A) hJ x hx e k
  rw [hJ] at hx w2 ⊢
  simp only [commitE, hx, update_self, if_true, xC']
  exact x'Of_apply_congr w2

theorem seenOf_congr {w w' : Vec 6 (ZMod 16)} {ζ : Offsets} {zm zm' : Vec 5 (Bool × Bool)}
    {rm rm' : Vec 6 (Bool × Bool × Bool)} (h1 : w = w') (h2 : zm = zm') (h3 : rm = rm') :
    seenOf w ζ zm rm = seenOf w' ζ zm' rm' := by
  subst h1 h2 h3; rfl

theorem zMarks_parts (t : Vec 6 Fq) (c : Fin 256 → ℤ) (f : Piece → ModPair) (ψ : Vec 5 Fq) (ψ' : Vec 6 Fq)
    (ζ : Offsets) (w1 : Vec 6 (ZMod 16)) (uC : Vec 6 ℤ) (i : Fin (5 * 256)) :
    zMarks (sharedOf t c (complete 2 f (ψ, ψ')) ζ w1 uC) (sentOf (complete 2 f (ψ, ψ')) ζ) i =
      zMark (ψ i - (f 0 + ζ 0).1 i - (f 1 + ζ 1).1 i) ((f 0 + ζ 0).1 i) ((f 1 + ζ 1).1 i) := by
  obtain ⟨h0, h1, h2⟩ := complete_two f (ψ, ψ')
  have e0 : sentOf (complete 2 f (ψ, ψ')) ζ 0 = f 0 + ζ 0 := by
    rw [← h0]; rfl
  have e1 : sentOf (complete 2 f (ψ, ψ')) ζ 1 = f 1 + ζ 1 := by
    rw [← h1]; rfl
  simp only [zMarks, sharedOf, e0, e1, h2]
  congr 1
  simp only [Prod.fst_sub, Prod.fst_add, Pi.sub_apply, Pi.add_apply]
  ring

theorem rMarks_parts (t : Vec 6 Fq) (c : Fin 256 → ℤ) (f : Piece → ModPair) (ψ : Vec 5 Fq) (ψ' : Vec 6 Fq)
    (ζ : Offsets) (w1 : Vec 6 (ZMod 16)) (uC : Vec 6 ℤ) (k : Fin (6 * 256)) :
    rMarks (sharedOf t c (complete 2 f (ψ, ψ')) ζ w1 uC) (sentOf (complete 2 f (ψ, ψ')) ζ) k =
      rMark (w1 k) (scale c (low t) k) (uC k) (ψ' k - (f 0 + ζ 0).2 k - (f 1 + ζ 1).2 k) ((f 0 + ζ 0).2 k)
        ((f 1 + ζ 1).2 k) := by
  obtain ⟨h0, h1, h2⟩ := complete_two f (ψ, ψ')
  have e0 : sentOf (complete 2 f (ψ, ψ')) ζ 0 = f 0 + ζ 0 := by
    rw [← h0]; rfl
  have e1 : sentOf (complete 2 f (ψ, ψ')) ζ 1 = f 1 + ζ 1 := by
    rw [← h1]; rfl
  simp only [rMarks, sharedOf, e0, e1, h2]
  congr 1
  simp only [Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply]
  ring

theorem chal_eq (a : Vec 6 (ZMod 16)) : chal H mu a = Gyre.Online.cOf H mu a := rfl

/-- **The dealer's view at a draw of the ideal run is its function of the coordinates.** -/
theorem seenTrue_eq (hJ : n.J = 2) (x : NoncePiece) (hx : gOf (update n.X n.J x) = n.g) (e : Vec 6 Fq) (u : Dither) :
    seenTrue H mu A s n (viewE H mu A s (update n.X n.J x) (update n.u n.J u) n.J e) u =
      seenC H mu A s n (dither x) u (nonceOf (update n.X n.J x)) (A.app (nonceOf (update n.X n.J x)) + e) := by
  have hw1 : highE A (update n.X n.J x) (update n.u n.J u) n.J e =
      fun k => cellW A n u k ((A.app (nonceOf (update n.X n.J x)) + e) k) := by
    funext k
    simp only [highE, cellW]
    rw [commitE_zero_eq hJ x hx, commitE_one_eq hJ x hx, commitE_two_eq hJ x hx]
  have hparts (c : Fin 256 → ℤ) (v : View) : n.parts A c v =
      complete 2 (fun K => part A n.g K (n.X K) (n.u K) c (n.key K)) (v.2.2, v.2.1) := by
    simp only [Named.parts, hJ]
  unfold seenTrue seenC viewD
  rw [seen_eq, hparts]
  simp only [viewV, viewE]
  rw [hw1]
  refine seenOf_congr rfl ?_ ?_
  · funext i
    rw [zMarks_parts]
    simp only [fz, sentA, sentB, chal_eq]
    rw [psiOf_eq H mu s n hJ x hx _ _ (chal_eq _).symm]
  · funext k
    rw [rMarks_parts]
    simp only [gr, sentA, sentB, chal_eq, psi'At, psi'Of, Fin.sum_univ_three]
    rw [commitE_zero_eq hJ x hx, commitE_one_eq hJ x hx, commitE_two_eq hJ x hx]

end Ideal
end Nunatak.Band.Dealer
