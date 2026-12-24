import Gyre.Keyed.Quantum.Proof.RedrawPlain
import Gyre.Keyed.Proof.RedrawBits
/-! # Uniform polynomials and items give uniform streams -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- The points that game 3 inlays in the stream of member `l` of a dealing of `r` rows: the polynomial at `l`, less the item. -/
def vOf (r : ℕ) (M : Members p) (j : Party p) (c : Rows p (Poly p)) (u : Party p → Rows p Fq) (l : Party p) : Rows p Fq :=
  fun t => (trim r c t).at l - gaps r M j u l t
theorem inlay_add' (r : ℕ) (v v' : Rows p Fq) (w w' : Long) : inlay r (v + v') (w + w') = inlay r v w + inlay r v' w' := by
  funext c; simp only [inlay, Pi.add_apply]; split_ifs <;> simp [Shape.nth_add]
theorem vOf_add (r : ℕ) (M : Members p) (j : Party p) (c c' : Rows p (Poly p)) (u u' : Party p → Rows p Fq) :
    vOf r M j (c + c') (u + u') = vOf r M j c u + vOf r M j c' u' := by
  funext l t
  simp only [vOf, trim, gaps, Pi.add_apply]
  split_ifs <;> simp [Poly.at, trim, *, add_mul, sum_add_distrib] <;> ring
theorem inlay_spread' (r : ℕ) (hr : r ≤ p.rows) (hp : p.rows + 16 ≤ 2 ^ 25) (L : Long) : inlay r (spread (p := p) r L) L = L := by
  funext c
  have hc := c.isLt
  unfold inlay spread nth
  split_ifs <;> first | rfl | omega | skip
  all_goals simp_all <;> omega
theorem streams_uniform' (ok : p.Ok) (hr : p.rows ≤ 2 ^ 24) (r : ℕ) (hr' : r ≤ p.rows) (M : Members p) (j : Party p)
    (g : (Party p → Long) → ℝ≥0∞) :
    mean (unif (Rows p (Poly p))) (fun c => mean (unif (Party p → Rows p Fq)) fun u => mean (unif (Party p → Long)) fun w =>
      g fun l => inlay r (vOf r M j c u l) (w l)) = mean (unif _) g := by
  let f : (Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long) →+ (Party p → Long) :=
    AddMonoidHom.mk' (fun y l => inlay r (vOf r M j y.1.1 y.1.2 l) (y.2 l)) fun a b => by
      funext l; simp only [Prod.fst_add, Prod.snd_add, vOf_add, Pi.add_apply, inlay_add']
  have e : (mean (unif (Rows p (Poly p))) fun c => mean (unif (Party p → Rows p Fq)) fun u => mean (unif (Party p → Long)) fun w =>
      g fun l => inlay r (vOf r M j c u l) (w l)) = mean (unif _) fun y => g (f y) := by
    rw [mean_unif_prod, mean_unif_prod]; rfl
  rw [e]
  refine Shape.mean_onto f (fun L => ?_) g
  choose c hc using fun t => Shape.fits_seeded ok M j (fun l => spread r (L l) t)
  refine ⟨((c, fun l t => (trim r c t).at l - spread r (L l) t), L), funext fun l => ?_⟩
  show inlay r (vOf r M j c _ l) (L l) = L l
  have : vOf r M j c (fun l t => (trim r c t).at l - spread r (L l) t) l = spread r (L l) := by
    funext t
    by_cases d : r ≤ t.val ∧ t.val < p.rows
    · have s0 : spread (p := p) r (L l) t = 0 := by
        unfold spread; rw [if_neg (by omega), if_neg (by omega)]
      simp only [vOf, gaps, trim, if_pos d, s0]
      split_ifs
      · simp [Poly.at]
      · show (0 : Poly p).at l - (if _ then 0 else _) = 0; rw [if_pos d]; simp [Poly.at]
    · have tc : trim r c t = c t := if_neg d
      simp only [vOf, gaps, tc]
      split_ifs with h2
      · rw [Pi.zero_apply, sub_zero]; exact hc t l h2
      · show (c t).at l - (if _ then 0 else _) = _; rw [if_neg d]; dsimp only; rw [tc]; ring
  rw [this, inlay_spread' _ hr' (by omega)]
end Gyre.Keyed.Typed.Lifted
