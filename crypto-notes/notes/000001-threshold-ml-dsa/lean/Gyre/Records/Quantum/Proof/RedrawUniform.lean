import Gyre.Records.Quantum.Proof.RedrawSame
import Gyre.Records.Proof.Seeded
import Gyre.Keyed.Quantum.Proof.RedrawUniform
/-! # Uniform polynomials and items give uniform streams -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
open Gyre.Keyed.Typed.Lifted (inlay_add' inlay_spread')
variable {p : Setup} {π : Primitives}

/-- The points that game 3 inlays in the stream of member `l` of a dealing of `r` rows: the polynomial at `l`, less the item. -/
def vOf (r : ℕ) (com : Committee p) (M : Members p) (j : Party p) (c : Rows p (Poly p)) (u : Party p → Rows p Fq) (l : Party p) : Rows p Fq :=
  fun t => com.at (trim r (fun t => com.cut (c t)) t) l - gaps r com M j u l t
theorem vOf_add (r : ℕ) (com : Committee p) (M : Members p) (j : Party p) (c c' : Rows p (Poly p)) (u u' : Party p → Rows p Fq) :
    vOf r com M j (c + c') (u + u') = vOf r com M j c u + vOf r com M j c' u' := by
  funext l t
  have cut (a b : Poly p) : com.cut (a + b) = com.cut a + com.cut b := by
    funext k; simp only [Committee.cut, Pi.add_apply]; split <;> simp
  simp only [vOf, trim, gaps, Pi.add_apply, cut]
  split_ifs <;> simp [Committee.at, trim, *, add_mul, sum_add_distrib] <;> ring
theorem streams_uniform' (hr : p.rows ≤ 2 ^ 24) (r : ℕ) (hr' : r ≤ p.rows) {com : Committee p} (ok : com.Ok) {M : Members p}
    (hM : ∀ i, (M i).isSome → i ∈ com.members) (j : Party p) (g : (Party p → Long) → ℝ≥0∞) :
    mean (unif (Rows p (Poly p))) (fun c => mean (unif (Party p → Rows p Fq)) fun u => mean (unif (Party p → Long)) fun w =>
      g fun l => inlay r (vOf r com M j c u l) (w l)) = mean (unif _) g := by
  let f : (Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long) →+ (Party p → Long) :=
    AddMonoidHom.mk' (fun y l => inlay r (vOf r com M j y.1.1 y.1.2 l) (y.2 l)) fun a b => by
      funext l; simp only [Prod.fst_add, Prod.snd_add, vOf_add, Pi.add_apply, inlay_add']
  have e : (mean (unif (Rows p (Poly p))) fun c => mean (unif (Party p → Rows p Fq)) fun u => mean (unif (Party p → Long)) fun w =>
      g fun l => inlay r (vOf r com M j c u l) (w l)) = mean (unif _) fun y => g (f y) := by
    rw [mean_unif_prod, mean_unif_prod]; rfl
  rw [e]
  refine Keyed.Shape.mean_onto f (fun L => ?_) g
  choose c hcut hc using fun t => fits_seeded ok hM j (fun l => spread r (L l) t)
  refine ⟨((c, fun l t => com.at (trim r c t) l - spread r (L l) t), L), funext fun l => ?_⟩
  show inlay r (vOf r com M j c _ l) (L l) = L l
  have : vOf r com M j c (fun l t => com.at (trim r c t) l - spread r (L l) t) l = spread r (L l) := by
    funext t
    simp only [vOf, hcut]
    by_cases d : r ≤ t.val ∧ t.val < p.rows
    · have s0 : spread (p := p) r (L l) t = 0 := by
        unfold spread; rw [if_neg (by omega), if_neg (by omega)]
      simp only [gaps, trim, if_pos d, s0]
      split_ifs
      · simp [Committee.at]
      · show com.at (0 : Poly p) l - (if _ then 0 else _) = 0; rw [if_pos d]; simp [Committee.at]
    · have tc : trim r c t = c t := if_neg d
      simp only [gaps, tc]
      split_ifs with h2
      · rw [Pi.zero_apply, sub_zero]; exact hc t l h2
      · show com.at (c t) l - (if _ then 0 else _) = _; rw [if_neg d]; dsimp only; rw [tc]; ring
  rw [this, inlay_spread' _ hr' (by omega)]
/-- Uniform items and streams in game 2 against uniform polynomials, items and streams in game 3: the streams of game 2 are those
of game 3 with the points inlaid. -/
theorem couple_inputs (hr : p.rows ≤ 2 ^ 24) {r₀ : ℕ} (hr₀ : r₀ ≤ p.rows) {com : Committee p} (ok : com.Ok) {M : Members p}
    (hM : ∀ i, (M i).isSome → i ∈ com.members) (j : Party p) :
    Coupled (fun (y : (Party p → Rows p Fq) × (Party p → Long)) (y' : (Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long)) =>
      y.2 = fun l => inlay r₀ (vOf r₀ com M j y'.1.1 y'.1.2 l) (y'.2 l)) 1 0 (unif _) (unif _) := by
  let G (y' : (Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long)) : Party p → Long :=
    fun l => inlay r₀ (vOf r₀ com M j y'.1.1 y'.1.2 l) (y'.2 l)
  refine Coupled.of_joint ((unif _).bind fun y' => (unif (Party p → Rows p Fq)).map fun u => ((u, G y'), y')) ?_ ?_ ?_
  · refine ext_mean fun φ => ?_
    simp only [mean_map, mean_bind]
    rw [mean_comm, mean_unif_prod]
    refine congrArg _ (funext fun u => ?_)
    rw [mean_unif_prod, mean_unif_prod]
    exact streams_uniform' hr r₀ hr₀ ok hM j fun w => φ (u, w)
  · refine ext_mean fun φ => ?_
    simp only [mean_map, mean_bind, mean_const]
  · intro y hy
    obtain ⟨y', -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rfl
end Gyre.Records.Typed.Lifted.Redraw
