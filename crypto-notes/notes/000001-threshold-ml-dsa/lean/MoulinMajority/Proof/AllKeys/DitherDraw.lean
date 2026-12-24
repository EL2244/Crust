import MoulinMajority.Proof.AllKeys.DitherRun
open MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.Dither
open Classical Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain.Dither (Kernel fillT fillL keys keys_fill length_keys)
open scoped ENNReal

def blocksOf (l : List Kept) : ℕ := (l.map (·.tries.blocks.length)).sum
def opensOf (l : List Kept) : ℕ := (l.map (·.tries.mus.length)).sum
theorem share_def (C : Caps) (l : List Kept) (i : ℕ) : share C l i =
    { C with blocks := C.blocks - blocksOf (l.eraseIdx i), opens := C.opens - opensOf (l.eraseIdx i) } := rfl
theorem share_set (C : Caps) (l : List Kept) (i : ℕ) (a : Kept) : share C (l.set i a) i = share C l i := by
  simp only [share, erase_set]

variable (κ : Row → Pair → Mat → Kernel)
def filled (j : Store) : PMF Store := (fillKs κ j.1).map (·, j.2)
theorem mean_filled (j : Store) (G : Store → ℝ≥0∞) : mean (filled κ j) G = mean (fillKs κ j.1) fun u => G (u, j.2) :=
  mean_map _ _ _
theorem mean_at {l : List Kept} {i : ℕ} {k : Kept} (h : l[i]? = some k) (G : List Kept → ℝ≥0∞) :
    mean (fillKs κ l) G = mean (fillKs κ l) fun u => mean (fillK κ k) fun k' => G (u.set i k') := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact mean_set κ l i hi G
theorem mean_put (l : List Kept) {i : ℕ} (hi : i < l.length) (k : Kept) (t : Attempts) (G : List Kept → ℝ≥0∞) :
    mean (fillT (κ k.cls.row k.s k.A) t) (fun t' => mean (fillKs κ l) fun u => G (u.set i { k with tries := t' })) =
    mean (fillKs κ (l.set i { k with tries := t })) G := by
  rw [mean_set κ (l.set i { k with tries := t }) i (by simpa using hi)]
  simp only [List.getElem_set_self, fillK, mean_map]
  rw [mean_comm (fillKs κ (l.set i _))]
  exact mean_congr _ fun t' _ => (rest κ l i _ _ _).symm

variable (C : Caps) (m : Moulin.Proof.Class → Chain.Mode) (g : Bytes → Out)
theorem mean_use {l : List Kept} {i : ℕ} {k : Kept} (h : l[i]? = some k) (set : Chain.Cover) (u : IdealSigner.Use)
    (F : Option u.Value × Store → ℝ≥0∞) :
    mean (fillKs κ l) (fun v => mean (run C m g (.use i u) (v, set)) F) =
    mean (fillT (κ k.cls.row k.s k.A) k.tries) fun t => mean (Dither.ans (code (share C l i)
      (m k.cls) k.s k.cls.row k.pk k.T) g u (t, set)) fun o =>
        mean (fillKs κ l) fun v => F (o.1, v.set i { k with tries := o.2.1 }, o.2.2) := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.1 h).1
  rw [mean_at κ h]
  have each : ∀ v ∈ (fillKs κ l).support, mean (fillK κ k) (fun k' => mean (run C m g (.use i u) (v.set i k', set)) F) =
      mean (fillT (κ k.cls.row k.s k.A) k.tries) fun t => mean (Dither.ans (code (share C l i)
        (m k.cls) k.s k.cls.row k.pk k.T) g u (t, set)) fun o => F (o.1, v.set i { k with tries := o.2.1 }, o.2.2) := by
    intro v hv
    have sh := shape_fill κ hv
    have len : v.length = l.length := by simpa using congrArg List.length sh
    rw [fillK, mean_map]
    refine mean_congr _ fun t _ => ?_
    have at_i : (v.set i { k with tries := t }, set).1[i]? = some { k with tries := t } := by simp [len, hi]
    rw [run_use C m g at_i, mean_map]
    simp only [share_set, share_eq C sh, List.set_set]
    rfl
  rw [mean_congr _ each, mean_comm]
  exact mean_congr _ fun t _ => mean_comm _ _ _
end MoulinMajority.AllKeys.Dither
