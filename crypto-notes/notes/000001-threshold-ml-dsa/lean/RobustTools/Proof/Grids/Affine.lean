import RobustTools.Statement.Grids
import RobustTools.Proof.FormsAffine

/-! # Accounts on grids: the form `Δ` is affine -/
noncomputable section
namespace RobustTools.Grids
open Finset Function Classical Common
open RobustTools.Checks (said coin depth)
open RobustTools.Proof.Form (affine mem_mul mem_add mem_sub mem_neg mem_sum mem_list affine_const affine_at Inside affine_wires getD_mem)
open SeedEngine (Triple)

/-- `Δ` is affine: the first half of `GridDelta`. -/
def DeltaAffine : Prop := ∀ (G : Checks) (S : Statement G) (t : G.Talk) (c : G.Rg), G.Ok → Straight S → Affine (G.forms c) (delta S t c)

theorem mem_when {T K : Type} [CommRing K] {M : Submodule K (T → K)} {P : Prop} [Decidable P] {φ ψ : T → K} (h : P → φ ∈ M) (h' : ¬ P → ψ ∈ M) :
    (fun u => if P then φ u else ψ u) ∈ M := by
  split_ifs with p; exacts [h p, h' p]

theorem inside_cut {T K : Type} [CommRing K] {M : Submodule K (T → K)} {d : T → Triple Unit K} (h : Inside M d) (n : ℕ) :
    Inside M fun u => cut (d u) n :=
  ⟨fun k => mem_when (fun _ => h.1 k) fun _ => M.zero_mem, fun k => mem_when (fun _ => h.2.1 k) fun _ => M.zero_mem, h.2.2⟩

variable {G : Checks} {S : Statement G} {t : G.Talk} {c : G.Rg}
theorem folded_affine (ok : G.Ok) (s : Straight S) (n : ℕ) : Inside (affine (G.forms c) Mask) fun h => folded S t c h n := by
  induction n with
  | zero =>
    have m {q : Row _ _ × ℕ} (hq : q ∈ (S c).rows.zipIdx) := (s c).2 q.1 (List.fst_mem_of_mem_zipIdx hq)
    refine ⟨fun k => mem_when (fun hk => mem_list _ fun q hq => mem_mul _ (affine_wires _ (ok c).1 ((m hq).1 k hk) _))
      fun _ => mem_when (fun _ => affine_at _ _) fun _ => Submodule.zero_mem _, fun k => ?_,
      mem_neg (mem_list _ fun q hq => mem_mul _ (affine_wires _ (ok c).1 (m hq).2 _))⟩
    simpa only [folded, Sheet.start, List.map_nil, List.append_nil] using
      getD_mem _ (fun φ hφ => affine_wires (shape S c) (ok c).1 ((s c).1 φ hφ) (said t c 0)) (l' := []) (by simp) k
  | succ n ih => exact inside_cut (ih.next (fun m => mem_add (affine_at _ _) (affine_const (ok c).1 _)) ..) _

theorem deltaAffine : DeltaAffine := fun G S t c ok s => by
  have := folded_affine (t := t) (c := c) ok s (shape S c).blocks.length
  change (fun h => delta S t c h) ∈ affine (G.forms c) Mask
  unfold delta
  by_cases p : (shape S c).Plain
  · simp only [if_pos p]; exact mem_neg this.2.2
  · simp only [if_neg p]
    exact mem_add (mem_sub (mem_mul _ (this.2.1 0)) this.2.2) (mem_mul _ (mem_sub (this.1 0) (affine_const (ok c).1 _)))

end RobustTools.Grids
