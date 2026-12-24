import Sylvanite.Spec.Cost.Sharp
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Spec.Sponge.Lift
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Sample.Small
/-! Rounding the law of a password to one that a program draws from uniform words, for a uniform choice. -/
open ENNReal
namespace Sylvanite.Cost
open Final Model Scheme Privacy _root_.Sylvanite.Comp
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} (r : PMF Final.Bytes → PMF Final.Bytes)

/-- The adversary that enrols `r D` where `A` enrols `D`. -/
noncomputable def rounded {α} (A : M.Adv Pw (Pw.Ans Leak) α) : M.Adv Pw (Pw.Ans Leak) α :=
  A.subst fun
    | .inr (.enrol D) => call (RG := Pw.Ans Leak) (.enrol (r D))
    | q => Comp.ask q

/-- `r` moves each law by at most `δ` and keeps one length. -/
structure Rounds (δ : ℝ≥0∞) : Prop where
  close : ∀ D, Close δ D (r D)
  len : ∀ D n, (∀ x ∈ D.support, x.length = n) → ∀ x ∈ (r D).support, x.length = n

open Classical in
/-- A uniform choice among `m` passwords is rounded by reducing `W` words modulo `m`. -/
theorem rounds_uniform (m W : ℕ) [NeZero m] (e : ZMod m → Final.Bytes) :
    Rounds (fun D => if D = (PMF.uniformOfFintype _).map e then (Sample.words W).map fun c => e (Spec.Sample.wide c) else D)
      (m / 2 ^ (64 * W)) where
  close D := by
    split_ifs with h
    · have := ((Sample.wide_mod_dom W m).close.map e).symm
      rwa [add_zero, PMF.map_comp, ← h] at this
    · exact fun _ => ⟨le_self_add, le_self_add⟩
  len D n hn x hx := by
    split_ifs at hx with h
    · obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
      exact hn _ (h ▸ (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩)
    · exact hn x hx

end Sylvanite.Cost
