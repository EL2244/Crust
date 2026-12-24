import Sylvanite.Spec.Lemmas.Math.Privacy.Close
import Sylvanite.Spec.Sample
/-!
Independent list sampling (`seqL`, `iid`) and uniform 64-bit words (`words`); bind/map congruence on supports; `piPMF`
as `seqL`; `words` as `iid` of uniform words.
-/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample

variable {α β : Type}

/-- `n` uniform coin words. -/
noncomputable def words (n : ℕ) : PMF (List (BitVec 64)) :=
  (PMF.uniformOfFintype (Fin n → BitVec 64)).map List.ofFn

/-- Independent samples, one from each law in the list. -/
noncomputable def seqL : List (PMF α) → PMF (List α)
  | [] => PMF.pure []
  | p :: ps => p.bind fun a => (seqL ps).map (a :: ·)

/-- `n` independent samples from `p`. -/
noncomputable def iid (p : PMF α) (n : ℕ) : PMF (List α) := seqL (List.replicate n p)

@[simp] theorem iid_zero (p : PMF α) : iid p 0 = PMF.pure [] := rfl

theorem iid_succ (p : PMF α) (n : ℕ) :
    iid p (n + 1) = p.bind fun a => (iid p n).map (a :: ·) := rfl

theorem bind_congr_support (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).2 ha]

/-- Maps that agree on the support give the same law. -/
theorem map_congr_support (p : PMF α) {f g : α → β} (h : ∀ a ∈ p.support, f a = g a) :
    p.map f = p.map g :=
  bind_congr_support p (f := fun a => PMF.pure (f a)) (g := fun a => PMF.pure (g a))
    fun a ha => by rw [h a ha]

/-- The independent product over `Fin n`, listed in order. -/
theorem piPMF_map_ofFn {n : ℕ} (P : Fin n → PMF α) :
    (piPMF P).map List.ofFn = seqL (List.ofFn P) := by
  induction n with
  | zero =>
    rw [map_congr_support _ (g := fun _ => []) (by simp)]; exact PMF.map_const _ _
  | succ n ih =>
    rw [piPMF_fin_succ, List.ofFn_succ, seqL, ← ih, PMF.map_bind]
    simp [PMF.map_comp, Function.comp_def]

/-- Reads a list back as a vector. -/
def toFn [Zero α] (n : ℕ) (l : List α) : Fin n → α := fun i => l.getD i 0

theorem words_eq (n : ℕ) : words n = iid (PMF.uniformOfFintype (BitVec 64)) n := by
  rw [words, ← piPMF_uniform, piPMF_map_ofFn, iid, List.ofFn_const]

end Sylvanite.Sample
