import Mathlib
noncomputable section
namespace MoulinMajority.Check.Early
open Classical
open scoped ENNReal
variable {V β γ : Type}

def Mix (ν : PMF V) (M : β → Prop) (p : PMF β) (p' : V → PMF β) : Prop :=
  p = ν.bind p' ∧ ∀ v v' r, ¬ M r → p' v r = p' v' r
variable {ν : PMF V} {M : β → Prop}
theorem Mix.same (p : PMF β) : Mix ν M p fun _ => p := ⟨(PMF.bind_const _ _).symm, fun _ _ _ _ => rfl⟩
theorem Mix.all {p' : V → PMF β} (h : ∀ v, ∀ r ∈ (p' v).support, M r) : Mix ν M (ν.bind p') p' := by
  refine ⟨rfl, fun v v' r n => ?_⟩
  have z (u) : p' u r = 0 := by by_contra z; exact n (h u r z)
  rw [z, z]
theorem Mix.bind (q : PMF γ) {f : γ → PMF β} {f' : V → γ → PMF β} (h : ∀ y ∈ q.support, Mix ν M (f y) (f' · y)) :
    Mix ν M (q.bind f) fun v => q.bind (f' v) := by
  constructor
  · rw [PMF.bind_comm]
    ext r
    simp only [PMF.bind_apply (p := q)]
    refine tsum_congr fun y => ?_
    by_cases z : q y = 0
    · simp [z]
    · rw [(h y z).1]
  · intro v v' r n
    simp only [PMF.bind_apply]
    refine tsum_congr fun y => ?_
    by_cases z : q y = 0
    · simp [z]
    · rw [(h y z).2 v v' r n]
theorem Mix.map {p : PMF β} {p' : V → PMF β} {N : γ → Prop} (f : β → γ) (h : Mix ν M p p') (hN : ∀ r, M r → N (f r)) :
    Mix ν N (p.map f) fun v => (p' v).map f := by
  refine ⟨by rw [h.1, PMF.map_bind], fun v v' r n => ?_⟩
  simp only [PMF.map_apply]
  refine tsum_congr fun y => ?_
  split_ifs with e
  · exact h.2 v v' y fun t => n (e ▸ hN y t)
  · rfl
theorem Mix.eq {p : PMF β} {p' : V → PMF β} (h : Mix ν M p p') (n : ∀ r, ¬ M r) (v : V) : p' v = p := by
  have e : p' = fun _ => p' v := funext fun u => PMF.ext fun r => h.2 u v r (n r)
  rw [h.1, e, PMF.bind_const]

end MoulinMajority.Check.Early
