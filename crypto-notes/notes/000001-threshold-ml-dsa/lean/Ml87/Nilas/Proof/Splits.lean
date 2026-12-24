import Ml87.Nilas.Proof.SplitForge
-- A copy of `Nilas.Proof.Splits` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Facts on the run that the split uses -/
noncomputable section
namespace Nilas.Split
open Common ShortLived Classical Function Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) {p : ℕ}

theorem signing_eq {K K' : List (I.PK × I.SK)} {k} (hk : K[p]? = some k) (same : ∀ q ≠ p, K[q]? = K'[q]?) (c log) :
    signing P I K c = Prod.fst <$> logging P I p k.2 K' c log := by
  rcases c with x | ⟨q, m⟩
  · rfl
  · simp only [logging]
    split_ifs with e
    · simp only [signing, e, hk, Functor.map_map, id_map']
    · simp only [signing, same q e, Functor.map_map, id_map']
theorem good_start (K : List (I.PK × I.SK)) : State.Good (⟨K, [], fun _ => none, 0, []⟩ : State P I) := fun _ _ h => nomatch h
variable [Inhabited I.Sig]

omit [Inhabited I.Sig] in
/-- The run ends with `n` keys and at most `w` signatures. -/
theorem leaves_run {n w : ℕ} {𝒜 : Adversary P I} (hw : ∀ i, Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)) :
    Leaves (fun x => x.2.2.keys.length = n ∧ x.2.1.sigs.length ≤ w) (run P I n 𝒜) := by
  refine leaves_seq _ fun a => leaves_seq _ fun made => Leaves.bind (leaves_via ((leaves_served (hw _) _ _).and
    (Leaves.serve (B := fun g => g.Good ∧ g.keys.length = n) _ (fun x g hg => (onward_host x g).mono fun r h =>
      ⟨(h hg.1).2, (h hg.1).1.keys ▸ hg.2⟩) _ _ ⟨good_start _, List.length_ofFn⟩)) _) fun r hr => ⟨hr.2.2, hr.1⟩
end Nilas.Split

namespace Nilas.Plan
open Common Split
instance {IK : Type} {b : ℕ} (x : Point IK b) : Countable x.Ans := by cases x <;> infer_instance
end Nilas.Plan
