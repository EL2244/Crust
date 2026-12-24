import SeedEngine.Keyed.Proof.PartsBase
import SeedEngine.Keyed.Proof.Long
import SeedEngine.Keyed.Proof.Queries
/-! Several streams under one label, in the engine. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal

theorem sum_seeds {G : Setting} (S : Finset G.Sets) (f : G.Sets → ℝ) :
    ∑ a ∈ hiddenKeys S, Sum.elim f (fun _ => 0) a = ∑ U ∈ S, f U := by
  rw [hiddenKeys, sum_filter, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ite_self, sum_const_zero, add_zero]
  convert (sum_filter (s := univ) (· ∈ S) f).symm.trans (sum_congr (s₂ := S) (by ext; simp) fun _ _ => rfl)

theorem longParts : LongParts := by
  intro G _ X K π Y₀ _ _ F₀ gen long c h₁ h₂ h₃ S A n hn F
  rw [terms, sdiff_empty, ← sum_seeds, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have q := queries G X K F S ∅ a A
  refine (inParts _ _ _ _ _ π G.oracle _ _).trans ?_
  rcases a with U | p
  · exact longStreams _ _ _ _ _ _ G.oracle F₀ gen long _ _ h₃
      ((partCalls _ _ _ _ π _ c n).2.2 K.Seeded long h₁ h₂ (q.2.2.2 n hn))
  · have z : Distinct K.Seeded 0 (solver X S F ∅ (.inr p) A) ∅ :=
      (longCalls _ _ _ K.Ans K.Ans (fun _ => id) K.Seeded _ 0 0).2.2.2.2 (q.1.of_le fun x => by
        rcases x with y | l
        · simp
        · simp only [Sum.elim_inr, decide_eq_true_eq]
          rintro ⟨n, U, rfl⟩ e
          cases e)
    exact longStreams _ _ _ _ _ _ G.oracle F₀ gen long _ 0 h₃
      ((partCalls _ _ _ _ π _ c 0).2.2 K.Seeded long h₁ h₂ z)

theorem keepsBound : KeepsBound := fun _ _ _ _ => Iff.rfl

end SeedEngine.Keyed.Proof
