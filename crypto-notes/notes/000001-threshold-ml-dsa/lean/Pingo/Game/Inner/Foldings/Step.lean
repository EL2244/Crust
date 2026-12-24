import Pingo.Game.Inner.Foldings.Calls
import Pingo.Game.Inner.Foldings.Mix

/-! # Pingo: one call in stages 10 and 11 -/
noncomputable section
namespace Pingo.Game.FoldHop
open Classical Finset Function
open Common Coin Relation Ledger
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {f : Prop} {s : St Γ} {t : Fips}
  {G : Moves Γ → Moves Γ} {V : Moves Γ → Vecs Γ} {x : Inner Γ}

instance : Fintype (Col Γ) := @Pi.instFintype _ _ _ _ fun _ => inferInstance
instance : Fintype (Mask Γ) := inferInstance
instance : Fintype (Moves Γ) := @Pi.instFintype _ _ (Classical.decEq _) _ fun _ => inferInstance
/-- The state of stage 10 over a state of stage 11. -/
def lift (w : Whole Γ) (φ : Moves Γ) (v : Vecs Γ) : Whole Γ := ((w.1.1, w.1.2.1, w.1.2.2.refold φ v id), w.2)
def Over (C : Finset (Party Γ)) (g : Moves Γ → Whole Γ) (w : Whole Γ) : Prop :=
  ∃ G V, (g = fun φ => lift w (G φ) (V φ)) ∧ Good C w.1.1 w.1.2.2 G V
variable (C key part) in
/-- The two stages answer the call alike. -/
def Alike (z : Bytes ⊕ Inner Γ) (g : Moves Γ → Whole Γ) (w : Whole Γ) : Prop :=
  ∃ κ : Reply Γ z × Whole Γ → Moves Γ → Whole Γ, (∀ r ∈ (hostAt 11 C key part z w).support, Over C (κ r) r.2) ∧
    ∀ F : Reply Γ z × Whole Γ → ℝ≥0∞, mean (unif (Moves Γ)) (fun φ => mean (hostAt 10 C key part z (g φ)) F) =
      mean (hostAt 11 C key part z w) fun r => mean (unif (Moves Γ)) fun φ => F (r.1, κ r φ)

theorem alike_plain {z w} (e : ∀ φ v, hostAt 10 C key part z (lift w φ v) = (hostAt 11 C key part z w).map fun r => (r.1, lift r.2 φ v))
    (k : ∀ r ∈ (hostAt 11 C key part z w).support, Good C r.2.1.1 r.2.1.2.2 G V) :
    Alike C key part z (fun φ => lift w (G φ) (V φ)) w :=
  ⟨fun r φ => lift r.2 (G φ) (V φ), fun r hr => ⟨G, V, rfl, k r hr⟩, fun F => by simp only [e, mean_map]; exact mean_comm ..⟩

theorem alike_fold (u : l.Allows C s.tapes s.pick x) {A : Type} [AddCommGroup A] [Fintype A] (ι : A → x.Ans) (ρ : x.Ans → A)
    (hρ : ∀ v, ρ (ι v) = v) (a : Moves Γ → A) (e : A → Moves Γ) (W : Moves Γ → Vecs Γ)
    (ten : ∀ φ, stage C key part 10 l x (s.refold (G φ) (V φ) id) = pure (ι (a φ), s.refold (G φ) (W φ) id))
    (eleven : stage C key part 11 l x s = (fun v => (ι v, s)) <$> sample (unif A)) (he : ∀ φ d, a (φ + e d) = a φ + d)
    (good : ∀ v, Good C (⟨x, ι v⟩ :: l) s (fun φ => G (φ + e (v - a φ))) fun φ => W (φ + e (v - a φ))) :
    Alike C key part (.inr x) (fun φ => lift ((l, f, s), t) (G φ) (V φ)) ((l, f, s), t) := by
  have h11 : hostAt 11 C key part (.inr x) ((l, f, s), t) = (Common.unif A).map fun v => (ι v, (⟨x, ι v⟩ :: l, f, s), t) := by
    rw [hostAt_allowed u, eleven, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
  refine ⟨fun r φ => lift r.2 (G (φ + e (ρ r.1 - a φ))) (W (φ + e (ρ r.1 - a φ))), fun r hr => ?_, fun F => ?_⟩
  · rw [h11, PMF.mem_support_map_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    exact ⟨_, _, rfl, by simpa only [hρ] using good v⟩
  · rw [h11, mean_map]
    simp only [hρ]
    rw [← mean_shift a e he fun v φ => F (ι v, lift ((⟨x, ι v⟩ :: l, f, s), t) (G φ) (W φ))]
    refine congrArg _ (funext fun φ => ?_)
    rw [lift, mean_hostAt_allowed (s := s.refold (G φ) (V φ) id) u, ten, mean_lawWith_pure]; rfl

theorem alike_other (h : Good C l s G V) (u : l.Allows C s.tapes s.pick x) (n : ¬ Folds x) :
    Alike C key part (.inr x) (fun φ => lift ((l, f, s), t) (G φ) (V φ)) ((l, f, s), t) := by
  refine alike_plain (fun φ v => ?_) fun r hr => ?_
  · rw [lift, hostAt_allowed (s := s.refold φ v id) u, hostAt_allowed u, stage_ten C key part l n,
      stage_frame C key part l n s φ v id fun _ => rfl, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
  · rw [hostAt_allowed u, PMF.mem_support_map_iff] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    exact h.other u n (vals_kept n h.vals z hz)
theorem alike_refused (h : Good C l s G V) (u : ¬ l.Allows C s.tapes s.pick x) :
    Alike C key part (.inr x) (fun φ => lift ((l, f, s), t) (G φ) (V φ)) ((l, f, s), t) := by
  refine alike_plain (fun φ v => ?_) fun r hr => ?_
  · rw [lift, hostAt_refused (s := s.refold φ v id) u, hostAt_refused u, PMF.pure_map]; rfl
  · rw [hostAt_refused u, PMF.mem_support_pure_iff] at hr
    exact hr ▸ h
theorem alike_hash (h : Good C l s G V) (y : Bytes) :
    Alike C key part (.inl y) (fun φ => lift ((l, f, s), t) (G φ) (V φ)) ((l, f, s), t) := by
  refine alike_plain (fun φ v => ?_) fun r hr => ?_
  · rw [hostAt_hash, hostAt_hash, PMF.map_comp]; rfl
  · rw [hostAt_hash, PMF.mem_support_map_iff] at hr
    obtain ⟨z, -, rfl⟩ := hr
    exact h
end Pingo.Game.FoldHop
