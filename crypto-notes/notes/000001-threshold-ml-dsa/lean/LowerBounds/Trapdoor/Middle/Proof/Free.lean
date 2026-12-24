import LowerBounds.Trapdoor.Middle.Proof.Base
/-! # Part (a): sound layers with a free forgery -/
noncomputable section
namespace LowerBounds.Trapdoor.Middle
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {X Salt : Type} {V : Arg X} (ρ : Room Γ X V.Pf Salt)

/-- The changed argument is sound up to a forgery from the public key alone. -/
theorem changed_sound (L : X → Prop) (B : (V.changed ρ).Par → PMF (X × V.Pf)) :
    (V.changed ρ).snd L B ≤ V.snd L (againstOld ρ B) + Γ.nma Env.closed (againstKey ρ B) := by
  rw [snd_eq, snd_eq]
  refine le_of_le_of_eq (toReal_le_add ?_ (ex_le_one _ fun _ => ex_le_one _ fun _ => ind_le_one _)
    (ex_le_one _ fun _ => ex_le_one _ fun _ => PMF.coe_le_one _ _))
    (congrArg _ (nma_sample fun pk => V.gen.bind fun p => (B (p, pk)).map ρ.spell).symm)
  rw [ex_changed]
  simp only [againstOld, ex_bind, ex_map]
  rw [ex_swap (distr Γ.keygen), ← ex_add]
  refine ex_mono _ fun p => ?_
  rw [← ex_add]; refine ex_mono _ fun k => ?_
  rw [← ex_add]; refine ex_mono _ fun t => ?_
  by_cases h : (V.changed ρ).accepts (p, k.1) t.1 t.2 ∧ ¬ L t.1
  · rcases h.1 with h1 | h1
    · rw [ind_true h, ind_true ⟨h1, h.2⟩]; exact le_self_add
    · rw [ind_true h]; exact le_add_left (le_of_eq (Eq.symm h1))
  · rw [ind_false h]; exact zero_le

/-- Over honest parameters every statement has an accepted proof. -/
theorem exists_proof [Nonempty Salt] {η : ℝ} (hs : Signs Γ η) (hη : η < 1) {p : V.Par × Γ.PK}
    (hp : p ∈ (V.changed ρ).gen.support) (x : X) : ∃ π, (V.changed ρ).accepts p x π := by
  obtain ⟨k, hk, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (changed_support hp)
  obtain ⟨r⟩ := ‹Nonempty Salt›
  by_contra hn
  have h1 : distr (Γ.sign k.2 (ρ.enc (x, r))) none = 1 := by
    rw [PMF.apply_eq_one_iff]
    refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun o ho => ?_⟩
    cases o with
    | none => rfl
    | some σ => exact absurd ⟨_, accepts_join ρ hs (pk := p.2) (sk := k.2) (e ▸ hk) p.1 x r ho⟩ hn
  have := (hs k hk (ρ.enc (x, r))).1
  rw [h1] at this; simp only [ENNReal.toReal_one] at this; linarith

theorem free_claim : FreeClaim := by
  intro Γ X P M Salt _ V ρ Arith S sum η δ hs hη hmid hrel ht hδ
  refine ⟨changed_sound ρ, fun p pp x π s h => (hrel p pp x π s).1 h, fun z x hz h => ?_, ?_⟩
  · obtain ⟨π, hπ⟩ := exists_proof ρ hs hη hz x
    exact ⟨x, π, hπ, (hrel _ _ _ _ _).2 h⟩
  · refine forges_ge S _ hδ fun p₁ h₁ p₂ _ o ho r hr => ?_
    obtain ⟨π, hπ⟩ := exists_proof ρ hs hη h₁ (S.invent r.1)
    refine le_of_le_of_eq ?_ (congrArg (· + ENNReal.ofReal δ) (acc_draw S p₁ p₂ r.1 (sum r.1 (S.invent r.1))
      (fun s => S.send p₁ p₂ r.1 (some (s, S.invent r.1))) r.2).symm)
    rw [← ex_const (sum r.1 (S.invent r.1)) 1, ← ex_const (sum r.1 (S.invent r.1)) (ENNReal.ofReal δ), ← ex_add]
    refine ex_le_on _ fun s hs' => one_le_of_toReal (PMF.coe_le_one _ _) ?_
    rw [← hmid p₁ r.1 _ π] at hs'
    exact ht p₁ p₂ o ho r hr π s _ hπ hs' ((hrel _ _ _ _ _).1 (S.mid_rel _ _ _ _ s hs'))

theorem many_claim : ManyClaim := by
  intro Γ X P M Salt _ V ρ Arith η hs hη p hp pp s
  refine ⟨fun ⟨cs, _, h⟩ => ⟨_, h⟩, fun ⟨xs, h⟩ => ?_⟩
  choose π hπ using exists_proof ρ hs hη hp
  refine ⟨xs.map fun x => (x, π x), fun c hc => ?_, by simpa [List.map_map, Function.comp_def] using h⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
  exact hπ x

end LowerBounds.Trapdoor.Middle
