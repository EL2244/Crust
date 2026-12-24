import Gyre.Adaptive.Proof.Carry
import Gyre.Adaptive.Proof.Step
/-! # From single records to the whole game -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g N : ℕ}

abbrev startN (ω : Coins p) (e : PadIn p → Fq) : Noted p Unit := (((⟨[], [], [], [], []⟩, ⟨∅, ω, e⟩), ()), [])
theorem run_start (ω : Coins p) (e) : Run Γ H E g ω e (startN ω e) := ⟨rfl, List.nodup_nil, Nat.zero_le _, .refl⟩
theorem run_end (𝒜 : Adversary p) (ω : Coins p) (e) :
    ∀ y ∈ (Env.closed.law (aside Ask.law (𝒜.serve (hostN Γ H E g) (startN ω e)))).support, Run Γ H E g ω e y.2 := by
  intro y hy
  rw [law_aside, PMF.mem_support_map_iff] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact lawWith_serve_inv (Inv := fun (y : Noted p Unit) _ => Run Γ H E g ω e y) (fun x y t hs r hr =>
    (hs.next ⟨x, r.1.1, fun hl => lawWith_leaves hl t r hr rfl⟩).1) 𝒜 (run_start ω e) r hr
/-- One record and one list of falls. -/
theorem carries_one (G : Γ.Good) (𝒜 : Adversary p) (hp : p.Ok) (h0 : p.C = ∅) (π : Record p) (Λ : List (Fall p)) :
    ∃ Θ : Coins p × KeyDraw × (Fin N → G.Draw) ≃ Coins p × KeyDraw × (Fin N → G.Draw), ∀ x,
      Env.closed.Pr ((fun y => Won Γ H E g N (Θ x).1 y.1 y.2.1.1.1 y.2.1.1.2.fallen ∧ (record Γ H E g y.2.1.1.1, y.2.2) = (π, Λ)) <$>
        aside Ask.law (𝒜.serve (hostN Γ H E g) (startN (Θ x).1 0))) ≤
      Env.closed.Pr ((fun y => Forged H E x.2.1 y.1 y.2.1.2 ∧ (record Γ H E g y.2.1.1.1, y.2.2) = (π, Λ)) <$>
        aside Ask.law (𝒜.serve (noting g (fun _ z => target x.2.1.2.2 (image (E x.2.1.2.2) x.2.1.key) z.1.1) (hostMiddle G H E g x.2.1 x.2.2))
          (((⟨[], [], [], [], []⟩, ⟨∅, x.1, 0⟩), ([], 0), 0, []), []))) := by
  have ends : ∀ ω (b : Name p × Bytes × Sig) (y : Noted p Unit), Won Γ H E g N ω b y.1.1.1 y.1.1.2.fallen ∧
      (record Γ H E g y.1.1.1, y.2) = (π, Λ) → Ends Γ H E g N π Λ ω y := fun ω b y h =>
    ⟨h.1.2.2.2.2.2, (Prod.mk.inj h.2).1, (Prod.mk.inj h.2).2, by rw [h.1.2.2.2.1]; rfl, h.1.2.2.2.2.1⟩
  by_cases hf : Bound (fell Λ) ∧ Formed Γ H E (fell Λ) π N
  swap
  · refine ⟨.refl _, fun x => le_trans (le_of_eq ?_) (Env.pr_nonneg _ _)⟩
    rw [closed_pr_map, (mean_ind_eq_zero _ _).2 fun y hy h => hf ?_]
    · rfl
    have R := run_end 𝒜 _ _ y hy
    have e := ends _ _ _ h
    have b : Bound (fell Λ) := ⟨hp, h0, e.2.2.1 ▸ R.card⟩
    exact ⟨b, hopefulFormed p Γ G H E g N _ π _ _ b (R.ahead G b .refl e).hopeful⟩
  obtain ⟨hb, hf⟩ := hf
  obtain ⟨Θ, hΘ⟩ := thetaExists p Γ G H E N _ π hb hf
  refine ⟨((Equiv.ofBijective _ (walk_bijective (H := H) (E := E) (g := g) G Λ)).prodCongr (.refl _)).trans Θ, fun x => ?_⟩
  obtain ⟨ω₀, k, δ⟩ := x
  have L : Linked G H E (fell Λ) π (Θ ((innerAt Γ H E g ω₀ Λ).coins, k, δ)).1 (innerAt Γ H E g ω₀ Λ).coins k δ := hΘ _
  show Env.closed.Pr ((fun y => Won Γ H E g N (Θ ((innerAt Γ H E g ω₀ Λ).coins, k, δ)).1 y.1 y.2.1.1.1 y.2.1.1.2.fallen ∧ _) <$>
    aside Ask.law (𝒜.serve _ (startN (Θ ((innerAt Γ H E g ω₀ Λ).coins, k, δ)).1 0))) ≤ _
  generalize (Θ ((innerAt Γ H E g ω₀ Λ).coins, k, δ)).1 = ω₁ at L ⊢
  set sh := fun x => last Γ H E (fell Λ) π ω₁ (innerAt Γ H E g ω₀ Λ).coins x + (innerAt Γ H E g ω₀ Λ).extra x
  have e := law_raise (Γ := Γ) (H := H) (E := E) (g := g) sh 𝒜 (startN ω₁ 0)
  rw [show raise sh (startN ω₁ 0) = startN ω₁ sh by simp [raise]] at e
  refine le_trans (le_of_eq ?_) (oneSided _ _ _ _ _ _ _ Ask.law (hostN Γ H E g) _ (Rel Γ H E g ω₀ ω₁ sh)
    (fun y => ∃ b, Relation.ReflTransGen (NextN Γ H E g) y b ∧ Ends Γ H E g N π Λ ω₁ b)
    (fun y => Won Γ H E g N ω₁ y.1 y.2.1.1.1 y.2.1.1.2.fallen ∧ (record Γ H E g y.2.1.1.1, y.2.2) = (π, Λ)) _ ?_
    (fun mv y y' a b => step_twin G hb L stepOld mv y y' a b) ?_ 𝒜 (startN ω₁ sh) _ ⟨run_start _ _, rfl, rfl, ?_⟩)
  · rw [closed_pr_map, closed_pr_map, ← e, mean_map]; rfl
  · exact fun mv y hy => leaves_mono (fun a ha ⟨b, h1, h2⟩ => hy ⟨b, .head ⟨mv, a.1, ha⟩ h1, h2⟩) (leaves_self _)
  · intro b y h
    refine ⟨⟨y, .refl, ends _ _ _ h⟩, fun y' ⟨R, _, e2, B⟩ => ?_⟩
    obtain ⟨i, hi⟩ := h.1.2.1
    obtain ⟨e3, e4, -⟩ := keyIs p Γ G H E g N _ π ω₁ _ k δ _ i b.1 hb L (R.ahead G hb .refl (ends _ _ _ h)).hopeful hi h.1.2.2.2.1
    refine ⟨⟨?_, fun hm => h.1.2.2.1 ?_⟩, ?_⟩
    · have := h.1.1
      rwa [e3, e4] at this
    · obtain ⟨w, c, M, V, a⟩ := B.log _ hm _ h.1.2.2.2.1 ⟨i, hi⟩
      rw [h0, card_empty, zero_add] at a
      exact ⟨w, c, M, V, a.trans (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, R.reached.listed _ _ _ (mem_filter.1 hj).2, .inr (mem_filter.1 hj).2⟩)⟩
    · rw [← h.2, e2, B.state]; rfl
  · exact ⟨rfl, ⟨rfl, rfl⟩, fun _ => by simp, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
theorem carries : Carries := by
  intro p Γ G H E 𝒜 g N hp h0
  let _ := G.fin; let _ := G.inh
  rw [middleWins, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
  let R (ω : Coins p) := Env.closed.law (aside Ask.law (𝒜.serve (hostN Γ H E g) (startN ω 0)))
  let M (x : Coins p × KeyDraw × (Fin N → G.Draw)) := Env.closed.law (aside Ask.law (𝒜.serve
    (noting g (fun _ z => target x.2.1.2.2 (image (E x.2.1.2.2) x.2.1.key) z.1.1) (hostMiddle G H E g x.2.1 x.2.2))
      (((⟨[], [], [], [], []⟩, ⟨∅, x.1, 0⟩), ([], 0), 0, []), [])))
  have h1 : (mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y =>
      Common.ind (Won Γ H E g N ω y.1 y.2.1.1 y.2.1.2.fallen)) = mean (unif (Coins p × KeyDraw × (Fin N → G.Draw))) fun x =>
        mean (R x.1) fun y => Common.ind (Won Γ H E g N x.1 y.1 y.2.1.1.1 y.2.1.1.2.fallen) := by
    rw [mean_unif_prod]; simp only [mean_const]
    exact mean_congr _ fun ω _ => by rw [real, law_noting (g := g) fun u _ => values Γ H E u.coins, mean_map]
  have h2 : ∀ x : Coins p × KeyDraw × (Fin N → G.Draw), mean (Env.closed.law (do
      let y ← middle G H E g N 𝒜 x.1 x.2.1 x.2.2
      pure (Forged H E x.2.1 y.1 y.2.2))) Common.ind = mean (M x) fun y => Common.ind (Forged H E x.2.1 y.1 y.2.1.2) := fun x => by
    rw [closed_law_bind, mean_bind, middle, law_noting (g := g) fun _ z => target x.2.1.2.2 (image (E x.2.1.2.2) x.2.1.key) z.1.1, mean_map]
    exact mean_congr _ fun y _ => (congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans (mean_pure _ _)
  rw [h1, mean_congr _ fun x _ => (h2 x).trans (mean_split (M x) _ fun y => (record Γ H E g y.2.1.1.1, y.2.2)),
    mean_congr _ fun (x : Coins p × KeyDraw × (Fin N → G.Draw)) _ => mean_split (R x.1)
      (fun y => Won Γ H E g N x.1 y.1 y.2.1.1.1 y.2.1.1.2.fallen) fun y => (record Γ H E g y.2.1.1.1, y.2.2), mean_tsum, mean_tsum]
  refine ENNReal.tsum_le_tsum fun ⟨π, Λ⟩ => ?_
  obtain ⟨Θ, hΘ⟩ := carries_one (H := H) (E := E) (g := g) (N := N) G 𝒜 hp h0 π Λ
  rw [← mean_unif_equiv Θ]
  refine mean_mono _ fun x _ => ?_
  have := hΘ x
  rw [closed_pr_map, closed_pr_map] at this
  exact (ENNReal.toReal_le_toReal (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)).1 this
end Gyre.Adaptive
