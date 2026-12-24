import Gyre.Engine.Proof.CarryDefs
import Gyre.Engine.Proof.Sum
/-! # A win under one record carries to the middle game -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {Z Z' α β γ : Type} {V : Z → Type} {V' : Z' → Type}

theorem leaves_mono {P P' : α → Prop} (h : ∀ a, P a → P' a) {c : Prog Z V α} (hc : Leaves P c) : Leaves P' c := by
  induction c with
  | ret a => exact h a hc
  | draw l k ih => exact fun b => ih b (hc b)
  | ask x k ih => exact fun r => ih r (hc r)
/-- Each result of a program is one of its results. -/
theorem leaves_self (c : Prog Z V α) : Leaves (fun y => ¬ Leaves (· ≠ y) c) c := by
  induction c with
  | ret a => exact fun h => h rfl
  | draw l k ih => exact fun b => leaves_mono (fun _ h hl => h (hl b)) (ih b)
  | ask x k ih => exact fun r => leaves_mono (fun _ h hl => h (hl r)) (ih r)
theorem leaves_bind_all {P : β → Prop} (c : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) : Leaves P (c.bind f) := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_via {P : α → Prop} (f : (x : Z) → Prog Z' V' (V x)) {c : Prog Z V α} (hc : Leaves P c) : Leaves P (c.via f) := by
  induction c with
  | ret a => exact hc
  | draw l k ih => exact fun b => ih b (hc b)
  | ask x k ih => exact leaves_bind_all _ fun r => ih r (hc r)
theorem Twin.with_leaves {P P' : α → β → Prop} {Q : α → Prop} {t : Prog Z V α} {t' : Prog Z V β} (h : Twin P t t')
    (hQ : Leaves Q t) (hP : ∀ a b, Q a → P a b → P' a b) : Twin P' t t' := by
  induction h with
  | ret h => exact .ret (hP _ _ hQ h)
  | ask _ ih => exact .ask fun r => ih r (hQ r)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem hostReal_next (π : Record p) (ω₁ ω₂ : Coins p) (mv : Move p) (s : State p) :
    Leaves (fun y => Next Γ H E ω₁ s y.2.1) (hostReal (Γ := Γ) H E π ω₁ ω₂ mv (s, ())) :=
  leaves_via _ (leaves_mono (fun y h => ⟨mv, y.1, h⟩) (leaves_self _))
theorem shifted_law (π : Record p) (ω₁ ω₂ : Coins p) (z : Ask p) :
    (Ask.law z).map (shifted (Γ := Γ) H E π ω₁ ω₂ z) = Ask.law z := by
  rcases z with z | z
  · exact unif_map_equiv _
  · exact unif_map_equiv _
theorem carries (hT : ThetaExists) (hF : HopefulFormed) (hP : StepParts) (hR : StepRelease) (hO : StepOther) (hK : KeyIs) :
    Carries := by
  intro p Γ G H E 𝒜 g N π hp
  have hope : ∀ ω y, Reached Γ H E ω y.2.1 → Won Γ H E g N ω y ∧ record Γ H E g y.2.1 = π →
      Hopeful (Γ := Γ) H E g N π ω y.2.1 := fun ω y hy h =>
    ⟨hy, y.2.1, .refl, h.1.2.2.2.2.2, h.2, by rw [h.1.2.2.2.1]; rfl, h.1.2.2.2.2.1⟩
  by_cases hf : π.Formed (Γ := Γ) H E N
  swap
  · refine ⟨.refl _, fun x => le_trans (le_of_eq ?_) (Env.pr_nonneg _ _)⟩
    rw [closed_pr_map, (mean_ind_eq_zero _ _).2 fun y hy h => hf (hF p Γ G H E g N π _ _ hp (hope _ y (real_reached 𝒜 _ y hy) h))]
    rfl
  obtain ⟨Θ, hΘ⟩ := hT p Γ G H E N π hp hf
  refine ⟨Θ, fun x => ?_⟩
  have hL := hΘ x
  generalize (Θ x).1 = ω₁ at hL ⊢
  obtain ⟨ω₂, k, δ⟩ := x
  have e : Env.closed.law (real Γ H E 𝒜 ω₁) =
      Env.closed.law (aside Ask.law (𝒜.serve (hostReal (Γ := Γ) H E π ω₁ ω₂) (⟨[], [], [], [], []⟩, ()))) := by
    refine (law_aside_via _ (shifted (Γ := Γ) H E π ω₁ ω₂) (shifted_law π ω₁ ω₂) (fun
      | .inl e => e.elim
      | .inr z => shifted (Γ := Γ) H E π ω₁ ω₂ z <$> call (R := Two (fun _ : Empty => Unit) Ask.Reply) (.inr z))
      (fun _ => rfl) _).trans ?_
    rw [via_serve]
    rfl
  rw [closed_pr_map, e, ← closed_pr_map]
  refine oneSided _ _ _ _ _ _ _ Ask.law (hostReal (Γ := Γ) H E π ω₁ ω₂) (hostMiddle G H E g ω₂ k δ)
    (fun s s' => Reached Γ H E ω₁ s.1 ∧ Beside (Γ := Γ) H E g ω₁ ω₂ s.1 s'.1 s'.2)
    (fun s => ∃ s', Later Γ H E ω₁ s.1 s' ∧ ¬ Lucky Γ H E ω₁ s' ∧ record Γ H E g s' = π ∧ (s'.born[g]?).isSome ∧
      (s'.first.map (·.2.2)).sum ≤ N) _ _ ?_ ?_ ?_ 𝒜 _ _ ⟨.refl, ?_⟩
  · rintro mv ⟨s, ⟨⟩⟩ hs
    exact leaves_mono (fun y hy ⟨s', h1, h2⟩ => hs ⟨s', .head hy h1, h2⟩) (hostReal_next π ω₁ ω₂ mv s)
  · rintro mv ⟨s, ⟨⟩⟩ ⟨s', z⟩ hg ⟨hr, hb⟩
    have tw : Twin (fun y y' => Hopeful (Γ := Γ) H E g N π ω₁ y.2.1 → y.1 = y'.1 ∧
        Beside (Γ := Γ) H E g ω₁ ω₂ y.2.1 y'.2.1 y'.2.2)
        (hostReal (Γ := Γ) H E π ω₁ ω₂ mv (s, ())) (hostMiddle G H E g ω₂ k δ mv (s', z)) := by
      have a := fun h => hP p Γ G H E g N π ω₁ ω₂ k δ hp hL mv h s s' z ⟨hr, hg⟩ hb
      have b := fun h => hR p Γ G H E g N π ω₁ ω₂ k δ hp hL mv h s s' z ⟨hr, hg⟩ hb
      have c := fun h => hO p Γ G H E g N π ω₁ ω₂ k δ hp hL mv h s s' z ⟨hr, hg⟩ hb
      by_contra hn
      exact hn (c fun h => h.elim (fun h => hn (a (.inl h))) fun h => h.elim (fun h => hn (a (.inr h))) fun h => hn (b h))
    refine tw.with_leaves (hostReal_next π ω₁ ω₂ mv s) fun a b hn hab ha => ?_
    have := hab ⟨hr.tail hn, ha⟩
    exact ⟨this.1, hr.tail hn, this.2⟩
  · rintro b ⟨s, ⟨⟩⟩ h
    refine ⟨⟨s, .refl, h.1.2.2.2.2.2, h.2, by rw [h.1.2.2.2.1]; rfl, h.1.2.2.2.2.1⟩, ?_⟩
    rintro ⟨s', z⟩ ⟨hr, hb⟩
    obtain ⟨i, hi⟩ := h.1.2.1
    obtain ⟨e1, e2, -⟩ := hK p Γ G H E g N π ω₁ ω₂ k δ s i b.1 hp hL (hope ω₁ (b, s, ()) hr h) hi h.1.2.2.2.1
    refine ⟨⟨?_, fun hm => h.1.2.2.1 (hb.log _ hm _ h.1.2.2.2.1 ⟨i, hi⟩)⟩, ?_⟩
    · have := h.1.1
      rwa [e1, e2] at this
    · have hs : s' = _ := hb.state
      subst hs
      exact h.2
  · exact ⟨rfl, ⟨rfl, rfl⟩, fun _ => ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, _, _, _, _, h, _⟩ => absurd h List.not_mem_nil⟩,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
end Gyre.Engine
