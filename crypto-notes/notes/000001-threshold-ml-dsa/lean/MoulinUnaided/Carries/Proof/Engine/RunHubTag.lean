import Moulin.Proof.Engine.RunHubTag
import MoulinUnaided.Carries.Proof.Engine.RunInv
import MoulinUnaided.Carries.Proof.Engine.RunInvGrow
open Common
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {i : ℕ}
  {s : Crs G} {μ : Mode F} {φ : Payoff U α}
theorem MovesC.tag_kept {x : Move F} {w w' : World G} {b : Run G} {e : Echo} (hm : MovesC ρ s μ x w w') (hx : ¬ x.Touches i)
    (hcode : ∀ c ≠ i, ∀ D j x m k, Next (μ.code c D j x).run (.inr (m, k)) → m.echo = none)
    (hs : w.Sane ρ) (hb : w.runs[i]? = some b) (hl : b.Leads) (he : e ≠ .final) :
    w'.tag e b.dg b.party = w.tag e b.dg b.party := by
  have hs' := hs.movesC hm
  have hb' := hm.other hx hb
  have hi : i < w.runs.length := (List.getElem?_eq_some_iff.1 hb).1
  have hold : b.party ∈ b.dg.1.old := (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 (List.mem_of_mem_head? hl))).1
  cases hm with
  | stay => rfl
  | refuse => rfl
  | audit => rfl
  | pass => rfl
  | four _ _ _ h => simp only [World.tag, h.frame.2.1]
  | @start _ j t x y _ _ hn =>
    obtain ⟨a', τs, h, -, -, hτ⟩ := after_parts (μ := μ) (w.push (.fresh j t x)) w.runs.length (.fresh j t x) y
    rw [h]
    refine tag_append (w := w.push _) hold fun τ hm ⟨h1, h2, h3⟩ => ?_
    obtain ⟨h4, h5, h6 | ⟨m, k, rfl, h6⟩⟩ := hτ τ hm
    · exact he (h2 ▸ h6)
    · have hj : j = b.party := h4.symm.trans h1
      have ht : t = b.dg.1 := congrArg Prod.fst (h5.symm.trans h3)
      rw [Mode.stepsC, if_pos (by rw [hj, ht]; exact hl)] at hn
      rw [hcode _ hi.ne' _ _ _ _ _ hn] at h6; cases h6
  | @reply _ c a e' k r held off g w1 y ha hw _ h4 _ =>
    have h1 : w1.runs = w.runs ∧ w1.tags = w.tags := by
      split at h4
      · exact ⟨h4.frame.1, h4.frame.2.1⟩
      · exact h4.2 ▸ ⟨rfl, rfl⟩
    obtain ⟨a', τs, h, h5, h6, hτ⟩ := after_parts (μ := μ) w1 c (w1.heard μ a e' r off) y
    rw [h] at hs' hb' ⊢
    refine (tag_append (w := w1) hold fun τ hm ⟨h7, _, h9⟩ => hx ?_).trans (by simp only [World.tag, h1.2])
    have hc : c < w1.runs.length := h1.1 ▸ (List.getElem?_eq_some_iff.1 ha).1
    have hd : a'.dg = b.dg := h6.trans ((hτ τ hm).2.1.symm.trans h9)
    obtain ⟨r', hr'⟩ : ∃ r', a'.dg.2.getLast? = some r' := ⟨_, by rw [h6]; exact List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    exact hs'.unique (a := a') (by simp [hc]) hb' (h5.trans ((hτ τ hm).1.symm.trans h7)) hr' (hd ▸ hr')
theorem earns_deadC (hφ0 : ∀ f (w : World G) u, w.Sane ρ → (∀ a ∈ w.runs[i]?, a.Leads → a.kept = none) → φ f w u = 0)
    {w : World G} {a : Run G} (hs : w.Sane ρ) (ha : w.runs[i]? = some a) (hw : a.wait = none) (hk : a.kept = none)
    (A : Att F α) (u) : earnsC H U ρ s μ φ A w u = 0 := by
  refine le_antisymm (earns_leC (I := fun w => w.Sane ρ ∧ w.runs[i]? = some a) (fun x w w' h hm => ⟨h.1.movesC hm, ?_⟩)
    (fun f w u h => (hφ0 f w u h.1 fun b hb _ => ?_).le) A ⟨hs, ha⟩ u) zero_le
  · obtain ⟨b, hb, hl⟩ := hm.grows.runs i a h.2
    rw [hb, hl.done hw]
  · cases h.2.symm.trans hb; exact hk
end Moulin.Engine
