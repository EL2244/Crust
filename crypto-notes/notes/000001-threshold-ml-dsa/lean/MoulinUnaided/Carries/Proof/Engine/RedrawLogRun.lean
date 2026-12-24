import Moulin.Proof.Engine.RedrawLogRun
import MoulinUnaided.Carries.Proof.Engine.RedrawDefs
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {i : ℕ} {u : Secrets} {w w' : World G}
  {μ : Mode F}

variable {π : Trapdoor G}
theorem logged_replyC {b : Bool} {c : ℕ} {a : Run G} {hs : Hist G} {e k r held off g w₁ w₂}
    {y : Halt G (Option (Kept G))} (hl : Logged ρ s i u w c a hs) (hk : a.kept = none) (hw : a.wait = some (e, k))
    (hf : if e = some .four then w.Fourth a.dg g w₁ else g = 0 ∧ w₁ = w)
    (hy : Next (k (w₁.got (modeC (F := F) ρ s π i u b) a e r held off g)).run y)
    (h₂ : w₂ = (w₁.after (modeC (F := F) ρ s π i u b) c (w₁.heard (modeC (F := F) ρ s π i u b) a e r off) y).2)
    (ht : ∀ e d j τ, d.2 ≠ [] → w.tag e d j = some τ → w₂.tag e d j = some τ)
    (hf₂ : ∀ d g, w.fours.lookup d = some g → w₂.fours.lookup d = some g) :
    ∃ hs', Logged ρ s i u w₂ c (runAfter (modeC (F := F) ρ s π i u b) (w₁.heard (modeC (F := F) ρ s π i u b) a e r off) y) hs' := by
  set μ := modeC (F := F) ρ s π i u b
  set hd := w₁.heard μ a e r off with hhd
  set got := w₁.got μ a e r held off g with hgot
  obtain ⟨m, rfl, hpm, hob⟩ := hl.wait e k hw
  have hlen := hl.length
  have hob' := (hob got).next hy
  have hfour : m.echo = some .four → w₂.fours.lookup a.dg.near = some g := fun h4 => by
    rw [if_pos h4] at hf; rw [h₂, after_fours]; exact fourth_self hf
  have hpast : ∀ a₂ : Run G, a₂.party = a.party → a₂.dg = hd.dg → a₂.first = a.first → a₂.rest = hd.rest →
      a₂.given = hd.given → ∀ n m₀ r₀, (hs ++ [(m, got)])[n]? = some (m₀, r₀) →
      Posted w₂ a₂ ((hs ++ [(m, got)]).take n) m₀ ∧ (∃ y ∈ a₂.dg.2.reverse[n]?, r₀.body = y.body) ∧ r₀.rest = a₂.rest ∧
        (m₀.echo = some .one → r₀.given = a₂.given) ∧ (m₀.echo = some .four → w₂.fours.lookup (upto a₂.dg n).near = some r₀.g) := by
    intro a₂ hseat hdg hfirst hrest hgiven n m₀ r₀ hn
    have hdg' : a₂.dg = (a.dg.1, r :: a.dg.2) := hdg
    rw [List.getElem?_append] at hn
    split at hn
    · rename_i hn'
      obtain ⟨h1, h2, h3, h4, h5⟩ := hl.past n m₀ r₀ hn
      have hne : a.dg.2 ≠ [] := by intro h0; rw [h0] at hlen; simp [hlen] at hn'
      rw [List.take_append_of_le_length hn'.le]
      refine ⟨(h1.mono (by rw [List.length_take]; omega) ht).grow (by rw [List.length_take]; omega) hseat hdg'
          fun _ => hfirst, ?_, ?_, ?_, ?_⟩
      · rw [hdg', List.reverse_cons, List.getElem?_append_left (by simp; omega)]; exact h2
      · rw [h3, hrest, hhd]; simp [World.heard, hne]
      · intro h1'
        have hn1 : n = 1 := by
          have := (h1.1.2.1).1 h1'; rwa [List.length_take, min_eq_left hn'.le] at this
        have hne1 : m.echo ≠ some .one := fun h' => by have := (hpm.1.2.1).1 h'; omega
        rw [h4 h1', hgiven, hhd]; simp [World.heard, hne1]
      · intro h4'; rw [hdg', upto_cons _ _ (by omega)]; exact hf₂ _ _ (h5 h4')
    · rename_i hn'
      have hn2 : n = hs.length := by
        have := (List.getElem?_eq_some_iff.1 hn).1; simp at this; omega
      subst hn2; simp at hn; obtain ⟨rfl, rfl⟩ := hn
      rw [List.take_left]
      refine ⟨(hpm.mono hlen.le ht).grow hlen.le hseat hdg' fun _ => hfirst, ?_, hrest.symm, fun _ => hgiven.symm, ?_⟩
      · rw [hdg', List.reverse_cons, hlen]; exact ⟨r, by simp, rfl⟩
      · intro h4'; rw [hdg', upto_cons a.dg r hlen.le, hlen, upto_self]; exact hfour h4'
  have hT : ∀ hs₀ o, Holds (scene ρ s a.dg.1) a.party (looseOf i u c a) (freshOf i u c a) hs₀ o →
      Holds (scene ρ s hd.dg.1) hd.party (looseOf i u c hd) (freshOf i u c hd) hs₀ o := fun _ _ h => h
  rcases y with (_ | κ) | ⟨m', k'⟩
  · refine ⟨hs ++ [(m, got)], ⟨by simp [hlen]; rfl, hpast _ rfl rfl rfl rfl rfl, (fun _ _ h => by cases h), ?_, ?_⟩⟩
    · show Holds _ _ _ _ _ a.kept; rw [hk]; intro κ h; cases h
    · intro _ κ h; change κ ∈ a.kept at h; rw [hk] at h; cases h
  · simp only [runAfter]
    split
    · refine ⟨hs ++ [(m, got)], ⟨by simp [hlen]; rfl, hpast _ rfl rfl rfl rfl rfl, (fun _ _ h => by cases h), ?_, ?_⟩⟩
      · show Holds _ _ _ _ _ a.kept; rw [hk]; intro κ h; cases h
      · intro _ κ h; change κ ∈ a.kept at h; rw [hk] at h; cases h
    · rename_i hst
      refine ⟨hs ++ [(m, got)], ⟨by simp [hlen]; rfl, hpast _ rfl rfl rfl rfl rfl, (fun _ _ h => by cases h), hT _ _ hob', ?_⟩⟩
      intro hlead κ' hκ'
      cases hκ'
      by_contra hs'
      exact hst ⟨hlead, hs'⟩
  · obtain ⟨hS, hK⟩ := hob'
    have hne : hd.dg.2 ≠ [] := List.cons_ne_nil _ _
    refine ⟨hs ++ [(m, got)], ⟨by simp [hlen]; rfl, hpast _ rfl rfl ((runAfter_same _ _).2.2.2.2.2 hne) rfl rfl, ?_, ?_, ?_⟩⟩
    · rintro e' k'' hw'
      rw [show (runAfter μ hd (.inr (m', k'))).wait = some (m'.echo, k') from rfl] at hw'
      cases hw'
      refine ⟨m', rfl, ⟨hS, fun h0 => by simp at h0, fun e'' he'' hj => ?_⟩, fun r' => hK r'⟩
      · have hl' : (hs ++ [(m, got)]).length = hd.dg.2.length := by simp [hlen]; rfl
        rw [hl', show (runAfter μ hd (.inr (m', k'))).dg = hd.dg from rfl,
          show (runAfter μ hd (.inr (m', k'))).party = hd.party from rfl, upto_self, h₂]
        exact tag_after_self _ _ _ _ _ he'' hj
    · show Holds _ _ _ _ _ a.kept; rw [hk]; intro κ h; cases h
    · intro _ κ h; change κ ∈ a.kept at h; rw [hk] at h; cases h
end Moulin.Engine.Redraw
