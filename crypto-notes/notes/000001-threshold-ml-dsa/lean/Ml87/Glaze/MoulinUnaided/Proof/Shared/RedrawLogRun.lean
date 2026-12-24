import Ml87.Glaze.Moulin.Proof.Engine.RedrawLogRun
import Ml87.Glaze.Moulin.Proof.Engine.RedrawObey
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawDefs
-- A copy of `MoulinUnaided.Proof.Shared.RedrawLogRun`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u : Secrets}
  {w : World G}
theorem obeys_steps (hρ : ρ.Ok) {b : Bool} {j : Party G} {t : Moulin.Engine.Task G} (hs : w.Starts ρ j t) (x : FirstDraws G) :
    Obeys (Sends t j) (Holds (scene ρ (S t) t) j (looseOf i u w.runs.length (Run.fresh j t x))
      (freshOf i u w.runs.length (Run.fresh j t x))) [] ((mode (F := F) ρ S π i u b).steps ρ (S t) w.runs.length j t x).run := by
  obtain ⟨ht, hj, -, -⟩ := hs
  replace ht := hρ t ht
  unfold Mode.steps
  split
  · rename_i hh
    have hold : j ∈ t.old := (mem_sdiff.1 (mem_of_head hh)).1
    have hl : (Run.fresh j t x).Leads := hh
    by_cases hc : w.runs.length = i
    · have e1 : looseOf i u w.runs.length (Run.fresh j t x) = u.2 := if_pos ⟨hc, hl⟩
      have e2 : freshOf i u w.runs.length (Run.fresh j t x) = some u.1 := if_pos ⟨hc, hl⟩
      rw [e1, e2]
      have : (mode (F := F) ρ S π i u b).code w.runs.length = veil u := by simp [hybrid, Option.filter, hc]
      rw [this]; exact obeys_veil ht hold x
    · have e1 : looseOf i u w.runs.length (Run.fresh j t x) = x.loose := if_neg fun h => hc h.1
      have e2 : freshOf i u w.runs.length (Run.fresh j t x) = none := if_neg fun h => hc h.1
      rw [e1, e2]
      have : (mode (F := F) ρ S π i u b).code w.runs.length = fun D => D.party := by simp [hybrid, Option.filter, hc]
      rw [this]; exact obeys_member ht hold x
  · rename_i hh
    have hl : ¬ (Run.fresh j t x).Leads := hh
    have e1 : looseOf i u w.runs.length (Run.fresh j t x) = x.loose := if_neg fun h => hl h.2
    have e2 : freshOf i u w.runs.length (Run.fresh j t x) = none := if_neg fun h => hl h.2
    rw [e1, e2]
    split
    · rename_i hold; exact obeys_member ht hold x
    · rename_i hold
      have hnew : j ∈ t.new := by
        rcases mem_union.1 (mem_sdiff.1 hj).1 with h | h
        · exact absurd h hold
        · exact h
      exact obeys_newcomer (mem_sdiff.2 ⟨hnew, hold⟩) x.loose
theorem logged_start (hρ : ρ.Ok) {b : Bool} {j : Party G} {t : Moulin.Engine.Task G} {x : FirstDraws G} {y : Halt G (Option (Kept G))} {w₂ : World G}
    (hs : w.Starts ρ j t) (hy : Next ((mode (F := F) ρ S π i u b).steps ρ (S t) w.runs.length j t x).run y)
    (h₂ : w₂ = ((w.push (.fresh j t x)).after (mode (F := F) ρ S π i u b) w.runs.length (.fresh j t x) y).2) :
    Logged ρ (S t) i u w₂ w.runs.length (runAfter (mode (F := F) ρ S π i u b) (.fresh j t x) y) [] := by
  have hob := (obeys_steps (S := S) (π := π) (b := b) (F := F) hρ hs x).next hy
  rcases y with (_ | κ) | ⟨m, k⟩
  · exact ⟨rfl, (fun _ _ _ h => by simp at h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  · simp only [runAfter]
    split
    · exact ⟨rfl, (fun _ _ _ h => by simp at h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · rename_i hst
      refine ⟨rfl, (fun _ _ _ h => by simp at h), (fun _ _ h => by cases h), hob, ?_⟩
      intro hlead κ' hκ'
      cases hκ'
      by_contra hs'
      exact hst ⟨hlead, hs'⟩
  · obtain ⟨hS, hK⟩ := hob
    refine ⟨rfl, (fun _ _ _ h => by simp at h), ?_, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    intro e' k' hw'
    rw [show (runAfter (mode (F := F) ρ S π i u b) (.fresh j t x) (.inr (m, k))).wait = some (m.echo, k) from rfl] at hw'
    cases hw'
    refine ⟨m, rfl, ⟨hS, fun _ => rfl, fun e he _ => ?_⟩, hK⟩
    rw [hS.1 rfl] at he; cases he

theorem logged_reply {b : Bool} {c : ℕ} {a : Run G} {hs : Hist G} {e k r held off g w₁ w₂}
    {y : Halt G (Option (Kept G))} (hl : Logged ρ (S a.dg.1) i u w c a hs) (hk : a.kept = none) (hw : a.wait = some (e, k))
    (hf : if e = some .four then w.Fourth a.dg g w₁ else g = 0 ∧ w₁ = w)
    (hy : Next (k (w₁.got (mode (F := F) ρ S π i u b) a e r held off g)).run y)
    (h₂ : w₂ = (w₁.after (mode (F := F) ρ S π i u b) c (w₁.heard (mode (F := F) ρ S π i u b) a e r off) y).2)
    (ht : ∀ e d j τ, d.2 ≠ [] → w.tag e d j = some τ → w₂.tag e d j = some τ)
    (hf₂ : ∀ d g, w.fours.lookup d = some g → w₂.fours.lookup d = some g) :
    ∃ hs', Logged ρ (S a.dg.1) i u w₂ c
      (runAfter (mode (F := F) ρ S π i u b) (w₁.heard (mode (F := F) ρ S π i u b) a e r off) y) hs' := by
  set μ := mode (F := F) ρ S π i u b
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
  have hT : ∀ hs₀ o, Holds (scene ρ (S a.dg.1) a.dg.1) a.party (looseOf i u c a) (freshOf i u c a) hs₀ o →
      Holds (scene ρ (S a.dg.1) hd.dg.1) hd.party (looseOf i u c hd) (freshOf i u c hd) hs₀ o := fun _ _ h => h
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
end MoulinUnaided.Engine.Shared.Redraw
