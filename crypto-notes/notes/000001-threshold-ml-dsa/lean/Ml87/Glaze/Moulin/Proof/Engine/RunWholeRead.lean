import Ml87.Glaze.Moulin.Proof.Engine.RunInv
import Ml87.Glaze.Moulin.Proof.Engine.RunShape
-- A copy of `Moulin.Proof.Engine.RunWholeRead`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {μ : Mode F} {π : Trapdoor G} {w : World G}
  {R : Prop}

def Run.ids (b : Run G) : Party G × Task G × (Field G → O) × FirstDraws G := (b.party, b.dg.1, b.first, b.x)
theorem read_eq {w' : World G} {a a' : Run G} {r : Common G} (hg : w.Grows w')
    (hn : ∀ j i, r.nonces j = .inl i → i < w.runs.length) (hs : a'.party = a.party) (ht : a'.dg.1 = a.dg.1) :
    w'.read π a' r = w.read π a r := by
  have hF : ∀ i, ((r.nonces i).getLeft?.bind (w'.runs[·]?)).map Run.ids = ((r.nonces i).getLeft?.bind (w.runs[·]?)).map Run.ids := by
    intro i
    cases hi : r.nonces i with
    | inr _ => rfl
    | inl c =>
      obtain ⟨b, hb⟩ : ∃ b, w.runs[c]? = some b := ⟨_, List.getElem?_eq_getElem (hn i c hi)⟩
      obtain ⟨b', hb', hl⟩ := hg.runs c b hb
      simp [hb, hb', Run.ids, hl.seat, hl.task, hl.first, hl.x]
  have c2 : ∀ i, (∃ b ∈ (r.nonces i).getLeft?.bind (w'.runs[·]?), b.party = i ∧ b.dg.1 = a.dg.1 ∧
      ∀ e, r.body.ring (.line (.ua i e)) = b.first (.line (.ua i e))) ↔
      (∃ b ∈ (r.nonces i).getLeft?.bind (w.runs[·]?), b.party = i ∧ b.dg.1 = a.dg.1 ∧
      ∀ e, r.body.ring (.line (.ua i e)) = b.first (.line (.ua i e))) := by
    intro i; have := hF i
    cases h1 : (r.nonces i).getLeft?.bind (w.runs[·]?) <;> cases h2 : (r.nonces i).getLeft?.bind (w'.runs[·]?) <;>
      simp_all [Run.ids]
  have c3 : ∀ i, ((r.nonces i).getLeft?.bind (w'.runs[·]?)).elim 0 (·.first) = ((r.nonces i).getLeft?.bind (w.runs[·]?)).elim 0 (·.first) := by
    intro i; have := hF i
    cases h1 : (r.nonces i).getLeft?.bind (w.runs[·]?) <;> cases h2 : (r.nonces i).getLeft?.bind (w'.runs[·]?) <;>
      simp_all [Run.ids]
  have c4 : ∀ i, ((r.nonces i).getLeft?.bind (w'.runs[·]?)).elim 0 (·.x.w) = ((r.nonces i).getLeft?.bind (w.runs[·]?)).elim 0 (·.x.w) := by
    intro i; have := hF i
    cases h1 : (r.nonces i).getLeft?.bind (w.runs[·]?) <;> cases h2 : (r.nonces i).getLeft?.bind (w'.runs[·]?) <;>
      simp_all [Run.ids]
  have c1 : a'.Leads ↔ a.Leads := by simp only [Run.Leads, hs, ht]
  simp only [World.read, c1, ht, hs, c2, c3, c4]
theorem read_runs {w' : World G} (h : w'.runs = w.runs) (a : Run G) (r : Common G) : w'.read π a r = w.read π a r := by
  simp only [World.read, h]
variable (ρ s π) in
structure World.Heard (R : Prop) (w : World G) : Prop where
  member : ∀ (c : ℕ) (a : Run G), w.runs[c]? = some a → a.party ∈ a.dg.1.old → ¬ a.Leads →
    a.x ∈ (lawD false (drawn a.party)).support ∧ a.first = (scene ρ s a.dg.1).first a.x
  rest : R → ∀ (c : ℕ) (a : Run G), w.runs[c]? = some a → a.rest = a.dg.2.getLast?.bind (w.read π a)
theorem heard_empty : (World.empty (G := G)).Heard ρ s π R := ⟨by simp [World.empty], fun _ => by simp [World.empty]⟩
theorem World.Heard.same {w' : World G} (h : w.Heard ρ s π R) (hs : w.Sane ρ) (hg : w.Grows w') {c : ℕ} {a a' : Run G}
    (ha : w.runs[c]? = some a) (h1 : a'.party = a.party) (h2 : a'.dg = a.dg) (h3 : a'.x = a.x) (h4 : a'.first = a.first)
    (h5 : a'.rest = a.rest) : (a'.party ∈ a'.dg.1.old → ¬ a'.Leads →
      a'.x ∈ (lawD false (drawn a'.party)).support ∧ a'.first = (scene ρ s a'.dg.1).first a'.x) ∧
      (R → a'.rest = a'.dg.2.getLast?.bind (w'.read π a')) := by
  have hl : a'.Leads ↔ a.Leads := by simp only [Run.Leads, h1, h2]
  refine ⟨fun ho hn => ?_, ?_⟩
  · rw [h1, h2] at ho ⊢; rw [h3, h4]; exact h.member c a ha ho (fun l => hn (hl.2 l))
  · intro hR; rw [h5, h.rest hR c a ha, h2]
    cases hr : a.dg.2.getLast? with
    | none => rw [Option.bind_none, Option.bind_none]
    | some r =>
      rw [Option.bind_some, Option.bind_some]
      exact (read_eq hg (hs.nonce c a ha r hr).2 h1 (by rw [h2])).symm
theorem World.Heard.drop (h : w.Heard ρ s π R) (hs : w.Sane ρ) {c0 : ℕ} {a : Run G} (ha : w.runs[c0]? = some a) :
    (w.drop c0 a).Heard ρ s π R := by
  have hg : w.Grows (w.drop c0 a) :=
    ⟨later_set ha (later_drop _), List.suffix_refl _, List.suffix_refl _, List.suffix_refl _⟩
  have hc0 := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨fun c a' ha' => ?_, fun hR c a' ha' => ?_⟩ <;> simp only [World.drop] at ha' <;> by_cases hc : c0 = c
  · subst hc; rw [List.getElem?_set_self hc0] at ha'; obtain rfl := Option.some.inj ha'
    exact (h.same hs hg ha rfl rfl rfl rfl rfl).1
  · rw [List.getElem?_set_ne hc] at ha'; exact (h.same hs hg ha' rfl rfl rfl rfl rfl).1
  · subst hc; rw [List.getElem?_set_self hc0] at ha'; obtain rfl := Option.some.inj ha'
    exact (h.same hs hg ha rfl rfl rfl rfl rfl).2 hR
  · rw [List.getElem?_set_ne hc] at ha'; exact (h.same hs hg ha' rfl rfl rfl rfl rfl).2 hR
theorem World.Heard.moves (h : w.Heard ρ s π R) (hs : w.Sane ρ) (hr : R → μ.read = World.read π) {x : Move F}
    {w' : World G} (hm : Moves ρ s μ x w w') : w'.Heard ρ s π R := by
  have hg := hm.grows
  cases hm with
  | stay => exact h
  | @start _ j t x' y hS hx hy =>
    obtain ⟨b, e', hbs, hbd, hbx, hbr, hbf⟩ : ∃ b : Run G, ((w.push (.fresh j t x')).after μ w.runs.length (.fresh j t x') y).2.runs =
        (w.runs ++ [Run.fresh j t x']).set w.runs.length b ∧ b.party = j ∧ b.dg = (t, []) ∧ b.x = x' ∧ b.rest = none ∧
        (j ∈ t.old → (honest t.old).head? ≠ some j → b.first = (scene ρ s t).first x') := by
      have hm' : j ∈ t.old → (honest t.old).head? ≠ some j → ∃ k, y = .inr ({ body.ring := (scene ρ s t).first x' }, k) := by
        intro ho hh
        refine first_member _ j x' ?_
        unfold Mode.steps at hy; rwa [if_neg hh, if_pos ho] at hy
      rcases y with (_ | kept) | ⟨m, k⟩
      · exact ⟨{ Run.fresh j t x' with wait := none }, rfl, rfl, rfl, rfl, rfl, fun ho hh => by
          obtain ⟨k, hk⟩ := hm' ho hh; cases hk⟩
      · by_cases hst : μ.stops (Run.fresh j t x') kept
        · exact ⟨{ Run.fresh j t x' with wait := none }, by simp only [World.after, if_pos hst]; rfl, rfl, rfl, rfl, rfl,
            fun ho hh => by obtain ⟨k, hk⟩ := hm' ho hh; cases hk⟩
        · exact ⟨{ Run.fresh j t x' with wait := none, kept := kept }, by simp only [World.after, if_neg hst]; rfl, rfl, rfl,
            rfl, rfl, fun ho hh => by obtain ⟨k, hk⟩ := hm' ho hh; cases hk⟩
      · refine ⟨{ Run.fresh j t x' with wait := some (m.echo, k), first := m.body.ring }, rfl, rfl, rfl, rfl, rfl, fun ho hh => ?_⟩
        obtain ⟨k', hk⟩ := hm' ho hh
        cases hk; rfl
    have hlen : ((w.push (.fresh j t x')).after μ w.runs.length (.fresh j t x') y).2.runs.length = w.runs.length + 1 := by
      rw [e']; simp
    refine ⟨fun c a ha => ?_, fun hR c a ha => ?_⟩ <;>
    · rw [e'] at ha
      rcases lt_trichotomy c w.runs.length with hc | rfl | hc
      · rw [List.getElem?_set_ne hc.ne', List.getElem?_append_left hc] at ha
        first
        | exact (h.same hs hg ha rfl rfl rfl rfl rfl).1
        | exact (h.same hs hg ha rfl rfl rfl rfl rfl).2 hR
      · rw [List.getElem?_set_self (by simp)] at ha
        obtain rfl := Option.some.inj ha
        first
        | intro ho hn
          have hh : (honest t.old).head? ≠ some j := fun e => hn (by rw [Run.Leads, hbd, hbs]; exact e)
          rw [hbs, hbd] at ho ⊢
          refine ⟨?_, by rw [hbx]; exact hbf ho hh⟩
          rw [hbx]
          simpa [hh] using hx
        | rw [hbr, hbd]; exact (Option.bind_none _).symm
      · exact absurd (List.getElem?_eq_some_iff.1 ha).1 (by simp; omega)
  | @reply _ c0 a e k r held off g v y ha hw hA h4 hy =>
    obtain ⟨hv1, -, -, -⟩ := fourth_if h4
    obtain ⟨b, τ, e', hbs, hbd, hbx, hbr, -, hbf, -, -⟩ := after_spec μ v c0 (v.heard μ a e r off) y
    have hc0 := (List.getElem?_eq_some_iff.1 ha).1
    have hfirst : b.first = a.first := hbf (by simp [World.heard])
    refine ⟨fun c a' ha' => ?_, fun hR c a' ha' => ?_⟩ <;> rw [e'] at ha' <;> (by_cases hc : c0 = c)
    · subst hc; rw [List.getElem?_set_self (hv1 ▸ hc0)] at ha'; obtain rfl := Option.some.inj ha'
      intro ho hn
      have := h.member c0 a ha (by rw [hbs, hbd] at ho; exact ho) (fun hl => hn (by
        simp only [Run.Leads, hbs, hbd]; exact hl))
      rw [hbs, hbd, hbx, hfirst]; exact this
    · rw [List.getElem?_set_ne hc, hv1] at ha'
      exact (h.same hs hg ha' rfl rfl rfl rfl rfl).1
    · subst hc; rw [List.getElem?_set_self (hv1 ▸ hc0)] at ha'; obtain rfl := Option.some.inj ha'
      rw [hbr, hbd]
      by_cases h0 : a.dg.2 = []
      · have hrest : (v.heard μ a e r off).rest = μ.read v a r := by simp [World.heard, h0]
        have hdg : (v.heard μ a e r off).dg.2 = [r] := by simp [World.heard, h0]
        rw [hrest, hdg, List.getLast?_singleton, Option.bind_some, hr hR, read_runs hv1]
        exact (read_eq (a := a) hg (hA.1 h0).2 hbs (by rw [hbd]; rfl)).symm
      · have hrest : (v.heard μ a e r off).rest = a.rest := by simp [World.heard, h0]
        have hdg : (v.heard μ a e r off).dg.2 = r :: a.dg.2 := rfl
        rw [hrest, hdg, List.getLast?_cons_of_ne_nil h0, h.rest hR c0 a ha]
        cases hr' : a.dg.2.getLast? with
        | none => rw [Option.bind_none, Option.bind_none]
        | some r' =>
          rw [Option.bind_some, Option.bind_some]
          exact (read_eq (a := a) hg (hs.nonce c0 a ha r' hr').2 hbs (by rw [hbd]; rfl)).symm
    · rw [List.getElem?_set_ne hc, hv1] at ha'
      exact (h.same hs hg ha' rfl rfl rfl rfl rfl).2 hR
  | refuse ha _ => exact h.drop hs ha
  | audit ha _ => exact h.drop hs ha
  | four _ _ _ h4 =>
    have e := h4.frame.1
    exact ⟨fun c a' ha' => (h.same hs hg (e ▸ ha') rfl rfl rfl rfl rfl).1,
      fun hR c a' ha' => (h.same hs hg (e ▸ ha') rfl rfl rfl rfl rfl).2 hR⟩
  | pass =>
    exact ⟨fun c a' ha' => (h.same hs hg ha' rfl rfl rfl rfl rfl).1, fun hR c a' ha' => (h.same hs hg ha' rfl rfl rfl rfl rfl).2 hR⟩
end Moulin.Engine
