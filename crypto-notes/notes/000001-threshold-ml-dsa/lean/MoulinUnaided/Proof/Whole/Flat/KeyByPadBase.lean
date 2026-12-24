import MoulinUnaided.Proof.Whole.Flat.KeyByUpBase
open MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {gs : Gates G} {x : Lanes} {z z' z₂ : State G} {t : Bool → State G} {s : Bool} {r r' : ℕ}

theorem each_side {β : Type} {p : Bool → β → Prop} {t : Bool → β} {b : β} (h : p s b) (h' : ∀ s', s' ≠ s → p s' (t s')) (s') :
    p s' (update t s b s') := by
  by_cases e : s' = s
  exacts [by subst e; rwa [update_self], by rw [update_of_ne e]; exact h' s' e]
theorem pick_ne (h : gs.pick s r = some r') {s' : Bool} (e : s' ≠ s) : gs.pick s' r = none :=
  Gates.pick_other fun e' => e (e'.symm.trans (Gates.pick_iff.1 h).2.1)
theorem Seven.row (h : Seven gs x z (update t s z₂)) (hp : gs.pick s r = some r') (f : Party G → PartyRun G)
    (hf : ∀ g ∈ gs[r]?, ∀ j, Shaped gs r g.makes (f j)) :
    Seven gs x { z with place := update z.place r f }
      (update t s { z₂ with place := update z₂.place r' fun j => gs.member (f j) }) := by
  have lt := (Gates.pick_iff.1 hp).1
  refine h.step { h.1 with shaped := fun k g hg j => ?_, member := fun k hk => ?_ }
    (fun w => { w with member := fun k k' hk => ?_, member' := fun k hk => ?_ }) fun _ w => { w with member := fun k k' hk => ?_ }
  · by_cases e : k = r
    · subst e; simpa using hf g hg j
    · simpa [update_of_ne e] using h.1.shaped k g hg j
  · simpa [update_of_ne (show k ≠ r by omega)] using h.1.member k hk
  · by_cases e : k = r
    · subst e; cases hp.symm.trans hk; simp
    · have e' : k' ≠ r' := fun e' => e (Gates.pick_inj (e' ▸ hk) hp)
      simpa [update_of_ne e, update_of_ne e'] using w.member k k' hk
  · have := Gates.pick_lt hp
    simpa [update_of_ne (show k ≠ r' by omega)] using w.member' k hk
  · have e' : k ≠ r := fun e' => by rw [e', Gates.pick_not hp] at hk; cases hk
    simpa [update_of_ne e'] using w.member k k' hk
theorem Seven.waived (h : Seven gs x z (update t s z₂)) (hp : gs.pick s r = some r') (j l) :
    Seven gs x (CheckLayer.waived z r j l) (update t s (CheckLayer.waived z₂ r' j l)) := by
  obtain ⟨g, hg, -⟩ := Gates.pick_gate hp
  have sh := h.1.shaped r g hg j
  rcases hm : z.place r j with ⟨L, st⟩
  have e' : z₂.place r' j = gs.member ⟨L, st⟩ := by rw [h.own.member r r' hp, ← hm]
  rw [hm] at sh
  cases st <;> simp only [CheckLayer.waived, hm, e', Gates.member] <;> try exact h
  exact h.put hp hg j sh
theorem waived_same (z : State G) (r j l) : (waived z r j l).tags = z.tags ∧ (waived z r j l).stored = z.stored ∧
    (waived z r j l).requests = z.requests ∧ (waived z r j l).met = z.met := by
  unfold waived; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem sees_logged {m : Marks G} {relay n} (hm : m.Sees z) (h : Seven m.gs x z t) (h' : Seven m.gs x z' (update t (m.gs.side r) z₂))
    (grew : Grew m.gs r relay False z z') (waved : Waved r n z z') : let m₁ := m.logged (m.gs.side r) r relay z₂.tags
    Marks.Sees (n.elim m₁ fun k => { m₁ with waves := m₁.waves ++ [(m.gs.side r, r)], met := m₁.met + k }) z' := by
  obtain ⟨new, e, -, run, recs⟩ := grew
  have t₂ := (h'.2 (m.gs.side r)).tags
  rw [update_self, e, List.filterMap_append, ← (h.2 _).tags] at t₂
  have len : (t (m.gs.side r)).tags.length = m.tags.countP fun y => m.sides.getD y.2.1 false = m.gs.side r := by
    rw [(h.2 _).tags, length_filterMap_side (side := fun y => m.gs.side y.2.1) (s := m.gs.side r)
      (fun a ha => by simp [Gates.pick_isSome, h.1.tags a ha]), hm.2.2.1, List.count, List.countP_map]
    congr
  have ren : (new.filterMap fun y => (m.gs.pick (m.gs.side r) y.2.1).map fun k => (y.1, k, y.2.2)) =
      new.map fun y => (y.1, m.gs.rank r, y.2.2) := by
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun y hy => ?_
    have := h'.1.tags y (by simp [e, hy])
    rw [run y hy] at this
    rw [run y hy, Gates.pick_side this]; rfl
  have got : z₂.tags.take (z₂.tags.length - m.tags.countP fun y => m.sides.getD y.2.1 false = m.gs.side r) =
      new.map fun y => (y.1, m.gs.rank r, y.2.2) := by
    rw [← len, t₂, ren]; simp
  have tags : (m.logged (m.gs.side r) r relay z₂.tags).tags = z'.tags := by
    simp only [Marks.logged, got]
    rw [e, hm.2.2.1, List.map_map]
    congr 1
    exact (List.map_congr_left fun y hy => by rw [← run y hy]; rfl).trans (List.map_id _)
  have rec' : (m.logged (m.gs.side r) r relay z₂.tags).recs = z'.stored.map fun y => m.gs.side y.2.run := by
    have : (z'.stored.map fun y => m.gs.side y.2.run) = (z'.stored.map (·.2.run)).map m.gs.side := by simp
    rw [this, recs]
    simp only [Marks.logged, got]
    rw [hm.2.1]
    have c : ((new.map fun y => (y.1, m.gs.rank r, y.2.2)) ≠ [] ∧ (relay ∨ ∃ g ∈ m.gates[r]?, (g.task.kind matches .make _) ∧
        ∀ y ∈ new.map fun y => (y.1, m.gs.rank r, y.2.2), y.2.2.1.length = 7)) ↔
        new ≠ [] ∧ (relay ∨ ∃ g ∈ m.gs[r]?, g.makes ∧ ∀ y ∈ new, y.2.2.1.length = 7) := by
      simp only [Passed.makes, List.forall_mem_map, ne_eq, List.map_eq_nil_iff]; exact Iff.rfl
    split_ifs with h₁ h₂ h₂
    exacts [by simp, absurd (c.1 h₁) h₂, absurd (c.2 h₂) h₁, by simp]
  have wav : (z'.requests.map fun a => (m.gs.side a.run, a.run)) = m.waves ++ (n.map fun _ => (m.gs.side r, r)).toList := by
    have := congrArg (List.map fun k => (m.gs.side k, k)) waved.1
    rw [hm.1]
    cases n <;> simpa [Function.comp_def] using this
  have met := waved.2
  cases n with
  | none => exact ⟨(List.append_nil _).symm.trans wav.symm, rec', tags, hm.2.2.2.trans (by simpa using met.symm)⟩
  | some k => exact ⟨wav.symm, rec', tags, by rw [met, ← hm.2.2.2]; rfl⟩
end MoulinUnaided.Whole.Marking.Spot.Pairs
