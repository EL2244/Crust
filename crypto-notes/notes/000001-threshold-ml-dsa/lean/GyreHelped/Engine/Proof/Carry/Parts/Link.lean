import GyreHelped.Engine.Proof.Carry.Parts.Lanes
import GyreHelped.Engine.Proof.Carry.Step.Local
import GyreHelped.Engine.Proof.Check.Sound
import GyreHelped.Engine.Proof.Circuit.Degrees
import GyreHelped.Engine.Proof.Deal.Forms
/-! # The link of a cell, from its parts

A table that reaches the cell with a win, agrees with the simulator's away from the parts' places, and is linked by the key
generation's part and by each handed-off batch's part, is linked (`linkOfParts`). A place of another run, or of a batch that hands
off no lane, belongs to no part, so there the tables agree and the moves are the same; the fields of key generation and of the
handed-off batches are the parts' own; and a lane handed off carries its draw (`Parts.lanes_of_parts`), which reads what holds
with no luck. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

namespace Parts
variable {p : Setup} {L : Layer.LockField} {n : ℕ} {π : State p L} {r : Run p} {ω₁ : Table p L} {x : Draws p L n}

theorem handed_run {rid : Rid p} (h : rid ∈ handedBatches π r n) : rid.run = r := by
  simp only [handedBatches, List.mem_dedup, List.mem_map] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact (mem_lanesFrom.1 (lanes_eq π r ▸ List.mem_of_mem_take ha)).2.1

/-- The tables agree at every place that no part moves. -/
abbrev Off (π : State p L) (r : Run p) (ω₁ : Table p L) (x : Draws p L n) : Prop :=
  ∀ c : Place p L n, (¬ Place.Touch π r none c ∧ ∀ rid ∈ handedBatches π r n, ¬ Place.Touch π r (some rid) c) →
    c.get ((ω₁, x.2) : Draws p L n) = c.get x
/-- No part moves a place of another run. -/
theorem Off.agree (h : Off π r ω₁ x) {r' : Run p} (hne : r' ≠ r) : Table.Agree r' ω₁ x.1 :=
  ⟨fun d k a b y => h (.slot (r', d, k, a, b, y)) ⟨fun h' => hne h'.1, fun _ hm h' => hne (h'.1.trans (handed_run hm))⟩,
    fun i e => h (.key r' i e) ⟨hne, fun _ _ h' => h'⟩, fun a e => h (.blind r' a e) ⟨hne, fun _ _ h' => h'⟩⟩
/-- No part moves a place of a batch that hands off no lane. -/
theorem Off.batchAgree (h : Off π r ω₁ x) {rid : Rid p} (hne : rid ∉ handedBatches π r n) : BatchAgree rid ω₁ x.1 := by
  refine ⟨fun k a b y => h (.slot (rid.run, .inl (rid.task, rid.nonces), k, a, b, y)) ⟨fun h' => ?_, fun rid' hm h' => hne ?_⟩⟩
  · cases h'.2
  · obtain ⟨r₁, t₁, n₁⟩ := rid
    obtain ⟨r₂, t₂, n₂⟩ := rid'
    obtain ⟨e1, e2⟩ := h'
    dsimp only at e1 e2
    cases e1
    cases e2
    exact hm
end Parts

open Parts in
/-- **The link from its parts**, with what holds in each reached state with no luck. -/
theorem linkOfParts (hI : Invariant) : LinkOfParts := by
  intro p L sl H expandA gp n π r ω₁ x hp hrun hr ⟨b, hw⟩ hoff hK hS
  have hH := hI Check.sound Check.natural Circuit.natural Circuit.degrees Key.natural Key.sigma_of_products Deal.formsFit
    p L sl H expandA ω₁ π hp hr hw.2.2.2.2
  have same : ∀ {r'}, π.born[gp]? = some r' → r' = r := fun h => Option.some.inj (h.symm.trans hrun)
  refine ⟨⟨r, hrun⟩, fun r' hne => Off.agree hoff fun e => hne (e ▸ hrun), fun r' s mv n' h hs hl hmv hpr => ?_,
    fun r' s j h hs hl => ?_, fun r' s n' y h hs hl hy hyr => ?_, fun r' s i h hs hl => ?_, fun r' s k a h hs hl hk ha => ?_,
    fun r' s i l h hs hl => ?_, fun r' h => ?_, fun r' h => ?_⟩ <;> obtain rfl := same h
  · rcases n' with n' | n'
    swap
    · exact hK.procs s mv n' hs hl hmv hpr
    obtain ⟨y, hy, hyr⟩ : ∃ y, s.batches[n']? = some y ∧ y.run = r' := by
      simp only [State.procRun, Option.map_eq_some_iff] at hpr; exact hpr
    cases hn : y.nonces with
    | none =>
      have e1 := procStep_unjoined (Q := Empty) (R := fun _ => Unit) expandA sl (fun _ _ _ _ v => v) ω₁ mv hy hn
      have e2 := procStep_unjoined (Q := Empty) (R := fun _ => Unit) expandA sl (planting gp (x.pk expandA) x.1) x.1 mv hy hn
      cases mv <;> simp only [Move.proc, Option.some.injEq, reduceCtorEq] at hmv <;> subst hmv <;>
        (simp only [answerWith]; rw [e1, e2]; exact .ret fun _ => rfl)
    | some ns =>
      by_cases hm : (⟨y.run, y.task, ns⟩ : Rid p) ∈ handedBatches π r' n
      · have t := (hS _ hm).procs s mv n' y hs hl hmv hy rfl rfl hn
        have e := BatchAgree.procStep_eq (Q := Empty) (R := fun _ => Unit) (ω := x.1) (ω' := x.1) ⟨fun _ _ _ _ => rfl⟩ expandA hn
          sl (fun _ _ _ _ v => v) (planting gp (x.pk expandA) x.1) mv hy
        cases mv <;> simp only [Move.proc, Option.some.injEq, reduceCtorEq] at hmv <;> subst hmv <;>
          (simp only [answerWith] at t ⊢; rwa [← e])
      · have e := BatchAgree.procStep_eq (Q := Empty) (R := fun _ => Unit) (Off.batchAgree hoff hm) expandA hn
          sl (fun _ _ _ _ v => v) (planting gp (x.pk expandA) x.1) mv hy
        cases mv <;> simp only [Move.proc, Option.some.injEq, reduceCtorEq] at hmv <;> subst hmv <;>
          (simp only [answerWith]; rw [e]; exact (TwinD.refl' _).mono fun _ _ h _ => h)
  · exact hK.helperPub s j hs hl
  · cases hn : y.nonces with
    | none =>
      have stop : ∀ ω : Table p L, y.signAt expandA ω y.view = .stop := fun ω => by
        have e : y.signPlan expandA ω y.view = .stop := by
          unfold Proc.signPlan
          split
          · rename_i h2; cases hn.symm.trans h2
          · rfl
        rw [Proc.signAt, e, Shape.run_stop]
      simp only [stop, reduceCtorEq, exists_false, false_imp_iff, implies_true, and_self]
    | some ns =>
      by_cases hm : (⟨y.run, y.task, ns⟩ : Rid p) ∈ handedBatches π r' n
      · exact (hS _ hm).passes s y hs hl (List.mem_of_getElem? hy) rfl rfl hn
      · rw [BatchAgree.signAt_eq (Off.batchAgree hoff hm) expandA hn]
        refine ⟨Iff.rfl, fun o₁ o₂ h₁ h₂ g => ?_⟩
        rw [Plan.pass.inj (h₁.symm.trans h₂)]
  · exact hK.holders s i hs hl
  · exact lanes_of_parts hp hH hr hK hS hs hl hk ha
  · exact hK.keys s i l hs hl
  · exact hw.2.2.2.1 _ (List.mem_of_getElem? h)
  · exact hK.keyIs
end GyreHelped.Engine
