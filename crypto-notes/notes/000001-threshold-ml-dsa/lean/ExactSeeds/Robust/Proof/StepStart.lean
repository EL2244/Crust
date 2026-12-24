import ExactSeeds.Robust.Proof.Speaks
import ExactSeeds.Robust.Proof.StepStartLaw
/-! The start of a run and of an audit. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup

namespace Start
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {y : X.Party} {L : X.BoxLog} {T T₁ : X.Tb}
/-- A call that breaks leaves a bad step after the first message. -/
theorem breaks_on {z : X.In} {β : Type} {au i n u root} {y₁ : X.Party}
    {f : (X.G.Answer X.ρ × X.Mem × X.Party) × X.BoxLog × X.Tb → In.Ans X z}
    {Rel : (X.G.Answer X.ρ × X.Mem × X.Party) × X.BoxLog × X.Tb → β → Prop} {p : PMF β} (q : ¬ u.Reveals X.t)
    (v : y₁.1.1.values = y.1.1.values) (k : X.Break m T none m T₁ (X.vals μ m y.1.1)) :
    Coupled (fun r r' => X.Breaks μ z ((m, y), L, T) (f r, r.1.2, r.2) ∨ Rel r r') 1 0
      (lawWith X.leftHost (speaks X.pk (X.boxed μ) (m.add au i) i n u .done root y₁) (L, T₁)) p := by
  refine coupled_left fun r hr _ => .inl ?_
  obtain ⟨⟨ans, m₁, y₂⟩, L₁, T₂⟩ := r
  obtain ⟨a, e, _, _, rfl⟩ := mem_speaks q hr
  have e : X.vals μ m y.1.1 = X.vals μ m y₂.1.1 := by rw [vals, vals, show y₂.1.1 = y₁.1.1 from e, v]
  exact a.breaks rfl rfl (e ▸ k.imp_right (Or.imp_left fun k => by simp at k))
variable (X μ)
theorem starts (i r pl) : StepAt X μ (.inr (.start i r pl)) := by
  rintro ⟨⟨m, ⟨st, tl⟩, d⟩, L, T⟩ ⟨⟨m', x⟩, ⟨st', W⟩, T'⟩ v
  obtain rfl : m' = m := v.mem
  obtain rfl : T' = T := v.table
  obtain ⟨er, sn, rfl⟩ : ∃ er sn, st = { st' with errors := er, seen := sn } := ⟨_, _, v.tied.same⟩
  refine Coupled.map ?_
  by_cases h : Caps X.G r ∧ i ∉ X.C ∧ MayStart st' i r
  · rw [leftFront, rightFront, law_start h.1 (law_memory (memory_start (st := { st' with errors := er, seen := sn }) h.2)),
      law_start h.1 (law_rules (engine_start h.2)), law_hashL, law_hashR, PMF.bind_map, PMF.bind_map]
    refine coupled_bind (hash_keeps v (.name (m'.naming r pl))) ?_
    rintro a ha b (k | ⟨rfl, k⟩)
    · exact breaks_on (by simp [Sight.Reveals, first_step]) rfl k
    · have t : a.2 (.name (m'.naming r pl)) = some a.1 := by rw [(mem_ro _ ha).1, update_self]
      refine Coupled.mono (speaksKeeps X μ _ _ _ _ _ _ _ _ _ _ .done .done _ ?_ ?_) (fun _ _ => .inr) le_rfl le_rfl
      · exact ⟨rfl, rfl, order_start k.order h.2.1 h.2.2 (start_named k.order h.2.2 h.1) t,
          tied_add k.tied k.order (next_start h.2.1 h.2.2) rfl rfl rfl rfl (fun _ _ _ => start_sent) rfl⟩
      · simp [Last, first_step]
  · rw [leftFront, rightFront,
      law_start_no fun c => law_memory (memory_start_no (st := { st' with errors := er, seen := sn }) fun k => h ⟨c, k⟩),
      law_start_no fun c => law_rules (engine_start_no fun k => h ⟨c, k⟩)]
    exact .pure (.inr ⟨rfl, v⟩)
theorem audits (i l) : StepAt X μ (.inr (.audit i l)) := by
  rintro ⟨⟨m, ⟨st, tl⟩, d⟩, L, T⟩ ⟨⟨m', x⟩, ⟨st', W⟩, T'⟩ v
  obtain rfl : m' = m := v.mem
  obtain rfl : T' = T := v.table
  obtain ⟨er, sn, rfl⟩ : ∃ er sn, st = { st' with errors := er, seen := sn } := ⟨_, _, v.tied.same⟩
  refine Coupled.map ?_
  by_cases h : ∃ z zs, picks m' i l = some (z :: zs) ∧ i ∉ X.C ∧ (st'.party i).MayAudit ((z :: zs).map (·.1))
  · obtain ⟨z, zs, c, h⟩ := h
    have s (g) := auditing_step (z := z) (zs := zs) (y := g)
    rw [leftFront, rightFront, law_audit c (law_memory (memory_audit (st := { st' with errors := er, seen := sn }) h)),
      law_audit c (law_rules (engine_audit h)), law_hashL, law_hashR, PMF.bind_map, PMF.bind_map]
    refine coupled_bind (hash_keeps v (.audit (listing (z :: zs)))) ?_
    rintro a ha b (k | ⟨rfl, k⟩)
    · exact breaks_on (by rcases s a.1 with e | e <;> simp [Sight.Reveals, e]) rfl k
    · have t : a.2 (.audit (listing (z :: zs))) = some a.1 := by rw [(mem_ro _ ha).1]; exact update_self ..
      refine Coupled.mono (speaksKeeps X μ _ _ _ _ _ _ _ _ _ _ .done .done _ ?_ ?_) (fun _ _ => .inr) le_rfl le_rfl
      · exact ⟨rfl, rfl, order_audit k.order h.1 (found_mem c) h.2 t,
          tied_add k.tied k.order (.audit i _ h.1 h.2) rfl rfl rfl rfl (fun _ _ _ _ ⟨w, p, q⟩ => ⟨w, audit_runs ▸ p, q⟩) rfl⟩
      · rcases s a.1 with e | e <;> simp [Last, e]
  · rw [leftFront, rightFront,
      law_audit_no fun z zs c => law_memory (memory_audit_no (st := { st' with errors := er, seen := sn }) fun k => h ⟨z, zs, c, k⟩),
      law_audit_no fun z zs c => law_rules (engine_audit_no fun k => h ⟨z, zs, c, k⟩)]
    exact .pure (.inr ⟨rfl, v⟩)
end Start

variable (X : Setup) (μ : X.G.Streams)
theorem step_start (i r l) : StepAt X μ (.inr (.start i r l)) := Start.starts X μ i r l
theorem step_audit (i l) : StepAt X μ (.inr (.audit i l)) := Start.audits X μ i l
end ExactSeeds.Robust.Proof
