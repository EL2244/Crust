import Refine.SeedEngine.Proof.Program.Closed.Passes
/-! # Programs whose wires lie on fields -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build
open seed_engine.program hiding Ring Unit
variable {c : Program} {n : ℕ}

/-- The call adds wires on fields alone. -/
def OnPlain : Call → Prop
  | .source _ r _ | .given r .. | .input _ r .. | .loose r .. => PlainRing r
  | .sourceUp _ | .sourceDown _ | .sourceSmall _ | .sourceInAll _ | .keepUnder .. => False
  | _ => True
theorem plain_next {x : Call} (m : May c x) (hp : ∀ y ∈ c.plan.nodes.val, PlainRing y.ring) (q : OnPlain x) :
    ∀ y ∈ (x.next c).plan.nodes.val, PlainRing y.ring := by
  obtain ⟨n, b, -⟩ := m
  have a := b.allPlain hp
  suffices AllPlain (x.next c) from this.1
  cases x <;> simp only [Call.next] <;> try exact q.elim
  case output w =>
    refine ⟨fun y hy => ?_, a.2, a.3, a.4, a.5⟩
    rcases List.mem_or_eq_of_mem_set (mem_vec hy) with o | rfl
    exacts [a.1 y o, (a.node w.val :)]
  case source y r k => exact (a.need _).drawn q ..
  case paired k =>
    unfold paired; dsimp only
    split
    exacts [a.apart p_res .., (a.apart p_res ..).apart p_res ..]
  case given r k t U => exact (a.need _).addNode q
  case givenPublic k t => exact a.addShown p_bit ..
  case input j r k t => exact (a.need _).masked (s := bare t (.Input j) r k (one j)) q ..
  case keep f U t => simp only [keep]; exact ((a.need _).masked (a.node _) ..).addLine (a.node _) ..
  case «open» f U t => exact a.opened (a.node _) ..
  case loose r k v U t => exact ((a.need _).drawn q ..).addStep q
  case sum U k t => exact a.told p_res
  case cut U k y t => exact (((a.need _).addShown p_res ..).addShown p_bit ..).addStep p_res
  case claim f => exact (a.need _).addLine (a.node _) ..
  case zeros k => exact a.addNode p_bit
  case note j k t => exact (a.need _).told p_res
  all_goals first | exact (a.need _).addNode p_bit | exact ⟨a.1, a.2, a.3, a.4, a.5⟩
/-- Such a program has no low bits. -/
theorem serves_once (b : Built c n) (ok : c.refused = false) (hp : ∀ y ∈ c.plan.nodes.val, PlainRing y.ring) : ServeOnce c.plan := by
  intro s _ a _ w e
  by_cases h : a.val < c.plan.nodes.val.length
  · have := ((b.core ok).nodes a.val h).2.2.2.2
    simp only [e] at this
    exact absurd this.2.2.1 (not_binary ((b.allPlain hp).node _))
  · rw [node, getElem!_neg c.plan.nodes.val a.val h] at e; cases e
/-- A line on a field brings a check. -/
theorem covered {d m top b} (x : Sofar c d m top [(.Bit, .K), (.Residue, .F), (.Z b, .L b), (.P, .Six), (.Large, .Large6)]) (p0 : 0 < c.plan.lines.val.length)
    (pl : ∀ L ∈ c.plan.lines.val, PlainRing L.ring) : d.plan.folds.val ≠ [] := by
  have mem {r : Ring} (e : (line c.plan 0).ring = r) : 0 ∈ linesIn c.plan r := mem_linesIn'.2 ⟨p0, .inl e⟩
  have done {p} (hp : p ∈ [(Ring.Bit, Ring.K), (.Residue, .F), (.Z b, .L b), (.P, .Six), (.Large, .Large6)]) (a : 0 ∈ linesIn c.plan p.1 ++ linesIn c.plan p.2) :
      d.plan.folds.val ≠ [] := let ⟨_, b, _⟩ := x.covers p hp (List.ne_nil_of_mem a); List.ne_nil_of_mem b
  rcases pl _ (line_mem p0) with a | a | a | a
  · exact done (p := (.Bit, .K)) (by simp) (List.mem_append_left _ (mem a))
  · exact done (p := (.Residue, .F)) (by simp) (List.mem_append_left _ (mem a))
  · exact done (p := (.Bit, .K)) (by simp) (List.mem_append_right _ (mem a))
  · exact done (p := (.Residue, .F)) (by simp) (List.mem_append_right _ (mem a))

end Refine.NunatakCores.Proof
