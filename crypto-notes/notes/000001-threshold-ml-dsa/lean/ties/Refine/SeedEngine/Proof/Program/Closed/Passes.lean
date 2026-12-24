import Refine.SeedEngine.Proof.Program.Closed.Stages
import Refine.SeedEngine.Proof.Program.Closed.Reshaped
/-! # A short program with no ties passes finish -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' : Program} {n : ℕ}

theorem finish_passes (h : Built c n) (ok : c.refused = false) (ht : c.plan.ties.val = []) (hn : c.plan.numbers.val = [])
    (hl : c.plan.lines.val ≠ []) (hs : ∀ s ∈ c.plan.steps.val, s.round.val ≤ 180)
    (hw : ∀ w < c.plan.nodes.val.length, (node c.plan w).ready.val ≤ 180) (h1 : ServeOnce c.plan) (h2 : Unmixed c.plan)
    (hb : ∀ L ∈ c.plan.lines.val, ∀ k, L.ring = .Z k → ∀ b ∈ c.wide, k.val ≤ b.val) : (finish c).isSome := by
  have lt := h.lt
  obtain ⟨i1, -, -, -, -, -, -, -, e1, -⟩ := linked_spec h
  unfold finish closed
  rw [e1 ht] at i1 ⊢
  have w1 : weighedOf (opening c) ≤ 180 := by
    refine max_le (max_le (by omega) (most_le fun x hx => ?_)) (most_le fun x hx => ?_)
    · obtain ⟨s, a, rfl⟩ := List.mem_map.1 hx
      exact hs s (List.mem_of_mem_filter a)
    · obtain ⟨L, a, rfl⟩ := List.mem_map.1 hx
      refine most_le fun y hy => ?_
      obtain ⟨w, b, rfl⟩ := List.mem_map.1 hy
      exact hw w ((h.sound.lines L a).2.2.2.2.1 w b)
  have wv : (weigh (opening c)).plan.weighed.val = weighedOf (opening c) := word_val (by omega)
  have ok2 : (weigh (opening c)).refused = false := (need_refused ..).2 ⟨ok, fun L a => ⟨h.reshaped ok L a, hb L a⟩⟩
  have lv := levelsOf_le (weigh (opening c))
  have x := checked_spec (c := weigh (opening c)) (n := n + 2 ^ 20 + 200) ((weigh_inv i1).mono (by omega) (by omega)) (by omega) (by omega)
  generalize checked (weigh (opening c)) = d at *
  refine (congrArg Option.isSome (if_pos ⟨ok, by simp [ht, hn], (need_refused ..).2 ⟨x.passes ok2, .inr ?_, ?_⟩, h1, h2⟩)).trans rfl
  · refine max_lt (by rw [x.grown.same.2.2.2.2.2.1]; omega) (lt_of_le_of_lt (most_le (n := 250) fun y hy => ?_) (by norm_num))
    obtain ⟨s, a, rfl⟩ := List.mem_map.1 hy
    rcases x.steps s a with a | ⟨-, a, -⟩
    · exact (hs s a).trans (by norm_num)
    · omega
  · have p0 : 0 < c.plan.lines.val.length := List.length_pos_iff.2 hl
    have m := line_mem p0
    have ni : ¬ Inner (line c.plan 0).ring := by
      have f := ((h.rest ok).lines _ m).2
      cases e : (line c.plan 0).slot <;> rw [e] at f
      · rw [f.1]; simp [Inner]
      · exact (f.2.1.2.2 _ (get_mem (List.length_pos_iff.2 (h.sound.lines _ m).2.2.2.1))).2.1 ▸ (h.reshaped ok _ m).2.1
    have mem {r : Ring} (e : (line c.plan 0).ring = r ∨ Binary (line c.plan 0).ring ∧ Binary r) : 0 ∈ linesIn (weigh (opening c)).plan r :=
      mem_linesIn'.2 ⟨p0, e⟩
    have done {p} (hp : p ∈ [(Ring.Bit, Ring.K), (.Residue, .F), (.Z (bitsOf (weigh (opening c))), .L (bitsOf (weigh (opening c)))), (.P, .Six),
        (.Large, .Large6)])
        (a : 0 ∈ linesIn (weigh (opening c)).plan p.1 ++ linesIn (weigh (opening c)).plan p.2) : d.plan.folds.val ≠ [] :=
      let ⟨_, b, _⟩ := x.covers p hp (List.ne_nil_of_mem a); List.ne_nil_of_mem b
    rcases (h.sound.lines _ m).1 with (a | a | a | a) | ⟨k, a | a, -⟩ | a | a | a | a
    · exact done (p := (.Bit, .K)) (by simp) (List.mem_append_left _ (mem (.inl a)))
    · exact done (p := (.Residue, .F)) (by simp) (List.mem_append_left _ (mem (.inl a)))
    · exact done (p := (.Bit, .K)) (by simp) (List.mem_append_right _ (mem (.inl a)))
    · exact done (p := (.Residue, .F)) (by simp) (List.mem_append_right _ (mem (.inl a)))
    · exact done (p := (.Z (bitsOf (weigh (opening c))), .L (bitsOf (weigh (opening c))))) (by simp) (List.mem_append_left _ (mem (.inr ⟨⟨k, a⟩, _, rfl⟩)))
    · exact absurd (.inl ⟨k, a⟩) ni
    · exact done (p := (.P, .Six)) (by simp) (List.mem_append_left _ (mem (.inl a)))
    · exact absurd (.inr (.inl a)) ni
    · exact done (p := (.Large, .Large6)) (by simp) (List.mem_append_left _ (mem (.inl a)))
    · exact absurd (.inr (.inr a)) ni

end Refine.SeedEngine.Batch.Build
