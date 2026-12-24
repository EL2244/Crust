import Refine.NunatakCores.Proof.Layout.Passes.Deep
import Refine.SeedEngine.Proof.Program.Closed.Passes
/-! # A bound on rounds for the calls on values modulo 2^n, and the checks of a program with no link -/
noncomputable section
namespace Refine.Serac.Proof.Pass
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build
open seed_engine.program hiding Ring Unit
open Refine.NunatakCores.Proof.Pass (Deep Timed in_snoc word_under)
variable {c : Program} {k n K : ℕ}

/-- The call names no round after k. -/
def Soon (k : ℕ) (c : Program) : Call → Prop
  | .sourceUp _ | .sourceDown _ => True
  | .keepUnder f _ r _ => max (readyOf c f) r.val < k
  | x => Timed k c x
theorem deep_drawnAs (h : Deep k c) {u f r m y s b} : Deep k (drawnAs u f r m y s b c).2 :=
  ⟨fun x hx => (in_snoc hx).elim (h.nodes x) (· ▸ Nat.zero_le _), h.publics, h.steps, h.factors⟩
theorem deep_second (h : Deep k c) {w r b} : Deep k (second w r b c).2 := by
  unfold second
  split
  exacts [h.addNode (Nat.zero_le _), h]
theorem deep_next (h : Deep k c) {x : Call} (m : May c x) (t : Soon k c x) : Deep k (x.next c) := by
  cases x
  case sourceUp | sourceDown => exact deep_second (deep_drawnAs h)
  case keepUnder f U r w =>
    have e : (sends c .Kept f U r).round.val ≤ k := word_under t
    have a (p : Prop) : Deep k (low w (need c p)).2 := Deep.newNode ((h.need p).need _) (h.node _)
    simp only [Call.next, keepUnder]
    exact Deep.addLine (Deep.addStep (Deep.newNode (Deep.addShown (a _) e) e) (by exact e))
  all_goals exact h.next m t
/-- A call that adds 33,040 to the size may add a round. -/
theorem one_round (h : Deep (n / 33040) c) (f : Form) (hK : 33040 ≤ K) : max (readyOf c f) (0#usize).val < (n + K) / 33040 := by
  have := h.readyOf f
  have : (0#usize).val = 0 := rfl
  omega
/-- The rounds of a program with no link, after its checks. -/
theorem rounds_le {d : Program} {m D} (h : Deep k c) (k1 : 1 ≤ k) (hk : k < 2 ^ 32)
    (x : Sofar (weigh (opening c)) d m ((weigh (opening c)).plan.weighed.val + levelsOf (weigh (opening c)) + 1) D) : roundsOf d ≤ k + 67 := by
  have a : Deep k (opening c) := h.of rfl rfl rfl rfl
  have w := a.weighedOf k1
  have wv : (weigh (opening c)).plan.weighed.val = weighedOf (opening c) := word_val (by omega)
  have := levelsOf_le (weigh (opening c))
  refine max_le (by rw [x.grown.same.2.2.2.2.2.1]; omega) (most_le fun y hy => ?_)
  obtain ⟨s, b, rfl⟩ := List.mem_map.1 hy
  rcases x.steps s b with b | ⟨-, b, -⟩
  · exact (a.steps s b).trans (by omega)
  · omega
/-- A program with a line has a check. -/
theorem folds_ne {d : Program} {m top b} (h : Built c n) (ok : c.refused = false) (hl : c.plan.lines.val ≠ [])
    (x : Sofar (weigh (opening c)) d m top [(.Bit, .K), (.Residue, .F), (.Z b, .L b), (.P, .Six), (.Large, .Large6)]) : d.plan.folds.val ≠ [] := by
  have p0 : 0 < c.plan.lines.val.length := List.length_pos_iff.2 hl
  have m := line_mem p0
  have ni : ¬ Build.Inner (line c.plan 0).ring := by
    have q := ((h.rest ok).lines _ m).2
    cases e : (line c.plan 0).slot <;> rw [e] at q
    · rw [q.1]; simp [Build.Inner]
    · exact (q.2.1.2.2 _ (get_mem (List.length_pos_iff.2 (h.sound.lines _ m).2.2.2.1))).2.1 ▸ (h.reshaped ok _ m).2.1
  have mem {r : Ring} (e : (line c.plan 0).ring = r ∨ Binary (line c.plan 0).ring ∧ Binary r) :
      0 ∈ linesIn (weigh (Build.opening c)).plan r := mem_linesIn'.2 ⟨p0, e⟩
  have done {p} (hp : p ∈ [((.Bit : Batch.Ring), (.K : Batch.Ring)), (.Residue, .F), (.Z b, .L b), (.P, .Six),
      (.Large, .Large6)])
      (a : 0 ∈ linesIn (weigh (Build.opening c)).plan p.1 ++ linesIn (weigh (Build.opening c)).plan p.2) : d.plan.folds.val ≠ [] :=
    let ⟨_, b, _⟩ := x.covers p hp (List.ne_nil_of_mem a); List.ne_nil_of_mem b
  rcases (h.sound.lines _ m).1 with (a | a | a | a) | ⟨k, a | a, -⟩ | a | a | a | a
  · exact done (p := (.Bit, .K)) (by simp) (List.mem_append_left _ (mem (.inl a)))
  · exact done (p := (.Residue, .F)) (by simp) (List.mem_append_left _ (mem (.inl a)))
  · exact done (p := (.Bit, .K)) (by simp) (List.mem_append_right _ (mem (.inl a)))
  · exact done (p := (.Residue, .F)) (by simp) (List.mem_append_right _ (mem (.inl a)))
  · exact done (p := (.Z b, .L b)) (by simp) (List.mem_append_left _ (mem (.inr ⟨⟨k, a⟩, _, rfl⟩)))
  · exact absurd (.inl ⟨k, a⟩) ni
  · exact done (p := (.P, .Six)) (by simp) (List.mem_append_left _ (mem (.inl a)))
  · exact absurd (.inr (.inl a)) ni
  · exact done (p := (.Large, .Large6)) (by simp) (List.mem_append_left _ (mem (.inl a)))
  · exact absurd (.inr (.inr a)) ni

end Refine.Serac.Proof.Pass
