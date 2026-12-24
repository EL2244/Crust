import Refine.SeedEngine.Proof.Full.Closed.Link
import Refine.SeedEngine.Proof.Full.Closed.Check
import Refine.SeedEngine.Proof.Full.Rules.Built
/-! # The stages of finish up to the checks -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Closed
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card Makes addNode addShown addStep addLine told bare knows one upto word_val vec_val snoc_val vec_nil
  need_refused le_most most_le afterOf ownersOf opening roundsOf)
variable {c d : Program} {n : ℕ}

section
variable [M : Mode]
theorem reach_le (h : Firm c n) : reach c ≤ n + 1 := by
  refine max_le (max_le (by omega) (most_le fun x hx => ?_)) (most_le fun x hx => ?_)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact (h.steps s (List.mem_of_mem_filter hs)).1.trans (Nat.le_succ _)
  · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
    exact (h.readyOf_le fun w hw => (h.lines L (List.mem_of_mem_filter hL)).2.2.2.1 w (by simp [lineWires, hw])).trans (Nat.le_succ _)
/-- A place with a form is no loose place. -/
theorem not_loose (g : Core c) (h : Firm c n) {s : Step} (hs : s ∈ c.plan.steps.val) {f} (hf : f ∈ s.form) (v) : s.kind ≠ .Loose v := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
  have hr := (h.steps _ hs).1
  have hm := h.small
  obtain ⟨_, _, this⟩ := (g.steps p hp).get (by rw [← Proof.step_eq hp]; omega)
  intro e
  rw [Proof.step_eq hp] at e hf
  have k := this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  change match (step c.plan p).kind with
    | .Input j => _ | .Note j => _ | .Kept => _ | .Open => _ | .Loose t => _ ∧ _ ∧ (step c.plan p).form = none ∧ _ | .Sum => _ | .Cut k => _ at k
  rw [e] at k
  rw [k.2.2.1] at hf
  cases hf
end

/-- What stands after the checks. -/
structure Staged (c d : Program) : Prop where
  good : Good d (2 ^ 31 + 2 ^ 22)
  grown : Grown c d
  own : d.plan.own_wires.val = c.plan.nodes.val.length
  link : d.plan.link.map (·.after.val) = if c.plan.ties.val = [] then none else some (afterOf c.plan)
  weighed : 1 ≤ d.plan.weighed.val ∧ d.plan.weighed.val < 2 ^ 31 + 2 ^ 22
  rings : (d.plan.folds.val.map (·.ring)).Sublist [.K, .F, .P26]
  covers : ∀ L ∈ d.plan.lines.val, ∃ f ∈ d.plan.folds.val,
    f.ring = if L.ring = .Bit ∨ L.ring = .K then .K else if ShortRing L.ring then .P26 else .F
  tied : d.refused = false → c.plan.ties.val ≠ [] → c.plan.numbers.val ≠ [] → Tied d ∧ afterOf c.plan + 4 ≤ d.plan.weighed.val
  folded : d.refused = false → ∀ f ∈ d.plan.folds.val, Folded d f
  forms : d.refused = false → ∀ s ∈ d.plan.steps.val, ∀ f ∈ s.form, s.round.val ≤ d.plan.weighed.val
  lines : d.refused = false → ∀ L ∈ d.plan.lines.val, (∀ w ∈ lineWires L, Stays d w d.plan.weighed.val) ∧
    ∀ u ∈ L.public, ∃ s ∈ d.plan.steps.val, s.kind = .Open ∧ s.public = some u ∧ s.round.val ≤ d.plan.weighed.val

/-- After the link. -/
theorem linked_spec [Mode] (h : Good c n) (hn : n < 2 ^ 31) (nb : NoBlind c) (u : c.plan.folds.val = [] ∧ c.plan.link = none) :
    let d := if c.plan.ties.val ≠ [] then link (opening c) else opening c
    Good d (n + 2 ^ 20) ∧ Grown c d ∧ d.plan.own_wires.val = c.plan.nodes.val.length ∧ d.plan.folds.val = [] ∧ NoBlind d ∧
      d.plan.link.map (·.after.val) = (if c.plan.ties.val = [] then none else some (afterOf c.plan)) ∧
      (d.refused = false → c.plan.ties.val ≠ [] → c.plan.numbers.val ≠ [] → Tied d ∧ afterOf c.plan + 4 ≤ reach d) := by
  obtain ⟨i0, k0⟩ : Good (opening c) n ∧ Grown c (opening c) :=
    retag_spec h (s := 0#usize) (word c.plan.nodes.val.length) c.plan.weighed c.plan.link (.inr rfl) h.1.lengths.2.2.2.2.1 id
  have ow : (opening c).plan.own_wires.val = c.plan.nodes.val.length := word_val (by have := h.1.lengths.1; omega)
  by_cases e : c.plan.ties.val = []
  · rw [if_neg (not_not.2 e)]
    exact ⟨i0.mono (by omega) (by omega), k0, ow, u.1, nb, by rw [if_pos e]; exact congrArg _ u.2, fun _ a => absurd e a⟩
  · rw [if_pos e]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := link_spec i0 hn.le nb rfl
    exact ⟨a1, k0.trans a2, by rw [a3.2.1]; exact ow, by rw [a3.2.2]; exact u.1, a4, by rw [if_neg e]; exact a5,
      fun ok _ hn => a6 ok hn⟩

theorem staged (h : Built c n) (ok : c.refused = false) (hr : c.plan.run = false) :
    Staged c (checked (weigh (if c.plan.ties.val ≠ [] then link (opening c) else opening c))) := by
  have hn := h.firm.2
  obtain ⟨g, r, u⟩ := h.ruled ok
  have nb := u.streams hr
  obtain ⟨i1, k1, o1, f1, b1, l1, t1⟩ := linked_spec (c := c) ⟨h.firm.1, fun _ => ⟨g, r, hr, fun G hG => by
    rcases nb G hG with e | e <;> rw [e] <;> rfl⟩⟩ hn (fun _ => nb) u.none
  generalize (if c.plan.ties.val ≠ [] then link (opening c) else opening c) = d at *
  have w1 := reach_le i1.1
  have wv : (weigh d).plan.weighed.val = reach d := word_val (n := reach d) (by omega)
  have wo : (weigh d).refused = false → d.refused = false := fun x => ((need_refused ..).1 x).1
  obtain ⟨i2, k2⟩ : Good (weigh d) (n + 2 ^ 20) ∧ Grown d (weigh d) :=
    retag_spec i1 d.plan.own_wires (word (reach d)) d.plan.link (.inl rfl) i1.1.lengths.2.2.2.2.1 wo
  have b2 : NoBlind (weigh d) := fun x => b1 (wo x)
  obtain ⟨i3, g3, ⟨e1, e2, e3, e4⟩, p3, q1, q2, q3⟩ := checked_spec (i2.mono (Nat.le_succ _) (by omega)) (by omega) (by omega) b2 f1
  generalize checked (weigh d) = z at *
  have w4 : z.plan.weighed.val = reach d := by rw [e2, wv]
  have ok1 (x : z.refused = false) : d.refused = false := wo (g3.refused x)
  have gz := k2.trans g3
  refine ⟨i3.mono (by omega) (by omega), k1.trans gz, by rw [e1]; exact o1, by rw [e3]; exact l1,
    by rw [w4]; exact ⟨le_max_of_le_left (le_max_left ..), by omega⟩, q1, q2, fun x a b => ?_, q3, fun x s hs f hf => ?_, fun x L hL => ?_⟩
  · obtain ⟨t, a⟩ := t1 (ok1 x) a b
    exact ⟨t.mono i1.1 (i1.2 (ok1 x)).1 gz e3, by rw [w4]; exact a⟩
  · rw [w4]
    rcases p3 s hs with hs | e
    · exact round_le_reach (c := d) hs (not_loose (i1.2 (ok1 x)).1 i1.1 hs hf)
    · rw [e] at hf; cases hf
  · rw [e4] at hL
    obtain ⟨c2, r2, -⟩ := i1.2 (ok1 x)
    have F := r2.lines L hL
    rw [w4]
    refine ⟨fun w hw => (Stays.of c2 (b1 (ok1 x)) (F.1 w hw).1 (F.1 w hw).2).mono c2 gz, fun u hu => ?_⟩
    have := F.2.2.2
    split at this
    · obtain ⟨s, hs, e1, e2⟩ := ((this.2.2.2.2 u hu).told (.inl rfl)).2
      exact ⟨s, gz.wider.steps.subset hs, e1, e2, round_le_reach (c := d) hs (by simp [e1])⟩
    · rw [this.2.2.2.2.1] at hu; cases hu

end Refine.SeedEngine.Batch.Full.Closed
