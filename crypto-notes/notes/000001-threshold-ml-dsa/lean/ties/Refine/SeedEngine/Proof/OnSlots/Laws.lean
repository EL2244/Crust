import Refine.SeedEngine.Statement.OnSlots
import Refine.SeedEngine.Proof.Run.Send
import Refine.SeedEngine.Proof.Run.Take
import Refine.SeedEngine.Proof.Run.Slots
import Refine.SeedEngine.Proof.Check
import Refine.SeedEngine.Proof.Check.Spread
/-! # Plans with parts and claims by slot: facts on rings -/
noncomputable section
namespace Refine.SeedEngine.Batch.OnSlots.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {r : run.Run} {x : Party} {P : Plan} {f : Folds}

theorem basic (h : Runnable P) : Basic P := ⟨h.plain, h.draw, h.readers, h.batch.1⟩
theorem spread (h : Runnable P) (hf : f ∈ P.folds.val) (c : BySlot f) : Check.Slots.SpreadOk P f ∧ Slots.SlotsOk P f := by
  have := h.rings f hf
  rwa [if_pos c] at this
theorem single (h : Runnable P) (hf : f ∈ P.folds.val) (c : ¬ BySlot f) : Check.OnOk P f ∧ BlindsOk P f ∧
    ∀ n, f.ring = .L n → f.whole.val = [] ∧ (f.further.val = [] ∨ f.further.val.length + 1 = P.terms.slots.val) := by
  have := h.rings f hf
  rwa [if_neg c] at this
theorem no_link (h : Runnable x.plan) (R : Runs r x) : x.link = none ∧ r.link = none := by
  obtain ⟨a, b⟩ := R.link
  have e : x.link = none := Option.eq_none_iff_forall_ne_some.2 fun y e => by simpa [h.batch.2.1] using (b y e).1
  rw [e] at a
  generalize r.link = l at a
  cases a
  exact ⟨e, rfl⟩
theorem no_gaps (h : Runnable P) (ring : Ring) : ¬ ∃ t, GapIn P ring t := fun ⟨t, g, _⟩ => by simp [h.batch.2.2] at g
theorem held_one (c : ¬ BySlot f) {l d σ} : Holding P f l d σ ↔ Check.Claims P f l d σ := by rw [Holding, if_pos (not_not.1 c)]
theorem held_all (c : BySlot f) {l d σ} : Holding P f l d σ ↔ Check.Slots.Holds P f l d σ.all := by rw [Holding, if_neg c]
theorem widened {R : Type} [CommRing R] {C : Check.Checks R} (c : Check.FoldsOn P f C) :
    (∃ g, Check.FoldsOk C P { f with further := g }) ∧ f.further.val.length < P.terms.slots.val ∧ (f.last.isSome → f.further.val = []) := by
  unfold Check.FoldsOn at c
  split at c <;> rename_i b
  · refine ⟨⟨f.further, c⟩, c.further.1, fun l => ?_⟩
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 l
    have := c.last
    rw [e] at this
    exact absurd b this.1
  · obtain ⟨⟨g, c⟩, e, -⟩ := c
    exact ⟨⟨g, c⟩, by have := c.further.1; rw [e]; simp; omega, fun _ => e⟩
/-- The facts on levels and Open in a ring with one claim. -/
theorem facts (h : Runnable P) (hf : f ∈ P.folds.val) (one : ¬ BySlot f) : (f.levels.val.length = f.blocks.val.length ∧
    (∀ l < f.blocks.val.length, let p := (nats f.levels.val)[l]!
      p < P.steps.val.length ∧ (step P p).ring = f.ring ∧ (step P p).count.val = 2 * Check.blocks f l - 2) ∧
    ∀ a ∈ f.last, f.blocks.val ≠ [] ∧ a.2.val < P.steps.val.length ∧ (step P a.2.val).ring = f.ring ∧ (step P a.2.val).count.val = 1 ∧
      P.weighed.val + f.blocks.val.length < (step P a.2.val).round.val) ∧
    f.further.val.length < P.terms.slots.val ∧ (f.last.isSome → f.further.val = []) ∧ (f.ring = .Six ∨ f.ring = .Large6 → f.further.val = []) := by
  obtain ⟨⟨-, -, c⟩, -, more⟩ := single h hf one
  have sl := h.plain.slots_bounds
  have gen {R : Type} [CommRing R] (C : Check.Checks R) {g} (c : Check.FoldsOk C P { f with further := g }) (e : f.ring = C.whole) :
      f.levels.val.length = f.blocks.val.length ∧ (∀ l < f.blocks.val.length, let p := (nats f.levels.val)[l]!
        p < P.steps.val.length ∧ (step P p).ring = f.ring ∧ (step P p).count.val = 2 * Check.blocks f l - 2) ∧
      ∀ a ∈ f.last, f.blocks.val ≠ [] ∧ a.2.val < P.steps.val.length ∧ (step P a.2.val).ring = f.ring ∧ (step P a.2.val).count.val = 1 ∧
        P.weighed.val + f.blocks.val.length < (step P a.2.val).round.val := by
    refine ⟨c.levels.1, fun l hl => ?_, fun a ha => ?_⟩
    · obtain ⟨⟨a, -, b, d, -⟩, -⟩ := c.levels.2.2 l hl
      exact ⟨a, b.trans e.symm, d⟩
    · have := c.last
      dsimp only at this
      rw [ha] at this
      obtain ⟨a, -, ⟨b, -, d, g, -⟩, k⟩ := this
      exact ⟨a, b, d.trans e.symm, g, (show f.weighed = P.weighed from c.levels.2.1 h.batch.1) ▸ k⟩
  rcases h.plain.rings_whole (x := f.ring) (List.mem_map_of_mem hf) with e | e | ⟨n, e, -, n2⟩ | e | e | e <;> rw [e] at c
  · obtain ⟨⟨g, a⟩, b, d⟩ := widened c
    exact ⟨gen _ a e, b, d, by simp [e]⟩
  · obtain ⟨⟨g, a⟩, b, d⟩ := widened c
    exact ⟨gen _ a e, b, d, by simp [e]⟩
  · have w : (Check.Wide.checkL n.val).whole = f.ring := by
      have : zRing n.val = .Z n := zRing_self n (by omega)
      rw [e]; exact congrArg program.Ring.L (program.Ring.Z.inj this)
    refine ⟨⟨c.levels.1, fun l hl => ?_, fun a ha => ?_⟩, ?_, fun l => ?_, by simp [e]⟩
    · obtain ⟨⟨a, -, b, d, -⟩, -⟩ := c.levels.2.2 l hl
      exact ⟨a, b.trans w, d⟩
    · obtain ⟨-, ⟨b, -, d, g, -⟩, k⟩ := c.last a ha
      have := c.ring.last
      rw [ha] at this
      exact ⟨this.1, b, d.trans w, g, k⟩
    · rcases (more n e).2 with a | a
      · rw [a]; simp; omega
      · omega
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 l
      have := c.ring.last
      rw [ha] at this
      exact this.2.1
  · exact ⟨gen _ (g := f.further) c.1 e, c.1.further.1, fun _ => c.2, fun _ => c.2⟩
  · obtain ⟨⟨g, a⟩, b, d⟩ := widened c
    exact ⟨gen _ a e, b, d, by simp [e]⟩
  · exact ⟨gen _ (g := f.further) c.1 e, c.1.further.1, fun _ => c.2.1, fun _ => c.2.1⟩
theorem levels_len (h : Runnable P) (hf : f ∈ P.folds.val) : f.levels.val.length = f.blocks.val.length := by
  by_cases c : BySlot f
  exacts [(spread h hf c).2.levels.1, (facts h hf c).1.1]
theorem ringIn (h : Runnable P) (hf : f ∈ P.folds.val) (one : ¬ BySlot f) : Verdict.RingIn P f := by
  obtain ⟨-, a, b, c⟩ := facts h hf one
  obtain ⟨ok, bl, more⟩ := single h hf one
  have t := bl.1
  have p := bl.2.1
  rw [if_neg (no_gaps h _), Nat.add_zero] at t
  refine ⟨h.plain, ok.1, bl, ⟨a, by split_ifs at t <;> omega, ?_⟩, fun n e => ⟨(more n e).2, ?_⟩, c⟩
  · rw [if_neg (no_gaps h _), Nat.sub_zero, t, Check.testedCount]
    split_ifs with l
    · rw [b l]; rfl
    · simp
    · simp
  · split_ifs at t with l
    · exact .inl (by rw [b l]; rfl)
    · omega
    · exact .inr t
theorem sited (h : Runnable x.plan) (R : Runs r x) (hf : f ∈ x.plan.folds.val) (c : BySlot f) : Slots.Sited r f.ring := by
  have ep := R.fixed.1
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ c
  have k := ((spread h hf c).1.each a ha).2
  refine ⟨?_, ep ▸ h.plain.terms, ep ▸ R.fixed.2.2.2.2, by rw [ep, R.fixed.2.1]; exact me_lt h.plain R,
    fun n e => ep ▸ (Verdict.powers h.plain R hf e).2.2⟩
  split at k <;> rename_i e
  exacts [.inl e, .inr (.inl e), .inr (.inr ⟨_, e, k.1, k.2.1⟩), k.elim]

theorem batch_law (W : Words64) (h : Runnable x.plan) (hf : f ∈ x.plan.folds.val) {s} (S : Stands x.plan s x.mem) (st t i u σ j)
    (there : RowsThere x f) (G : Gives st t i) (e : batch x f t i = some (σ, j)) :
    check.Claim.batch x.plan f s st u ⦃ c st' => Holding x.plan f 0 c σ ∧ Gives st' t j ⦄ := by
  unfold RowsThere at there
  unfold batch at e
  by_cases c : BySlot f
  · rw [if_pos c] at there e
    obtain ⟨⟨all, j2⟩, e1, q⟩ := Option.map_eq_some_iff.1 e
    cases q
    simp only [held_all c]
    exact ((Check.Slots.Proof.spread_holds W).2.2 _ f (spread h hf c).1 s _ S).1 st t i u all _ there G e1
  · rw [if_neg c] at there e
    simp only [held_one c]
    exact (checkedOn_holds W _ h.plain f (List.mem_append_left _ hf) (single h hf c).1 s _ S).1 st t i u σ j there G e
theorem fold_law (W : Words64) (h : Runnable x.plan) (hf : f ∈ x.plan.folds.val) {s} (S : Stands x.plan s x.mem) (l : Usize) (d σ)
    (hl : l.val < f.blocks.val.length) (H : Holding x.plan f l.val d σ) (g : GroupsThere x f l.val) (st t i o j)
    (k : Check.KeptThere x.plan f x.mem l.val) (G : Gives st t i) (e : foldAt x f l.val t i σ = some (o, j)) :
    check.Claim.fold d x.plan f s l st ⦃ b c' st' => Gives st' t j ∧ match o with
      | some σ' => b = true ∧ Holding x.plan f (l.val + 1) c' σ'
      | none => b = false ∧ c' = d ⦄ := by
  unfold GroupsThere at g
  unfold foldAt at e
  by_cases c : BySlot f
  · rw [if_pos c] at g e
    obtain ⟨⟨o2, j2⟩, e1, q⟩ := Option.map_eq_some_iff.1 e
    cases q
    refine spec_mono ((((Check.Slots.Proof.spread_holds W).2.2 _ f (spread h hf c).1 s _ S).2.1 l d _ hl ((held_all c).1 H) g).2.2
      st t i _ _ k G e1) ?_
    rintro ⟨b, c', st'⟩ ⟨a, m⟩
    cases o2
    exacts [⟨a, m⟩, ⟨a, m.1, (held_all c).2 m.2⟩]
  · rw [if_neg c] at g e
    refine spec_mono (((checkedOn_holds W _ h.plain f (List.mem_append_left _ hf) (single h hf c).1 s _ S).2.1 l d σ hl ((held_one c).1 H) g).2
      st t i o j k G e) ?_
    rintro ⟨b, c', st'⟩ ⟨a, m⟩
    cases o
    exacts [⟨a, m⟩, ⟨a, m.1, (held_one c).2 m.2⟩]

end Refine.SeedEngine.Batch.OnSlots.Proof
