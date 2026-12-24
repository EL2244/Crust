import Refine.SeedEngineFirm.Proof.Honest.Rows.Inputs
import Refine.SeedEngineFirm.Proof.Honest.Hands.Told
import Refine.SeedEngineFirm.Proof.Honest.Track.Zero
/-! # The claims of both mirrors add up to those of the run -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Account (Each Adds Tri PartsIn linAdds)
open Track (Sited small_facts whole_facts entry_eq ring_small ring_whole lanes_small)
open Slots (TestOk LineOk)
open Refine.SeedEngine.Batch.Check.Proof (dot_getD dot_append error_eq dotPlain)
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P : Plan} {t : Test} {y : Tri → Mem} {x : Mem}

/-- All that the claims of a test read adds up. -/
structure Adding (C : Field R T) (P : Plan) (t : Test) (y : Tri → Mem) : Prop where
  lines : ∀ i ∈ order t, (line P i).form.products.val = [] ∧ (∀ w ∈ rowWires (line P i), Each Adds fun l => lanesIn C (line P i) ((y l).points w)) ∧
    ∀ u ∈ (line P i).public, ∀ n, Adds fun l => (lanesIn C (line P i) ((y l).publics u.val)).getD n 0
  masks : ∀ a ∈ t.lasts.val, Adds fun l => head C (y l) a.mask
  kept : ∀ k < t.levels.val.length, ∀ n, Adds fun l => (C.values (keptAt P (y l) (nats t.levels.val)[k]!)).getD n 0
section
variable (L : Sited C pt slot P) (ht : TestOk C P t) (S : Adding C P t y)
include L ht S
theorem claim_adds (w : List R) (s : ℕ) : PartsIn Adds fun l => claim C P t (y l) w true s noVecs := by
  have pl {i} (hi : i ∈ order t) (n) : Adds fun l => plain (ringOf C (line P i)) (y l) (line P i) n := by
    obtain ⟨-, a, b⟩ := S.lines i hi
    simp only [plain, entry_eq L]
    refine linAdds.sub (linAdds.sub ?_ ?_) ?_
    · cases e : (line P i).form.linear
      exacts [linAdds.zero, (a _ (row_linear e)).getD linAdds.zero n]
    · cases e : (line P i).wire
      exacts [linAdds.zero, (a _ (row_wire e)).getD linAdds.zero n]
    · cases e : (line P i).public
      exacts [linAdds.zero, b _ e n]
  have small (l) (hl : l ∈ smalls C P t w) : l.1.ring ≠ C.whole ∧ l.1.slot ≠ none ∧ l.1.form.products.val = [] ∧
      (∀ a ∈ rowWires l.1, Each Adds fun i => C.lanes ((y i).points a)) ∧ ∀ n, Adds fun j => plain (C.on l.1) (y j) l.1 n := by
    obtain ⟨i, -, e, m, r, -, a, ea, -⟩ := small_facts L ht hl
    exact ⟨r, by simp [ea], e ▸ (S.lines i m).1, fun a ha => by simpa only [← e, lanes_small r] using (S.lines i m).2.1 a (e ▸ ha),
      ring_small r ▸ e ▸ pl m⟩
  have whole (l) (hl : l ∈ wholes C P t w) : l.1.form.products.val = [] ∧ ∀ n, Adds fun j => plain C.toChecks (y j) l.1 n := by
    obtain ⟨i, -, e, m, r, -⟩ := whole_facts L ht hl
    exact ⟨e ▸ (S.lines i m).1, ring_whole r ▸ e ▸ pl m⟩
  have sum {α : Type} (A : List α) {f : Tri → α → R} (h : ∀ a ∈ A, Adds (f · a)) : Adds fun i => (A.map (f i)).sum :=
    (Each.const A).sum linAdds (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)
  have m {α : Type} {l : α} {A : List α} {q} (h : l ∈ A.filter q) := List.mem_of_mem_filter h
  simp only [PartsIn, claim, not_true, and_false, if_false]
  refine ⟨fun i => List.flatMap_eq_nil_iff.2 fun l hl => ?_, (Each.flatMap_const _ fun l hl => ?_).append ((Each.flatMap_const _ fun l hl => ?_).append
    ((Each.flatMap_const _ fun l hl => ?_).append (Each.map_const _ fun a ha => S.masks a (m ha)))), (Each.flatMap_const _ fun l hl => ?_).append
    ((Each.flatMap_const _ fun l hl => ?_).append ((Each.flatMap_const _ fun l hl => ?_).append (Each.map_const _ fun _ _ => linAdds.zero))), ?_⟩
  · split at hl
    exacts [absurd hl List.not_mem_nil, by simp [lefts, (small l (m hl)).2.2.1]]
  · refine Each.flatMap_const _ fun a ha => ?_
    obtain ⟨a1, a2⟩ := row_star (L := l.1) (a := a) (by simpa using ha)
    obtain ⟨n, hn⟩ := ((small l (m hl)).2.2.2.1 _ a2).length
    simp only [hn]
    exact Each.map_const _ fun b _ => linAdds.sum _ fun i _ => linAdds.mul _ (linAdds.mul _ (((small l (m hl)).2.2.2.1 _ a1).getD linAdds.zero _))
  · simpa only [lefts, (whole l (m hl)).1, List.flatMap_nil] using Each.nil
  · exact Each.flatMap_const _ fun d e => Each.map_const _ fun n _ => linAdds.sum _ fun _ _ =>
      linAdds.mul _ (Hold.each_side ((small l (m hl)).2.2.2.1 _ (row_dot (by simpa using e) _).1) linAdds ..)
  · exact Each.flatMap_const _ fun a ha => (small l (m hl)).2.2.2.1 _ (row_star (by simpa using ha)).2
  · simpa only [rights, (whole l (m hl)).1, List.flatMap_nil] using Each.nil
  · exact Each.flatMap_const _ fun d e => Each.map_const _ fun n _ => linAdds.sum _ fun _ _ =>
      linAdds.mul _ (Hold.each_side ((small l (m hl)).2.2.2.1 _ (row_dot (by simpa using e) _).2) linAdds ..)
  simp only [List.sum_append]
  refine linAdds.neg (linAdds.add (sum _ fun l hl => ?_) (sum _ fun l hl => ?_))
  · obtain ⟨r, sl, p, wd, pl⟩ := small l hl
    simp only [Slots.small_at _ _ _ sl]
    refine linAdds.add (linAdds.add (sum _ fun a ha => linAdds.ite _ (linAdds.sum _ fun i _ => linAdds.mul _ ?_) linAdds.zero) (linAdds.ite _ ?_ linAdds.zero))
      (linAdds.ite _ ?_ linAdds.zero)
    · simp only [entry, show l.1.ring = (C.on l.1).small from rfl, if_true]
      exact (wd _ (row_part ha)).getD linAdds.zero i
    · refine linAdds.ite _ (linAdds.sum _ fun i _ => linAdds.mul _ ?_) linAdds.zero
      split
      · next k =>
        have : l.1.form.star = none := by simpa [p] using k.2
        simpa only [row, p, this, List.map_nil, List.sum_nil, zero_add, Option.elim_none, add_zero] using pl i
      · exact pl i
    · unfold dotPlain
      cases l.1.dot with
      | none => exact linAdds.zero
      | some d =>
        simp only [Option.elim_some, overLanes]
        exact linAdds.sum _ fun _ _ => linAdds.sum _ fun _ _ => linAdds.mul _ (linAdds.sum _ fun _ _ => linAdds.mul _ (pl _))
  · unfold linearIn
    cases l.1.slot with
    | none => exact linAdds.mul _ ((whole l hl).2 _)
    | some a => exact linAdds.ite _ (linAdds.sum _ fun _ _ => linAdds.mul _ ((whole l hl).2 _)) linAdds.zero
omit L ht S in
theorem next_apart {p : Check.Parts R} (h : p.xs = []) (b a kept z) : p.next C.toChecks b a kept z = p.next C.toChecks b false kept z := by
  have z (b : ℕ) : upto 0 b = 0 := by unfold upto; rcases b with _ | b <;> simp
  cases a <;> simp [Check.Parts.next, Check.Parts.near, h, z]
theorem after_adds {τ k} (hk : k ≤ t.levels.val.length) {cs : Tri → List (Check.Parts R)} (e : ∀ l, afterOf C P t (y l) true τ k = some (cs l)) :
    Each (PartsIn Adds) cs ∧ ∀ l, (cs l).length = P.terms.slots.val := by
  induction k generalizing cs with
  | zero =>
    simp only [afterOf, firstOf, Option.map_eq_some_iff] at e
    obtain ⟨w, ew, -⟩ := e .one
    simp only [ew, Option.some.injEq, exists_eq_left'] at e
    exact (funext e : _ = cs) ▸ ⟨Each.map_const _ fun s _ => claim_adds L ht S .., fun _ => by simp⟩
  | succ k ih =>
    simp only [afterOf, foldOf, Option.bind_eq_some_iff, Option.join_eq_some_iff, Option.map_eq_some_iff] at e
    choose σ e1 e2 using e
    obtain ⟨h, len⟩ := ih (by omega) e1
    obtain ⟨z, ez, -⟩ := e2 .one
    simp only [ez, Option.some.injEq, exists_eq_left', Option.ite_none_left_eq_some] at e2
    rw [← (funext fun l => (e2 l).2 : _ = cs)]
    refine ⟨Hold.each_mapIdx h fun s p hp => ?_, fun l => by simp [nextOf, len]⟩
    simp only [next_apart (hp.1 _)]
    refine hp.next linAdds _ _ (fun i => ?_) _
    split
    exacts [S.kept k hk i, linAdds.zero]
end
theorem after_still (h : Sees P P t x x) {views c k σ} (e : Slots.after C P t x views c true k = some σ) (n : ∀ i < k,
    ∀ a ∈ (C.draw (Slots.coins t views c (i + 1)) 1 0).map (·.1.getD 0 0), ¬ SeedEngine.Meets C.nodes a) :
    ∃ cs, afterOf C P t x true (Slots.coins t views c) k = some cs ∧ σ = still cs := by
  induction k generalizing σ with
  | zero =>
    rw [Slots.after, first_seen h] at e
    obtain ⟨cs, a, b⟩ := Option.map_eq_some_iff.1 e
    exact ⟨cs, a, b.symm⟩
  | succ k ih =>
    obtain ⟨σ', e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨cs, a, rfl⟩ := ih e1 fun i hi => n i (by omega)
    rw [show (fun a : Option (Claims R) × ℕ => a.1.getD (still cs)) = (·.getD (still cs)) ∘ (·.1) from rfl, ← Option.map_map, fold_still] at e2
    have n := n k (by omega)
    rw [afterOf, a, Option.bind_some]
    unfold foldOf at e2 ⊢
    cases q : C.draw (Slots.coins t views c (k + 1)) 1 0 <;> rw [q] at e2 n
    · cases e2
    simp only [Option.map_some, n _ rfl, if_false] at e2 ⊢
    exact ⟨_, rfl, (Option.some.inj e2).symm⟩
theorem after_stars (h : t.blocks.val ≠ []) (τ k) : afterOf C P t x true τ k = afterOf C P t x false τ k := by
  have : ∀ w s now, claim C P t x w true s now = claim C P t x w false s now := fun w s now => by
    have : smallAt C P t x true s = smallAt C P t x false s := funext fun l => by simp only [smallAt, Slots.InRows, h, false_and]
    simp only [claim, this, h, false_and]
  induction k with
  | zero => simp only [afterOf, firstOf, this]
  | succ k ih => simp only [afterOf, ih]
/-- With no level, the stars count in Z or stand apart, and the error is the same. -/
theorem claim_stars (L : Sited C pt slot P) (ht : TestOk C P t) (h : t.blocks.val = []) (pl : ∀ i ∈ order t, (line P i).form.products.val = [] ∧
    ∀ a ∈ (line P i).form.star, ∃ p, (C.lanes (x.points a.2.val)).length = 256 * p) (w s) :
    (claim C P t x w false s noVecs).error C.toChecks = (claim C P t x w true s noVecs).error C.toChecks := by
  rw [error_eq _ (by simp [claim, h]), error_eq _ (by simp [claim, h])]
  simp only [claim, h, if_true, not_true, and_false, if_false, Bool.false_eq_true, not_false_iff, and_self, List.flatMap_nil, List.nil_append, List.sum_append]
  rw [dot_append (flat_length _ fun l _ => Slots.star_lengths ..), Check.Proof.dot_flatMap _ _ _ fun l => Slots.star_lengths ..]
  have : ((smalls C P t w).map (smallAt C P t x false s)).sum = ((smalls C P t w).map (smallAt C P t x true s)).sum +
      (((smalls C P t w).filter (Check.inSlot s)).map fun l => dot (starLefts C x.points l) (starRights C.toChecks x.points l)).sum := by
    have f (A : List (Line × List R)) (g : Line × List R → R) : ((A.filter (Check.inSlot s)).map g).sum = (A.map fun l => if Check.inSlot s l then g l else 0).sum := by
      induction A with
      | nil => rfl
      | cons a A ih => rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]; split <;> simp
    rw [f, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun l hl => ?_)
    obtain ⟨i, -, e, m, -, ok, a, ea, -⟩ := small_facts L ht hl
    obtain ⟨p1, p2⟩ := e ▸ pl i m
    rw [Slots.small_at _ _ _ (by simp [ea]), Slots.small_at _ _ _ (by simp [ea])]
    split
    swap
    · simp
    suffices Slots.ownRows C t x false l = Slots.ownRows C t x true l + dot (starLefts C x.points l) (starRights C.toChecks x.points l) by rw [this]; ring
    rw [Track.dot_star p2]
    unfold Slots.ownRows
    cases q : l.1.form.star with
    | none => simp [Slots.InRows, q]
    | some u =>
      simp only [Track.undotted ok (.inr (by simp [q])), if_true, Slots.InRows, h, q, p1, row, ← Finset.sum_add_distrib, ← mul_add]
      simp
      rfl
  rw [this]; ring
/-- A claim with no products has none after a level. -/
theorem after_bare {τ k st cs s} (e : afterOf C P t x st τ k = some cs) (h : ∀ w, (claim C P t x w st s noVecs).xs = [] ∧ (claim C P t x w st s noVecs).xw = []) :
    ∀ p ∈ cs[s]?, p.xs = [] ∧ p.xw = [] := by
  induction k generalizing cs with
  | zero =>
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 e
    intro p hp
    simp only [Option.mem_def, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.getElem_range] at hp
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := hp
    exact h _
  | succ k ih =>
    simp only [afterOf, foldOf, Option.bind_eq_some_iff, Option.join_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_left_eq_some, Option.some.injEq] at e
    obtain ⟨σ, e1, z, -, -, rfl⟩ := e
    intro p hp
    simp only [Option.mem_def, nextOf, List.getElem?_mapIdx, Option.map_eq_some_iff] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨a, b⟩ := ih e1 q hq
    have z (b : ℕ) : upto 0 b = 0 := by unfold upto; rcases b with _ | b <;> simp
    rw [next_apart a]
    simp [Check.Parts.next, Check.Parts.size, Check.Parts.near, Check.Parts.far, a, b, z]

end Refine.SeedEngineFirm.Honest.Rows
