import Refine.SeedEngine.Proof.Full.FirmFirst
import Refine.SeedEngine.Proof.Full.Least
import Refine.SeedEngine.Proof.Full.Sorted
/-! # The calls of sections 10 and 11 keep Firm -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes word_val vec_val snoc_val most most_le le_most vec_nil bare readyOf)
variable {c : Program} {n m : ℕ}
section
variable [M : Mode]

theorem Firm.openParts (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {l : List Wire} (h1 : l ≠ []) (h2 : ∀ x ∈ l, x.val < c.plan.nodes.val.length)
    (U : U32) (after : Usize) (hm : n + (l.length + 2 * (Build.wire c l[0]!).count.val + after.val + 5) ≤ m) :
    Firm (Full.openParts l U after c).2 m := by
  have hh := h.wire (h2 _ (mem_get (List.length_pos_iff.2 h1)))
  have r := h.most_ready h2
  have s := h.sums.2.2.1
  have e : (word (max after.val (most (l.map fun x => (Build.wire c x).ready.val)) + 1)).val = _ := word_val (by omega)
  unfold Full.openParts
  dsimp only
  generalize (Build.Panel c U False ∧ _) = p
  generalize hS : ({ bare _ .Open _ _ U with form := _, slot := _, parts := _ } : Step) = S
  have y := (h.need p).publics_told S
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h1
  refine ((h.need p).told hs ?_ ?_).addRow' ?_ ⟨hh.1, rfl, fun _ => by simp [lone_wires, nats], fun w hw => ?_, ?_, ?_⟩
  · subst hS; show n + (Build.wire c _).count.val + 2 ≤ m; omega
  · subst hS; exact ⟨by show (word _).val ≤ m; omega, hh.2.2.2.1, fun _ _ => by show 0 < (word _).val; omega, rfl⟩
  · show (c.plan.lines.val.map _).sum + (((Build.wire c _).count.val + 1) * ((vec []).val.length + 1) + 0) ≤ m
    rw [vec_nil]; simp only [List.length_nil]; omega
  · rw [line_wires _ _ _ _ _ _ _ _ (by simp at hm ⊢; omega), lone_wires] at hw
    simp only [nats, List.head?_cons, Option.toList, List.map_cons, List.map_nil, List.append_nil, List.tail_cons, List.mem_append,
      List.mem_singleton, List.mem_map] at hw
    rcases hw with rfl | ⟨z, hz, rfl⟩
    · exact h2 _ (by simp)
    · exact h2 _ (by simp [hz])
  · rintro _ ⟨⟩; exact lt_of_eq_of_lt y.2.1 (lt_of_lt_of_eq (Nat.lt_succ_self _) y.1.symm)
  · rintro _ ⟨⟩; exact hh.2.2.2.1
theorem Firm.openDot (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (d : Dot) (a : Option Wire) (U : U32) (after : Usize)
    (hw : ∀ w ∈ d.left.wire :: d.right.wire :: a.toList, w.val < c.plan.nodes.val.length)
    (hm : n + dotCost c d ≤ m) (hr : max n after.val + 1 ≤ m) : Firm (Full.openDot d a U after c).2 m := by
  obtain ⟨x1, -, -, x4, -⟩ := h.wire (hw d.left.wire (by simp))
  have l := lanes_le c d
  have t := h.dotReady_le hw
  have u := word_le (max (dotReady c d a) after.val + 1)
  have s := h.sums.2.2.1
  unfold dotCost at hm
  dsimp only at hm
  have h0 := h.need (Dotted c d a ∧ Build.Panel c U True ∧ Lies c (dotPlace c .Open d a U after))
  have y := h0.publics_told (dotPlace c .Open d a U after)
  refine (h0.told hs (s := dotPlace c .Open d a U after) ?_ ⟨?_, x4, nofun, rfl⟩).addRow' ?_ ⟨x1, rfl, nofun, fun w hx => ?_, ?_, ?_⟩
  · show n + (lanes c d).val + 2 ≤ m
    omega
  · show (word _).val ≤ m
    omega
  · show (c.plan.lines.val.map _).sum + (((lanes c d).val + 1) * ((vec []).val.length + 1) +
      (d.inner.val * d.outer.val + max d.rows.val d.cols.val * d.inner.val * d.outer.val)) ≤ m
    rw [vec_nil]; simp only [List.length_nil]; omega
  · simp only [lineWires, lone_wires, vec_nil, nats, Option.toList_none, Option.toList_some, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
    rcases hx with ⟨z, hz, rfl⟩ | rfl | rfl
    · exact hw z (by simp only [List.mem_cons]; exact .inr (.inr hz))
    all_goals exact hw _ (by simp)
  · rintro _ ⟨⟩; exact lt_of_eq_of_lt y.2.1 (lt_of_lt_of_eq (Nat.lt_succ_self _) y.1.symm)
  · rintro _ ⟨⟩; exact x4
theorem Firm.named (h : Firm c n) (i π : Usize) (hπ : scale * π.val ≤ n) : Firm (Full.named i π c) n :=
  { (h.need _).settle with position := hπ }
theorem Firm.tag (h : Firm c n) (rule : U64) : Firm (Full.tag rule c) n := by
  have := h.small; have := h.lengths; have := h.lines_le
  have h1 := h.relines c.growth.tagged.1.val (fun L => if L.rule.val.testBit 39 then L else { L with rule := L.rule ||| rule }) fun L => by
    split <;> exact ⟨_, _, rfl⟩
  have l1 := later_length c.growth.tagged.1.val (fun L => if L.rule.val.testBit 39 then L else { L with rule := L.rule ||| rule })
    c.plan.lines (by omega)
  have e2 := later_val c.growth.tagged.2.1.val (fun k => { k with rule := k.rule ||| rule }) c.plan.checks (by omega)
  have e3 := later_val c.growth.tagged.2.2.val (fun k => { k with rule := k.rule ||| rule }) c.growth.ahead (by omega)
  have w1 := word_le c.plan.lines.val.length
  have w2 := word_le c.plan.checks.val.length
  have w3 := word_le c.growth.ahead.val.length
  have g := h.grown
  exact { h1 with
    lengths := by simp only [Full.tag, e2, e3, List.length_mapIdx]; omega
    checks := fun k hk => by
      simp only [Full.tag, e2] at hk
      obtain ⟨i, x, hx, rfl⟩ := of_mapIdx hk
      split <;> exact h.checks x hx
    grown := by simp only [Full.tag, e2, e3, l1, List.length_mapIdx]; omega
    ahead := fun k hk => by
      simp only [Full.tag, e3] at hk
      obtain ⟨i, x, hx, rfl⟩ := of_mapIdx hk
      split <;> exact h.ahead x hx
    rounds := by
      refine ⟨h.rounds.1.trans (le_of_eq ?_), h.rounds.2⟩
      refine congrArg (max · _) ?_
      simp only [lastRound, Full.tag, e2]
      rw [map_mapIdx _ _ _ fun i x => by split <;> rfl]
    extra := fun F e => let y := h.extra F e; { y with modes := ⟨y.modes.1, by simp [Full.tag, e2, y.modes.2.1], y.modes.2.2⟩ } }
theorem Firm.early (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (L : View) (ψ : Dot) (μ : Wire) (round : Usize)
    (hw : ∀ w ∈ [μ, L.wire, ψ.left.wire, ψ.right.wire], w.val < c.plan.nodes.val.length)
    (hf : FormRing (node c.plan ψ.left.wire.val).ring)
    (hm : n + (dotCost c ψ + dotCost c (outerDot L ψ μ) + round.val) ≤ m) : Firm (Full.early L ψ μ round c).2 m := by
  have k : 2 * ψ.cols.val + 9 ≤ dotCost c (outerDot L ψ μ) := by simp [dotCost, outerDot]; omega
  have := h.lengths
  unfold Full.early
  dsimp only
  generalize (c.plan.run = true ∧ _) = p
  generalize hS : ({ bare _ .Open _ _ _ with form := _, slot := _, dot := _, inner := _ } : Step) = S
  have y := (h.need p).publics_told S
  have a := (h.need p).told hs (s := S) (by subst hS; show n + ψ.cols.val + 2 ≤ m; omega)
    (by subst hS; exact ⟨by show round.val ≤ m; omega, h.slot, nofun, rfl⟩)
  have e (x) : (snoc c.growth.ahead x).val = c.growth.ahead.val ++ [x] := snoc_val _ (by omega)
  exact { a with
    lengths := by have := a.lengths; simp only [e, List.length_append, List.length_singleton]; omega
    grown := by
      have := a.grown
      simp only [e, List.length_append, List.length_singleton, Build.told_growth, Build.need_growth] at this ⊢; omega
    ahead := fun x hx => by
      simp only [e] at hx
      refine (List.mem_append.1 hx).elim (a.ahead x) fun o => ?_
      rw [List.mem_singleton.1 o]
      exact ⟨lt_of_eq_of_lt y.2.2.2 (lt_of_lt_of_eq (Nat.lt_succ_self _) y.2.2.1.symm), rfl, rfl, hw, hf⟩ }
theorem Firm.packed (h : Firm c n) (on : Bool) : Firm { c with packs := on } n := { h with }
theorem Firm.lateAt (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (e t : Usize) (on : Bool) (he : e.val < c.growth.ahead.val.length) {after : ℕ}
    (u : t.val ≤ max after n)
    (hm : n + (dotCost c c.growth.ahead.val[e.val]!.inner + dotCost c c.growth.ahead.val[e.val]!.dot + after) ≤ m) :
    Firm (Full.lateAt e t on c).2 m := by
  obtain ⟨a1, a2, a3, a4, -⟩ := h.ahead _ (mem_get he)
  obtain ⟨s1, s2, -, -, -, s3⟩ := h.steps _ (mem_get a1)
  have s := h.sums.2.2.1
  have h0 := (((h.kept he).atSlot s2).packed on).need (c.growth.ahead.val[e.val]!.kept = false ∧ c.growth.ahead.val[e.val]!.«name» = c.«name».1)
  unfold Full.lateAt
  dsimp only
  generalize c.growth.ahead.val[e.val]! = a at *
  have k : 2 * a.dot.outer.val + 2 * (a.dot.inner.val * a.dot.outer.val) + 9 ≤ dotCost c a.dot := by simp [dotCost, a2, a3]; omega
  have h1 := h0.keepDot (m := n + dotCost c a.inner + after + 1) (by omega) a.inner c.plan.parties.preparers t ⟨a4 _ (by simp), a4 _ (by simp)⟩
    (by show n + dotCost c a.inner ≤ _; omega) (by omega)
  obtain ⟨g1, g2, g3⟩ := h0.keepDot_grows a.inner c.plan.parties.preparers t
  refine ((h1.atSlot h.slot).packed c.packs).addRow hs ?_ ⟨.inl (.inl (.inr (.inl rfl))), rfl, nofun, fun w hx => ?_, fun x hx => ?_, ?_⟩
  · show _ + (a.dot.outer.val + 1) * ((vec []).val.length + 1) +
      (a.dot.inner.val * a.dot.outer.val + max a.dot.rows.val a.dot.cols.val * a.dot.inner.val * a.dot.outer.val) ≤ m
    rw [vec_nil, a2, a3]; simp only [List.length_nil, max_self, one_mul]; omega
  · simp only [lineWires, lone_wires, vec_nil, nats, Option.toList_none, Option.toList_some, List.map_nil, List.map_cons, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    refine lt_of_lt_of_eq ?_ g1.symm
    rcases hx with rfl | rfl | rfl
    · exact (a4 _ (by simp)).trans_le (Nat.le_add_right ..)
    · exact (a4 _ (by simp)).trans_le (Nat.le_add_right ..)
    · exact lt_of_eq_of_lt g3 (Nat.lt_succ_self _)
  · exact lt_of_lt_of_eq (Nat.lt_succ_of_lt (s3 x hx)) g2.symm
  · rintro _ ⟨⟩; exact s2
theorem Firm.early_round (h : Firm c n) {e : ℕ} (he : e < c.growth.ahead.val.length) :
    (step c.plan c.growth.ahead.val[e]!.place.val).round.val ≤ n := (h.steps _ (mem_get (h.ahead _ (mem_get he)).1)).1
theorem Firm.late (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (e after : Usize) (he : e.val < c.growth.ahead.val.length)
    (hm : n + (dotCost c c.growth.ahead.val[e.val]!.inner + dotCost c c.growth.ahead.val[e.val]!.dot + after.val) ≤ m) :
    Firm (Full.late e after c).2 m :=
  late_at e after c ▸ h.lateAt hs e _ _ he ((word_le _).trans (max_le_max le_rfl (h.early_round he))) hm
end
theorem Firm.grow (h : Firm c n) : Firm (Full.grow c).2 n := by
  have h1 : Firm (tested (Full.place (Full.settle c))) n := h.settle.place.need _
  unfold Full.grow
  dsimp only
  split
  · exact h1
  rename_i ok
  have ok : (tested (Full.place (Full.settle c))).refused = false := by simpa using ok
  have R : lastRound (tested (Full.place (Full.settle c))).plan < 256 := ((Build.need_refused ..).1 ok).2.2.2.2.2.2
  generalize tested (Full.place (Full.settle c)) = d at *
  have := h1.small; have := h1.lengths; have := h1.steps_le; have := h1.regions_le; have := h1.grown
  have w : (word d.plan.steps.val.length).val = _ := word_val (by omega)
  have w2 := word_le d.plan.nodes.val.length
  have w3 := word_le d.plan.regions.val.length
  have e : (filed d.plan (lastRound d.plan)).val = _ := vec_val (by simp; omega)
  exact { h1 with
    grown := by simp only [w]; omega
    rounds := by
      simp only [w, e, List.length_map, List.length_range', List.map_map]
      refine ⟨le_max_left .., fun p hp => ⟨(h1.steps _ (mem_get hp)).2.2.2.1 ok, le_most (List.mem_append_left _ (List.mem_map_of_mem (mem_get hp)))⟩,
        List.map_congr_left fun r _ => ?_⟩
      have l := List.length_filter_le (fun p => decide ((step d.plan p).round.val = r)) (List.range d.plan.steps.val.length)
      simp only [Function.comp, List.length_range] at l ⊢
      rw [vec_val (by simp only [List.length_map]; omega), nats, List.map_map]
      refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
      exact word_val (by have := List.mem_range.1 (List.mem_filter.1 hp).1; omega) }

end Refine.SeedEngine.Batch.Full
