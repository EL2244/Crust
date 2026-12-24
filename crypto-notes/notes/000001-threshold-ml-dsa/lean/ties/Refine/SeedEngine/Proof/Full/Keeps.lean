import Refine.SeedEngine.Proof.Full.Inv
/-! # The stages of the calls of runs keep Firm -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec Makes word_val vec_val snoc_val most_le vec_nil)
variable {c : Program} {n m : ℕ}

section
variable [M : Mode]
theorem later_val {α : Type} (k : ℕ) (f : α → α) (v : alloc.vec.Vec α) (h : v.val.length < 2 ^ 32) :
    (later k f v).val = v.val.mapIdx fun i x => if k ≤ i then f x else x := vec_val (by simpa using h)
theorem later_length {α : Type} (k : ℕ) (f : α → α) (v : alloc.vec.Vec α) (h : v.val.length < 2 ^ 32) :
    (later k f v).val.length = v.val.length := by simp [later_val k f v h]
/-- Lines may change their names and rules. -/
theorem Firm.relines (h : Firm c n) (k : ℕ) (f : Line → Line) (hf : ∀ L, ∃ a b, f L = { L with «name» := a, rule := b }) :
    Firm { c with plan.lines := later k f c.plan.lines } n := by
  have l : c.plan.lines.val.length < 2 ^ 32 := by have := h.lines_le; have := h.small; omega
  have g (i : ℕ) (L : Line) : ∃ a b, (if k ≤ i then f L else L) = { L with «name» := a, rule := b } := by
    split
    · exact hf L
    · exact ⟨_, _, rfl⟩
  refine h.withLines _ (later_length k f _ l).ge ?_ (fun L hL => ?_) ?_
  · rw [later_val k f _ l, map_mapIdx _ _ _ fun i L => by obtain ⟨a, b, e⟩ := g i L; rw [e]; rfl]
    exact h.sums.2.2.1
  · rw [later_val k f _ l] at hL
    obtain ⟨i, x, hx, rfl⟩ := of_mapIdx hL
    obtain ⟨a, b, e⟩ := g i x
    rw [e]; exact h.lines x hx
  · rw [later_val k f _ l, map_mapIdx _ _ _ fun i L => by obtain ⟨a, b, e⟩ := g i L; rw [e]; rfl]
    exact h.stars
theorem Firm.recover (h : Firm c n) {v : alloc.vec.Vec Bool} (hl : v.val.length ≤ c.plan.lines.val.length) :
    Firm { c with growth.covered := v } n := { h with grown := ⟨hl, h.grown.2⟩ }
theorem Firm.settle_lengths (h : Firm c n) : (settle c).plan.lines.val.length = c.plan.lines.val.length ∧
    (settle c).growth.covered.val.length = c.plan.lines.val.length := by
  have := h.lines_le; have := h.small; have := h.grown.1
  refine ⟨later_length _ _ _ (by omega), ?_⟩
  show (vec (c.growth.covered.val ++ _)).val.length = _
  rw [vec_val (by simp; omega)]; simp; omega
theorem Firm.settle (h : Firm c n) : Firm (settle c) n :=
  ((h.relines c.growth.covered.val.length (fun L => { L with «name» := c.«name».1 }) fun _ => ⟨_, _, rfl⟩).recover
    (h.settle_lengths.2.trans h.settle_lengths.1.symm).le).need _
theorem Firm.covered (h : Firm c n) {l : List Bool} (hl : l.length = c.growth.covered.val.length) :
    Firm { c with growth.covered := vec l } n := by
  have := h.lines_le; have := h.small; have := h.grown.1
  exact h.recover (by rw [vec_val (by omega)]; omega)
theorem Firm.kept (h : Firm c n) {e : ℕ} (he : e < c.growth.ahead.val.length) :
    Firm { c with growth.ahead := vec (c.growth.ahead.val.set e { c.growth.ahead.val[e]! with kept := true }) } n := by
  have := h.lengths; have := h.small; have := h.grown
  have v : (vec (c.growth.ahead.val.set e { c.growth.ahead.val[e]! with kept := true })).val = _ := vec_val (by simp; omega)
  exact { h with
    lengths := by simp only [v, List.length_set]; omega
    grown := by simp only [v, List.length_set]; omega
    ahead := fun a ha => by
      simp only [v] at ha
      rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · exact h.ahead a ha
      · exact h.ahead c.growth.ahead.val[e]! (mem_get he) }
end

/-! ## The places of regions in runs -/
/-- The first regions of l, with other streams, marks and starts. -/
def Turned [Mode] (l : List Region) (n : ℕ) (done : List Region) : Prop := done.length ≤ l.length ∧ ∀ i < done.length,
  done[i]!.unit = l[i]!.unit ∧ done[i]!.«name» = l[i]!.«name» ∧ done[i]!.copy = l[i]!.copy ∧ done[i]!.slot = l[i]!.slot ∧
  done[i]!.also = l[i]!.also ∧ (done[i]!.apart = false → l[i]!.apart = false) ∧ done[i]!.len = l[i]!.len ∧
  Starts done[i]!.start.val n ((l.take i).map fun H => H.len.val + 1).sum
section
variable [M : Mode]
theorem sum_take_mono {l : List Region} {j k : ℕ} (hj : j ≤ k) (hk : k ≤ l.length) :
    ((l.take j).map fun H => H.len.val + 1).sum ≤ ((l.take k).map fun H => H.len.val + 1).sum := by
  rw [sum_take _ _ _ (by omega), sum_take _ _ _ hk]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)
/-- A region that is no copy starts in its range, after no more blocks than the earlier regions fill. -/
theorem Turned.start {l done : List Region} (hl : Laid l n) (h : Turned l n done) (hd : done.length < l.length) {G : Region} (hc : G.copy = none) :
    ∃ x, (turned done G).start = word x ∧ 2 ^ 32 * (rangeOf G % 2 ^ 32) ≤ x ∧
      x ≤ 2 ^ 32 * (rangeOf G % 2 ^ 32) + ((l.take done.length).map fun H => H.len.val + 1).sum := by
  refine ⟨_, by unfold turned; rw [hc]; rfl, le_max_left .., max_le (Nat.le_add_right ..) (most_le fun y hy => ?_)⟩
  obtain ⟨H, hH, rfl⟩ := List.mem_map.1 hy
  have q := (of_decide_eq_true (List.mem_filter.1 hH).2).2.2
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_filter.1 hH).1
  obtain ⟨e0, -, -, -, -, -, e1, -, e2⟩ := h.2 j hj
  have u := blocksOf_le (e0 ▸ (hl j (by omega)).1) done[j]!.len.val
  rw [getElem!_pos done j hj] at e1 e2 u
  have s := sum_take_mono (l := l) (j := j + 1) hj hd.le
  rw [sum_take _ _ _ (by omega), Finset.sum_range_succ, ← sum_take (fun H : Region => H.len.val + 1) l j (by omega), ← e1] at s
  omega
theorem Turned.next {l done : List Region} (hl : Laid l n) (hn : (l.map fun H => H.len.val + 1).sum < 2 ^ 32) (h : Turned l n done)
    (hd : done.length < l.length) : Turned l n (done ++ [turned done l[done.length]!]) := by
  refine ⟨by simpa using hd, fun i hi => ?_⟩
  by_cases e : i < done.length
  · rw [get_left _ e]; exact h.2 i e
  obtain rfl : i = done.length := by simp at hi; omega
  obtain ⟨-, b, d, -⟩ := hl _ hd
  have top := sum_take_mono hd.le le_rfl
  rw [List.take_length] at top
  rw [Build.getElem!_snoc]
  refine ⟨rfl, rfl, rfl, rfl, rfl, nofun, rfl, ?_⟩
  cases hc : l[done.length]!.copy with
  | some j =>
    unfold turned
    rw [hc]
    exact (h.2 _ (d j hc)).2.2.2.2.2.2.2.mono le_rfl (sum_take_mono (d j hc).le hd.le)
  | none =>
    obtain ⟨x, e1, e2, e3⟩ := h.start hl hd hc
    have kn : rangeOf l[done.length]! % 2 ^ 32 ≤ topRange n + 3 := (Nat.mod_le ..).trans (by
      have := topRange_of b
      unfold rangeOf; split <;> omega)
    rw [e1]
    exact ⟨(word_le x).trans (e3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ kn) _)), by rw [word_mod]; omega⟩
theorem Turned.fold {l : List Region} (hl : Laid l n) (hn : (l.map fun H => H.len.val + 1).sum < 2 ^ 32) :
    ∀ (k : ℕ) (done : List Region), done.length + k = l.length → Turned l n done →
    let out := (l.drop done.length).foldl (fun done G => done ++ [turned done G]) done
    Turned l n out ∧ out.length = l.length
  | 0, done, e, h => by rw [List.drop_of_length_le (by omega)]; exact ⟨h, e⟩
  | k + 1, done, e, h => by
    have hd : done.length < l.length := by omega
    have := Turned.fold hl hn k (done ++ [turned done l[done.length]!]) (by simp; omega) (h.next hl hn hd)
    rw [List.drop_eq_getElem_cons hd, List.foldl_cons, ← getElem!_pos l _ hd]
    simpa using this
theorem Turned.take {l : List Region} (hl : Laid l n) {g : ℕ} (hg : g ≤ l.length) : Turned l n (l.take g) :=
  ⟨by simp, fun i hi => by
    have hi : i < g := by simp at hi; omega
    have x : (l.take g)[i]! = l[i]! := by simp [hi]
    rw [x]
    exact ⟨rfl, rfl, rfl, rfl, rfl, id, rfl, (hl i (by omega)).2.2.2.1⟩⟩
theorem Firm.lens_lt (h : Firm c n) : (c.plan.regions.val.map fun H => H.len.val + 1).sum < 2 ^ 32 :=
  h.sums.2.1.trans_lt (by have := h.small; omega)
theorem Firm.turnedAll (h : Firm c n) :
    let out := List.foldl (fun done G => done ++ [turned done G]) (c.plan.regions.val.take c.growth.regions.val)
      (c.plan.regions.val.drop c.growth.regions.val)
    Turned c.plan.regions.val n out ∧ out.length = c.plan.regions.val.length := by
  have g := h.grown.2.2.2.1
  have e : (c.plan.regions.val.take c.growth.regions.val).length = c.growth.regions.val := by simpa using g
  have := Turned.fold h.laid h.lens_lt (c.plan.regions.val.length - c.growth.regions.val) _ (by omega) (.take h.laid g)
  rwa [e] at this
theorem Firm.place (h : Firm c n) : Firm (place c) n := by
  obtain ⟨⟨-, a⟩, b⟩ := h.turnedAll
  have := h.regions_le; have := h.small
  unfold Full.place
  dsimp only
  generalize (c.plan.regions.val.drop c.growth.regions.val).foldl _ _ = out at *
  have v : (vec out).val = out := vec_val (by omega)
  refine (h.withRegions (vec out) (by rw [v, b]) ?_ ?_).need _
  · rw [v, sum_all, b, Finset.sum_congr rfl fun i hi => by rw [(a i (b ▸ Finset.mem_range.1 hi)).2.2.2.2.2.2.1],
      ← sum_all fun G : Region => G.len.val + 1]
    exact h.sums.2.1
  · rw [v]
    refine h.laid.change b fun i hi => ?_
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := a i (b ▸ hi)
    exact ⟨e1, e2, e3, e4, e5, e6, by rw [e7], e8⟩
end

/-! ## Dots -/
variable [M : Mode]
theorem listed_none : listed (0#u32).val = [] := by simp [listed]
theorem lanes_le (c : Program) (d : Dot) : (lanes c d).val ≤ d.rows.val * d.cols.val * d.outer.val + 1 :=
  (word_le _).trans (by split <;> omega)
theorem Firm.dotReady_le (h : Firm c n) {d : Dot} {a : Option Wire}
    (hw : ∀ w ∈ d.left.wire :: d.right.wire :: a.toList, w.val < c.plan.nodes.val.length) : dotReady c d a ≤ n := by
  unfold dotReady; split
  · exact h.most_ready hw
  · omega
theorem Firm.masked_grows (h : Firm c n) (s : Step) (family : Family) (known : U32) : let d := masked s family known c
    d.2.plan.nodes.val.length = c.plan.nodes.val.length + 2 ∧ c.plan.regions.val.length ≤ d.2.plan.regions.val.length ∧
      d.2.plan.publics.val.length = c.plan.publics.val.length + 1 ∧ d.2.plan.steps.val.length = c.plan.steps.val.length + 1 ∧
      d.1.val = c.plan.nodes.val.length + 1 := by
  obtain ⟨a, b, d, e, -⟩ := h.maskedIn_grows s family known 0#u32
  rw [listed_none] at a
  exact ⟨a, b, d, e, word_val (by have := h.lengths; have := h.small; omega)⟩
theorem Firm.masked (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {s : Step} (family : Family) (known : U32) (hr : WireRing s.ring)
    (hm : n + room s.ring s.count.val + s.count.val + 4 ≤ m) (hx : s.round.val ≤ m ∧ s.slot.val < 32 ∧
      (s.form.isSome → s.dot = none → 0 < s.round.val)) : Firm (masked s family known c).2 m :=
  h.maskedIn hs family known 0#u32 hr (by rw [listed_none]; simp; omega) hx
theorem lone_wires (a : Option Wire) : formWires (lone a) = nats a.toList := by simp [formWires, lone, nats]
theorem Firm.keepDot_grows (h : Firm c n) (d : Dot) (U : U32) (after : Usize) : let x := keepDot d U after c
    x.2.plan.nodes.val.length = c.plan.nodes.val.length + 2 ∧ x.2.plan.publics.val.length = c.plan.publics.val.length + 1 ∧
      x.1.val = c.plan.nodes.val.length + 1 := by
  obtain ⟨a, -, b, -, e⟩ := (h.need (Dotted c d none ∧ Build.Panel c U True ∧ Lies c (dotPlace c .Kept d none U after))).masked_grows
    (dotPlace c .Kept d none U after) .All 0#u32
  exact ⟨a, b, e⟩
theorem Firm.keepDot (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (d : Dot) (U : U32) (after : Usize)
    (hw : d.left.wire.val < c.plan.nodes.val.length ∧ d.right.wire.val < c.plan.nodes.val.length)
    (hm : n + dotCost c d ≤ m) (hr : max n after.val + 1 ≤ m) : Firm (keepDot d U after c).2 m := by
  obtain ⟨a, b, e⟩ := h.keepDot_grows d U after
  obtain ⟨x1, -, -, x4, -⟩ := h.wire hw.1
  have l := lanes_le c d
  have r := room_mono (Build.wire c d.left.wire).ring l
  have t := h.dotReady_le (d := d) (a := none) (by simpa using hw)
  have u := word_le (max (dotReady c d none) after.val + 1)
  unfold dotCost at hm
  dsimp only at hm
  have h0 := (h.need (Dotted c d none ∧ Build.Panel c U True ∧ Lies c (dotPlace c .Kept d none U after)))
  have s := h.sums.2.2.1
  refine (h0.masked hs (s := dotPlace c .Kept d none U after) .All 0#u32 x1 ?_ ⟨?_, x4, nofun⟩).addRow' ?_ ⟨x1, rfl, nofun, ?_, nofun, ?_⟩
  · show n + room (Build.wire c d.left.wire).ring (lanes c d).val + (lanes c d).val + 4 ≤ m
    omega
  · show (word _).val ≤ m
    omega
  · show (c.plan.lines.val.map _).sum + (((lanes c d).val + 1) * ((vec []).val.length + 1) +
      (d.inner.val * d.outer.val + max d.rows.val d.cols.val * d.inner.val * d.outer.val)) ≤ m
    rw [vec_nil]; simp only [List.length_nil]; omega
  · intro w hw'
    simp only [lineWires, lone_wires, vec_nil, nats, Option.toList, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    refine lt_of_lt_of_eq ?_ a.symm
    rcases hw' with rfl | rfl | rfl
    · exact lt_of_eq_of_lt e (by omega)
    all_goals omega
  · rintro _ ⟨⟩; exact x4

end Refine.SeedEngine.Batch.Full
