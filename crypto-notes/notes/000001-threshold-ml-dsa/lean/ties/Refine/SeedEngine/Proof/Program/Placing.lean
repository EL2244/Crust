import Refine.SeedEngine.Proof.Program.Zones
import Refine.SeedEngine.Statement.Program
/-! # The places of regions, and the plan of a program of sources -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {n : ℕ} {Q : Plan}

theorem word_le (n : ℕ) : (word n).val ≤ n := Nat.mod_le ..
/-- The blocks of the regions of a stream that are no copies. -/
def blocksIn' (l : List Region) (u : Use) : ℕ := ((l.filter fun H => H.copy = none ∧ H.stream = u).map fun H => blocksOf H.unit H.len.val).sum
theorem placed_snoc (l : List Region) (G : Region) : placed (l ++ [G]) = placed l ++ [{ G with start := (G.copy.elim
    (word ((((placed l).filter fun H => H.copy = none ∧ H.stream = G.stream).map fun H => blocksOf H.unit H.len.val).sum))
    fun i => (placed l)[i.val]!.start) }] := by
  simp only [placed, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem blocksIn'_le {l : List Region} (hl : ∀ G ∈ l, unitBytes G.unit ≤ 8) (u : Use) : blocksIn' l u ≤ (l.map fun G => G.len.val + 1).sum := by
  refine le_trans (List.sum_le_sum (g := fun H => H.len.val + 1) fun H hH => ?_) ((List.filter_sublist.map _).sum_le_sum (by simp))
  have := Nat.mul_le_mul_right H.len.val (hl H (List.mem_of_mem_filter hH))
  have := Nat.mul_le_mul_right ((H.len.val + 2) / 3) (hl H (List.mem_of_mem_filter hH))
  unfold blocksOf; split <;> omega
theorem blocksIn'_snoc (l : List Region) (G : Region) (u : Use) :
    blocksIn' (l ++ [G]) u = blocksIn' l u + if G.copy = none ∧ G.stream = u then blocksOf G.unit G.len.val else 0 := by
  unfold blocksIn'
  rw [List.filter_append, List.map_append, List.sum_append, List.filter_singleton]
  split <;> rename_i e
  · rw [decide_eq_true e]; simp
  · rw [decide_eq_false e]; simp
theorem placed_all (l : List Region) : (placed l).length = l.length ∧ (∀ u, blocksIn' (placed l) u = blocksIn' l u) ∧
    ∀ i < l.length, (placed l)[i]! = { l[i]! with start := (placed l)[i]!.start } ∧
      (l[i]!.copy = none → (placed l)[i]!.start = word (blocksIn' (l.take i) l[i]!.stream)) ∧
      ∀ j ∈ l[i]!.copy, (j.val < i → (placed l)[i]!.start = (placed l)[j.val]!.start) ∧ (i ≤ j.val → (placed l)[i]!.start.val = 0) := by
  induction l using List.reverseRecOn with
  | nil => simp [placed]
  | append_singleton l G ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [placed_snoc]
    refine ⟨by simp [h1], fun u => by rw [blocksIn'_snoc, blocksIn'_snoc, h2], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi : i < l.length + 1) with hi | rfl
    · rw [getElem!_snoc_lt _ hi, getElem!_snoc_lt _ (h1 ▸ hi), List.take_append_of_le_length hi.le]
      exact ⟨(h3 i hi).1, (h3 i hi).2.1, fun j hj => ⟨fun a => by rw [getElem!_snoc_lt _ (by omega)]; exact ((h3 i hi).2.2 j hj).1 a,
        ((h3 i hi).2.2 j hj).2⟩⟩
    · have e := fun H => h1 ▸ getElem!_snoc (placed l) H
      rw [getElem!_snoc, e, List.take_left' rfl]
      refine ⟨rfl, fun a => by rw [a, ← h2]; rfl, fun j hj => ⟨fun a => ?_, fun a => ?_⟩⟩
      · rw [getElem!_snoc_lt _ (by omega), Option.mem_def.1 hj]; rfl
      · rw [Option.mem_def.1 hj]
        show ((placed l)[j.val]!).start.val = 0
        rw [getElem!_neg (placed l) _ (by omega)]; rfl
theorem placed_start {l : List Region} (hl : ∀ G ∈ l, unitBytes G.unit ≤ 8) : ∀ i < l.length,
    (placed l)[i]!.start.val ≤ ((l.take i).map fun G => G.len.val + 1).sum := fun i => by
  induction i using Nat.strong_induction_on with | _ i ih =>
  intro hi
  obtain ⟨-, a, b⟩ := (placed_all l).2.2 i hi
  cases e : l[i]!.copy with
  | none => rw [a e]; exact (word_le _).trans (blocksIn'_le (fun G hG => hl G (List.mem_of_mem_take hG)) _)
  | some j =>
    by_cases o : j.val < i
    · rw [(b j e).1 o]
      exact (ih _ o (by omega)).trans (((List.take_sublist_take_left o.le).map _).sum_le_sum (by simp))
    · rw [(b j e).2 (by omega)]; exact Nat.zero_le _
theorem placed_end {l : List Region} (hl : ∀ G ∈ l, unitBytes G.unit ≤ 8) {i : ℕ} (hi : i < l.length) :
    (placed l)[i]!.start.val + l[i]!.len.val ≤ (l.map fun G => G.len.val + 1).sum := by
  have a := placed_start hl i hi
  have b := ((List.take_sublist (i + 1) l).map fun G => G.len.val + 1).sum_le_sum (by simp)
  rw [List.take_add_one, List.getElem?_eq_getElem hi] at b
  rw [getElem!_pos l i hi]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at b
  omega
theorem blocksIn'_step {l : List Region} {i j : ℕ} (h : i < j) (hj : j ≤ l.length) (e : l[i]!.copy = none) :
    blocksIn' (l.take i) l[i]!.stream + blocksOf l[i]!.unit l[i]!.len.val ≤ blocksIn' (l.take j) l[i]!.stream := by
  have := blocksIn'_snoc (l.take i) l[i]! l[i]!.stream
  rw [if_pos ⟨e, rfl⟩, getElem!_pos l i (by omega), ← List.take_succ_eq_append_getElem (by omega), ← getElem!_pos l i (by omega)] at this
  rw [← this]
  exact (((List.take_sublist_take_left h).filter _).map _).sum_le_sum (by simp)

/-- The regions with other streams. -/
def restream (σ : Use → Use) (G : Region) : Region := { G with stream := σ G.stream }
section
variable (h : Sound c n) (σ : Use → Use) (e : Q.regions.val = placed (c.plan.regions.val.map (restream σ)))
include e
theorem placed_length : Q.regions.val.length = c.plan.regions.val.length := by rw [e, (placed_all _).1, List.length_map]
omit e in
theorem restream_get {r : ℕ} (hr : r < c.plan.regions.val.length) : (c.plan.regions.val.map (restream σ))[r]! = restream σ (region c.plan r) := by
  rw [getElem!_pos _ _ (by simpa using hr), List.getElem_map, Proof.region_eq]
theorem placed_region {r : ℕ} (hr : r < c.plan.regions.val.length) :
    region Q r = { region c.plan r with stream := σ (region c.plan r).stream, start := (region Q r).start } := by
  have := ((placed_all (c.plan.regions.val.map (restream σ))).2.2 r (by simpa using hr)).1
  rw [restream_get σ hr, ← e] at this
  exact this
theorem nodeOk_placed (g : Core c) (e1 : Q.nodes = c.plan.nodes) (e2 : Q.terms = c.plan.terms) (e3 : Q.publics = c.plan.publics) {w : ℕ}
    (hw : w < c.plan.nodes.val.length) : NodeOk Q w := by
  have x := g.nodes w hw
  have l := placed_length σ e
  unfold NodeOk Feeds IsShown shown node at *
  rw [e1, e2, e3, l]
  refine ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, ?_⟩
  have y := x.2.2.2.2
  generalize c.plan.nodes.val[w]!.op = op at *
  cases op <;> first | exact y | (dsimp only at y ⊢; rw [placed_region σ e y.1]; exact y)
include h
theorem drawOk_placed (g : Core c) (z : Zoned c.plan) (e1 : Q.nodes = c.plan.nodes) (e2 : Q.terms = c.plan.terms) : DrawOk Q := by
  have l := placed_length σ e
  have hs := h.small
  have nd : ∀ w, node Q w = node c.plan w := fun w => by unfold node; rw [e1]
  set L := c.plan.regions.val.map (restream σ) with hL
  have ll : L.length = c.plan.regions.val.length := List.length_map _
  have ub : ∀ G ∈ L, unitBytes G.unit ≤ 8 := fun G hG => by
    obtain ⟨H, hH, rfl⟩ := List.mem_map.1 hG
    obtain ⟨r, hr, rfl⟩ := mem_get hH
    exact (h.regions r hr).1.2
  have sum : (L.map fun G => G.len.val + 1).sum ≤ n := by rw [hL, List.map_map]; exact h.sums.2.1
  have same : ∀ r < c.plan.regions.val.length, ∀ i ∈ (region c.plan r).copy, (region Q r).start = (region Q i.val).start := fun r hr i hi => by
    unfold region; rw [e]
    exact (((placed_all L).2.2 r (ll ▸ hr)).2.2 i (by rw [restream_get σ hr]; exact hi)).1 (z.copies r hr i hi).1
  have first : ∀ r < c.plan.regions.val.length, (region c.plan r).copy = none →
      (region Q r).start.val = blocksIn' (L.take r) (σ (region c.plan r).stream) := fun r hr a => by
    have := ((placed_all L).2.2 r (ll ▸ hr)).2.1 (by rw [restream_get σ hr]; exact a)
    rw [restream_get σ hr, ← e] at this
    rw [region, this]
    refine word_val (lt_of_le_of_lt ((blocksIn'_le (fun G hG => ub G (List.mem_of_mem_take hG)) _).trans
      ((((List.take_sublist r L).map _).sum_le_sum (by simp)).trans sum)) (by omega))
  have copy : ∀ r < c.plan.regions.val.length, ∀ i ∈ (region c.plan r).copy,
      { region Q i.val with slot := (region Q r).slot, copy := (region Q r).copy, apart := (region Q r).apart } = region Q r := fun r hr i hi => by
    have y := z.copies r hr i hi
    rw [placed_region σ e hr, placed_region σ e (y.1.trans hr), same r hr i hi, ← y.2.2.1]
  refine ⟨fun r hr => ?_, fun G hG => ?_, fun G hG i hi => ?_, fun r hr r' hr' => ?_, ?_, fun w w' r a a' h1 h2 o o' u => ?_⟩
  · rw [l] at hr
    have x := placed_region σ e hr
    refine (z.units r hr).imp (fun a => by rw [x]; exact a) (Or.imp (fun a => by rw [x]; exact a) fun a => .inr (a.imp (fun a => ⟨by rw [x]; exact a.1,
      by rw [x]; exact a.2.1, fun i hi => ?_, fun u k => ?_⟩) fun a => by unfold LargeRegion; rw [x]; exact a))
    · have hi' : i ∈ (region c.plan r).copy := by rw [x] at hi; exact hi
      have y := z.copies r hr i hi'
      exact ⟨y.1, by rw [placed_region σ e (y.1.trans hr)]; exact y.2.1, by rw [x]; exact a.2.2 (by rw [hi']; nofun), copy r hr i hi'⟩
    · have y := z.small r hr (by rw [x] at u; exact u) (by rw [x] at k; exact k)
      simp only [seconds, nd, e1]
      rw [x]; exact y.2
  · obtain ⟨r, hr, rfl⟩ := mem_get hG
    rw [l] at hr
    have b := placed_end ub (ll ▸ hr)
    rw [restream_get σ hr, ← e] at b
    have a := h.regions r hr
    have a' := g.regions _ (get_mem hr)
    change _ ∧ _ ∧ (region Q r).start.val + (region Q r).len.val < cap ∧ _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> try rw [show Q.regions.val[r]! = _ from placed_region σ e hr]
    exacts [congrArg (·.1.val) a.2.2.1, e2 ▸ a'.1, by
      rw [placed_region σ e hr, Proof.cap_eq]; exact lt_of_le_of_lt (b.trans sum) (by omega), a'.2]
  · obtain ⟨r, hr, rfl⟩ := mem_get hG
    rw [l] at hr
    exact (congrArg Region.unit (copy r hr i (by rw [show Q.regions.val[r]! = _ from placed_region σ e hr] at hi; exact hi)) :)
  · intro G G' ne u u' st
    rw [l] at hr hr'
    have x := placed_region σ e hr
    have uP : (region c.plan r).unit = .Prime := by simp only [G] at u; rw [x] at u; exact u
    have prime : ∀ t < c.plan.regions.val.length, (region c.plan t).unit = .Prime → (region c.plan t).copy = none := fun t ht a => by
      by_contra k
      rcases z.units t ht with b | b | b | b
      · rw [a] at b; cases b
      · rw [a] at b; cases b
      · rcases b.2.2 k with ⟨_, _, d, -⟩ | d <;> rw [a] at d <;> cases d
      · exact k b.2.2
    obtain ⟨j, hj, c1, c2, c3⟩ : ∃ j < c.plan.regions.val.length, (region c.plan j).copy = none ∧ j ≠ r ∧
        { region Q j with slot := G'.slot, copy := G'.copy, apart := G'.apart } = G' := by
      cases k : (region c.plan r').copy with
      | none => exact ⟨r', hr', k, ne.symm, rfl⟩
      | some i =>
        have y := z.copies r' hr' i k
        refine ⟨i.val, y.1.trans hr', y.2.1, fun q => ?_, copy r' hr' i k⟩
        rw [prime r' hr' ((congrArg Region.unit y.2.2.1).symm.trans (q ▸ uP))] at k; cases k
    have xj := placed_region σ e hj
    have s1 := first r hr (prime r hr uP)
    have s2 := first j hj c1
    have es : σ (region c.plan j).stream = σ (region c.plan r).stream := by
      have := (congrArg Region.stream c3).trans st.symm
      simp only [G] at this; rw [x, xj] at this; exact this
    rw [← c3]
    show (region Q r).start.val + blocksOf (region Q r).unit (region Q r).len.val ≤ (region Q j).start.val ∨
      (region Q j).start.val + blocksOf (region Q j).unit (region Q j).len.val ≤ (region Q r).start.val
    rw [s1, s2]
    rcases Nat.lt_or_gt_of_ne c2 with q | q
    · have := blocksIn'_step (l := L) q (by omega) (by rw [restream_get σ hj]; exact c1)
      rw [restream_get σ hj] at this
      right; rw [xj, ← es]; exact this
    · have := blocksIn'_step (l := L) q (by omega) (by rw [restream_get σ hr]; exact prime r hr uP)
      rw [restream_get σ hr] at this
      left; rw [x, es]; exact this
  · simp only [nd, e1]; exact g.order
  · rw [nd] at o o' ⊢
    rw [e1] at h2
    have := (g.nodes w (h1.trans h2)).2.2.2.2
    simp only [o] at this
    exact g.second w w' r a a' h1 h2 o o' (by rw [placed_region σ e this.1] at u; exact u)
end

theorem outside_of (s : Sound c n) (u : Unclosed c) (h : c.refused = false → Core c ∧ Zoned c.plan) {P : Plan} (e : P ∈ outside c) :
    Sourced P ∧ DrawOk P := by
  unfold outside at e
  split at e
  · rename_i a
    obtain rfl := Option.some.inj e
    have l := s.regions_le
    have := s.small
    have := s.lengths
    have v : (vec (placed (c.plan.regions.val.map (restream fun _ => .Release)))).val = _ := vec_val (by rw [(placed_all _).1]; simp; omega)
    have f : c.plan.folds.val = [] := u.2.1
    exact ⟨⟨s.terms, ⟨by rw [Proof.cap_eq]; show c.plan.nodes.val.length < _; omega, by
      rw [placed_length (c := c) _ v, Proof.cap_eq]; omega, by rw [Proof.cap_eq]; show c.plan.folds.val.length < _; omega⟩,
      fun w hw => by apply nodeOk_placed (fun _ => .Release) ?_ (h a.1).1 ?_ ?_ ?_ hw; exacts [v, rfl, rfl, rfl], by simp [checkBits, f, s.kind.1]⟩, drawOk_placed s _ v (h a.1).1 (h a.1).2 rfl rfl⟩
  · cases e
theorem outside_ok (h : Built c n) {P : Plan} (e : P ∈ outside c) : Sourced P ∧ DrawOk P :=
  outside_of h.sound h.unclosed (fun ok => ⟨h.core ok, h.zoned ok⟩) e

end Refine.SeedEngine.Batch.Build
