import Refine.GyreHelpedBatch.Proof.Invert
import Refine.GyreHelpedBatch.Proof.Reads
/-! # The tables of a geometry -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
open Polynomial

/-! ## Helpers in a cycle -/

/-- Helper `start + t`, cyclically. -/
def turn {M : ℕ} (hM : 0 < M) (start t : ℕ) : Fin M := ⟨(start + t) % M, Nat.mod_lt _ hM⟩
variable {M : ℕ} (hM : 0 < M)
theorem cycle_eq (start n : ℕ) : cycle M start n = (List.range n).map (turn hM start) := by
  simp [cycle, Nat.mod_lt _ hM, turn]
theorem turn_offset (start : ℕ) {t : ℕ} (ht : t < M) : ((turn hM start t).val + M - start % M) % M = t := by
  have := Deal.offset_of_add (Nat.mod_lt start hM) ht
  rwa [Nat.mod_add_mod] at this
theorem turn_inj (start : ℕ) {t u : ℕ} (ht : t < M) (hu : u < M) (h : turn hM start t = turn hM start u) : t = u := by
  rw [← turn_offset hM start ht, h, turn_offset hM start hu]
theorem within_eq (start : ℕ) {n : ℕ} (hn : n ≤ M) : Deal.within M start n = (range n).image (turn hM start) := by
  ext b
  rw [Deal.mem_within, mem_image]
  refine ⟨fun h => ⟨_, mem_range.2 h, Fin.ext ?_⟩, ?_⟩
  · have := Deal.add_of_offset (Nat.mod_lt start hM) b.2
    rwa [Nat.mod_add_mod] at this
  · rintro ⟨t, ht, rfl⟩
    rw [turn_offset hM start (by have := mem_range.1 ht; omega)]
    exact mem_range.1 ht
theorem sum_within (start : ℕ) {n : ℕ} (hn : n ≤ M) (f : Fin M → Fq) :
    ∑ a ∈ Deal.within M start n, f a = ∑ t ∈ range n, f (turn hM start t) := by
  rw [within_eq hM start hn, sum_image fun t ht u hu => turn_inj hM start (by simp at ht; omega) (by simp at hu; omega)]
include hM in
theorem cycle_nodup (start : ℕ) {n : ℕ} (hn : n ≤ M) : (cycle M start n).Nodup := by
  rw [cycle_eq hM]
  exact List.nodup_range.map_on fun t ht u hu => turn_inj hM start (by simp at ht; omega) (by simp at hu; omega)
include hM in
theorem cycle_toFinset (start : ℕ) {n : ℕ} (hn : n ≤ M) : (cycle M start n).toFinset = Deal.within M start n := by
  rw [cycle_eq hM, within_eq hM start hn]
  ext b; simp

/-! ## The solved block -/

variable {g : Geometry}
/-- The weight of helper `a` at lane `s`. -/
def laneWeight (g : Geometry) (s : ℕ) (a : Fin g.M) : Fq := helperWeight univ a (-(s : Fq))
theorem lanes_of_poly (hg : g.Ok) {P : Fq[X]} (hP : P.degree < g.M) (s : ℕ) :
    ∑ a, laneWeight g s a * P.eval (helperPt a) = P.eval (-(s : Fq)) :=
  sum_helperWeight_of_fit ((Deal.hM hg).trans (by decide)) (by simpa using hP) (fun _ _ => rfl) _
theorem block_free (hg : g.Ok) (hM : 0 < g.M) (i : Fin g.M) (v : ℕ → Fq)
    (h : ∀ s < g.κ, ∑ u ∈ range g.κ, laneWeight g s (turn hM i u) * v u = 0) : ∀ u < g.κ, v u = 0 := by
  have hκ := (Deal.ok_facts hg).2.1
  have inj := Deal.helper_inj (Deal.hM hg)
  let y : Fin g.M → Fq := fun a => if a ∈ Deal.solved g i then v ((a.val + g.M - i.val % g.M) % g.M) else 0
  have hy (u) (hu : u < g.κ) : y (turn hM i u) = v u := by
    simp only [y]
    rw [if_pos (by rw [Deal.solved, within_eq hM _ hκ]; exact mem_image_of_mem _ (mem_range.2 hu)), turn_offset hM _ (by omega)]
  let Q := Lagrange.interpolate univ helperPt y
  have hQ : Q.degree < g.M := by
    have := Lagrange.degree_interpolate_lt y (s := univ) inj.injOn
    rwa [card_univ, Fintype.card_fin] at this
  have ev (a) : Q.eval (helperPt a) = y a := Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ a)
  have : Q = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (Deal.coverNodes g i) (Deal.node_injective hg).injOn
      (by rwa [Deal.card_coverNodes hg]) ?_
    rintro (a | s) ha
    · have : a ∉ Deal.solved g i := by simpa using ha
      exact (ev a).trans (if_neg this)
    · show Q.eval (-((s.val : ℕ) : Fq)) = 0
      rw [← lanes_of_poly hg hQ, ← h s s.2, ← sum_subset (subset_univ (Deal.solved g i)), Deal.solved, sum_within hM _ hκ]
      · exact sum_congr rfl fun u hu => by rw [ev, hy u (mem_range.1 hu)]
      · intro a _ ha; rw [ev, show y a = 0 from if_neg ha, mul_zero]
  intro u hu
  rw [← hy u hu, ← ev, this, eval_zero]
theorem cover_eq (hg : g.Ok) (hM : 0 < g.M) (i : Fin g.M) {B : ℕ → ℕ → Fq}
    (hB : ∀ r < g.κ, ∀ u < g.κ, ∑ s ∈ range g.κ, B r s * laneWeight g s (turn hM i u) = if r = u then 1 else 0)
    {r : ℕ} (hr : r < g.κ) {j : Fin g.M} (hj : j ∉ Deal.solved g i) :
    -∑ s ∈ range g.κ, B r s * laneWeight g s j = coverWeight g i (turn hM i r) j := by
  have hκ := (Deal.ok_facts hg).2.1
  rw [coverWeight, if_neg hj]
  set P := Lagrange.interpolate ((univ \ Deal.solved g i).disjSum univ) (Deal.node g) (Sum.elim (Pi.single j 1) 0) with hPd
  have hP : P.degree < g.M := by
    have := Lagrange.degree_interpolate_lt (Sum.elim (Pi.single j 1) 0) (Deal.node_injective hg).injOn (s := Deal.coverNodes g i)
    rwa [Deal.card_coverNodes hg] at this
  have off (a) (ha : a ∉ Deal.solved g i) : P.eval (helperPt a) = Pi.single (M := fun _ => Fq) j 1 a :=
    Lagrange.eval_interpolate_at_node (v := Deal.node g) (i := Sum.inl a) _ (Deal.node_injective hg).injOn (by simp [ha])
  have lane (s) (hs : s < g.κ) : ∑ u ∈ range g.κ, laneWeight g s (turn hM i u) * P.eval (helperPt (turn hM i u)) = -laneWeight g s j := by
    have z : P.eval (-(s : Fq)) = 0 :=
      Lagrange.eval_interpolate_at_node (s := Deal.coverNodes g i) (v := Deal.node g) (i := Sum.inr ⟨s, hs⟩)
        (Sum.elim (Pi.single j 1) 0) (Deal.node_injective hg).injOn (by simp)
    rw [← lanes_of_poly hg hP, ← sum_add_sum_compl (Deal.solved g i), sum_eq_single_of_mem (s := (Deal.solved g i)ᶜ) j (by simpa using hj)
      fun a ha ne => by rw [off a (by simpa using ha), Pi.single_eq_of_ne ne, mul_zero], off j hj, Pi.single_eq_same, mul_one,
      Deal.solved, sum_within hM _ hκ] at z
    exact eq_neg_of_add_eq_zero_left z
  calc -∑ s ∈ range g.κ, B r s * laneWeight g s j
      = ∑ s ∈ range g.κ, B r s * ∑ u ∈ range g.κ, laneWeight g s (turn hM i u) * P.eval (helperPt (turn hM i u)) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun s hs => by rw [lane s (mem_range.1 hs), mul_neg]
    _ = ∑ u ∈ range g.κ, (∑ s ∈ range g.κ, B r s * laneWeight g s (turn hM i u)) * P.eval (helperPt (turn hM i u)) := by
        simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
    _ = _ := by
        rw [sum_congr rfl fun u hu => by rw [hB r hr u (mem_range.1 hu), ite_mul, one_mul, zero_mul], sum_ite_eq,
          if_pos (mem_range.2 hr)]

/-! ## One dealer's tables -/

theorem listed_spec (l : Slice Usize) (j : Usize) : pack.listed l j ⦃ b => b = true ↔ j.val ∈ nats l.val ⦄ := by
  unfold pack.listed pack.listed_loop
  refine index_loop _ (fun k (b : Bool) => b = true ↔ ∃ i < k, l.val[i]! = j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e h
    have hi : i.val < l.val.length := by simpa using hi
    simp only [pack.listed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get as ⟨v, hv⟩
    split
    · rename_i c
      exact ⟨_, rfl, iff_of_true rfl ⟨i.val, by omega, hv ▸ c⟩⟩
    · rename_i c
      refine ⟨_, rfl, h.trans ⟨fun ⟨k, hk, e⟩ => ⟨k, by omega, e⟩, fun ⟨k, hk, e⟩ => ⟨k, ?_, e⟩⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hk
      · exact absurd (hv.trans e) c
  · intro it it' b e h
    simp only [pack.listed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, h.trans ⟨fun ⟨k, hk, e⟩ => ?_, fun h => ?_⟩⟩
    · have hk : k < l.val.length := by simpa using hk
      rw [getElem!_pos l.val k hk] at e
      exact List.mem_map.2 ⟨_, List.getElem_mem hk, by rw [e]⟩
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 h
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact ⟨k, by simpa using hk, by rw [getElem!_pos l.val k hk]; exact UScalar.eq_of_val_eq e⟩
theorem mem_cycle (hM : 0 < M) (start : ℕ) {n : ℕ} (hn : n ≤ M) (j : Fin M) :
    j.val ∈ (cycle M start n).map (·.val) ↔ j ∈ Deal.within M start n := by
  rw [← cycle_toFinset hM start hn, List.mem_toFinset, List.mem_map_of_injective Fin.val_injective]
/-- What one dealer adds to the tables. -/
def Dealer (g : Geometry) (i : Fin g.M) (a : alloc.vec.Vec Usize) (b : alloc.vec.Vec (alloc.vec.Vec U32)) (c : alloc.vec.Vec Usize)
    (d : alloc.vec.Vec (alloc.vec.Vec U32)) : Prop :=
  nats a.val = (cycle g.M (i + 1) (g.D₀ + 1)).map (·.val) ∧
  Rows b.val (ofFn fun j => if j ∈ Deal.seeded g i then [] else
    (cycle g.M (i + 1) (g.D₀ + 1)).map fun b => helperWeight (Deal.seeded g i) b (helperPt j)) ∧
  nats c.val = (cycle g.M i g.κ).map (·.val) ∧ Rows d.val ((cycle g.M i g.κ).map fun a => ofFn (coverWeight g i a))

theorem dealer_spec [Wide] (hg : Valid g) (t : pack.Tables) (i : Fin g.M) (i' m d k : Usize) (hi : i'.val = i) (hm : m.val = g.M)
    (hd : d.val = g.D₀) (hk : k.val = g.κ) (points : Slice U32) (hp : Holds points.val (ofFn (helperPt (M := g.M))))
    (tl : Slice (alloc.vec.Vec U32)) (htl : Rows tl.val (ofFn fun s : Fin g.κ => ofFn fun a : Fin g.M => helperWeight univ a (lanePt s)))
    (ht : t.seeded.val.length < 2 ^ 32 ∧ t.fill.val.length < 2 ^ 32 ∧ t.solved.val.length < 2 ^ 32 ∧ t.cover.val.length < 2 ^ 32) :
    pack.dealer_tables t i' m d k points tl ⦃ ok' t' => ok' = true ∧ ∃ a b c d, Dealer g i a b c d ∧ t'.seeded.val = t.seeded.val ++ [a] ∧
      t'.fill.val = t.fill.val ++ [b] ∧ t'.solved.val = t.solved.val ++ [c] ∧ t'.cover.val = t.cover.val ++ [d] ⦄ := by
  have := Wide.max
  obtain ⟨ok, h2, h128⟩ := hg
  obtain ⟨k1, k2, k3, k4, -, -⟩ := Deal.ok_facts ok
  have hM : 0 < g.M := by omega
  have inj := Deal.helper_inj (Deal.hM ok)
  have hi2 := i.2
  obtain ⟨t1, t2, t3, t4⟩ := ht
  unfold pack.dealer_tables
  step as ⟨i1, _⟩
  step as ⟨i2, _⟩
  step as ⟨i3, e3⟩
  unfold pack.dealer_tables_loop0
  refine WP.spec_bind (index_loop _ (fun n (x : alloc.vec.Vec Usize × alloc.vec.Vec U32) => 1 ≤ n ∧
      nats x.1.val = (cycle g.M (i + 1) (n - 1)).map (·.val) ∧ Holds x.2.val ((cycle g.M (i + 1) (n - 1)).map helperPt))
    (fun x => nats x.1.val = (cycle g.M (i + 1) (g.D₀ + 1)).map (·.val) ∧ Holds x.2.val ((cycle g.M (i + 1) (g.D₀ + 1)).map helperPt))
    _ _ _ (by simp; omega) ⟨by simp, by simp [cycle, nats], by simp [cycle, Holds, nats]⟩ ?_ ?_) ?_
  · rintro s it it' ⟨x, y⟩ hs e ⟨h0, h1, h3⟩
    dsimp only at h1 h3
    have l1 : x.val.length = s.val - 1 := by simpa [cycle_eq hM] using congrArg List.length h1
    have l2 : y.val.length = s.val - 1 := by simpa [cycle_eq hM] using h3.length
    simp only [pack.dealer_tables_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨x', ex⟩
    step as ⟨a', ea'⟩
    step as ⟨b', eb'⟩
    have lt : b'.val < g.M := by rw [eb', hm]; exact Nat.mod_lt _ hM
    step with point_spec b' (by omega) as ⟨p, hp'⟩
    step as ⟨y', ey⟩
    have cy : cycle g.M (i + 1) (s.val + 1 - 1) = cycle g.M (i + 1) (s.val - 1) ++ [turn hM (i + 1) (s.val - 1)] := by
      rw [cycle_eq hM, cycle_eq hM, show s.val + 1 - 1 = s.val - 1 + 1 by omega, List.range_succ, List.map_append]; rfl
    have tv : (turn hM (i + 1) (s.val - 1)).val = (i'.val + s.val) % m.val := by
      simp only [turn, hi, hm]; congr 1; omega
    refine ⟨_, rfl, by omega, ?_, ?_⟩
    · rw [cy, ex, nats_append, h1, List.map_append, List.map_singleton, tv, ← ea, ← eb]; rfl
    · rw [cy, ey, List.map_append]
      exact h3.push (by rwa [helperPt, tv, ← ea', ← eb'])
  · rintro it it' ⟨x, y⟩ e ⟨-, h⟩
    simp only [pack.dealer_tables_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [e3, hd] at h⟩
  rintro ⟨seeds, nodes⟩ ⟨hs, hn⟩
  dsimp only at hs hn
  simp only [Std.uncurry_apply_pair]
  step with weights_all nodes.deref points (by simpa using hn) hp ((cycle_nodup hM _ k3).map inj)
    (by simp [GyreHelped.Small, cycle_eq hM]; omega) (by simp [GyreHelped.Small]; omega) as ⟨all, hall⟩
  have hal : all.val.length = g.M := by simpa using hall.length
  unfold pack.dealer_tables_loop1
  refine WP.spec_bind (push_loop _ (fun j (row : alloc.vec.Vec U32) => ∀ h : j < g.M, Holds row.val (if ⟨j, h⟩ ∈ Deal.seeded g i then [] else
    (cycle g.M (i + 1) (g.D₀ + 1)).map fun b => helperWeight (Deal.seeded g i) b (helperPt ⟨j, h⟩))) _ _ rfl ?_ ?_) fun fill hfill => ?_
  · intro j it it' x hj e hx
    have hj : j.val < g.M := hm ▸ hj
    simp only [pack.dealer_tables_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with listed_spec as ⟨b, hb⟩
    rw [deref_val, hs, mem_cycle hM _ k3 ⟨_, hj⟩, ← Deal.seeded] at hb
    split
    · rename_i c
      step as ⟨x', hx'⟩
      exact ⟨_, x', fun _ => by rw [if_pos (hb.1 c)]; rfl, hx', rfl⟩
    · rename_i c
      step with vec_get as ⟨v, hv⟩
      simp only [clone_words', bind_tc_ok]
      step as ⟨x', hx'⟩
      refine ⟨_, x', fun _ => ?_, hx', rfl⟩
      rw [if_neg fun h => c (hb.2 h), hv]
      have := hall.get (i := j.val) (by simpa using hj)
      simp only [List.getElem_map, List.getElem_ofFn, List.map_map] at this
      convert this using 2
      funext b
      rw [Function.comp, weight_map inj, cycle_toFinset hM _ k3]; rfl
  · intro it it' v e
    simp [pack.dealer_tables_loop1.body, e]
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  unfold pack.dealer_tables_loop2
  refine WP.spec_bind (push_loop _ (fun u (a : Usize) => a.val = (turn hM i u).val) _ _ rfl ?_ ?_) fun unknown hu => ?_
  · intro s it it' x hs e hx
    simp only [pack.dealer_tables_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨x', ex⟩
    exact ⟨b, x', by rw [eb, ea, hi, hm]; rfl, ex, rfl⟩
  · intro it it' v e
    simp [pack.dealer_tables_loop2.body, e]
  rw [hk] at hu
  have hun : nats unknown.val = (cycle g.M i g.κ).map (·.val) := by
    apply List.ext_getElem (by simp [cycle_eq hM, hu.1])
    intro u h1 h2
    have h3 : u < g.κ := by simpa [hu.1] using h1
    have := hu.2 u h3
    rw [getElem!_pos _ _ (by omega)] at this
    simpa [cycle_eq hM, nats] using this
  have tll : tl.val.length = g.κ := by simpa using htl.length
  have cell (s) (hs : s < g.κ) : tl.val[s]!.val.length = g.M ∧ ∀ a : Fin g.M, Is tl.val[s]!.val[a.val]! (laneWeight g s a) :=
    ⟨by simpa using (htl.ofFn_get ⟨s, hs⟩).length, fun a => (htl.ofFn_get ⟨s, hs⟩).ofFn_get a⟩
  unfold pack.dealer_tables_loop3
  refine WP.spec_bind (push_loop _ (fun s (row : alloc.vec.Vec U32) => row.val.length = g.κ ∧
    ∀ u < g.κ, Is row.val[u]! (laneWeight g s (turn hM i u))) _ _ rfl ?_ ?_) fun square hsq => ?_
  · intro s it it' x hs e hx
    rw [hk] at hs
    simp only [pack.dealer_tables_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    unfold pack.dealer_tables_loop3_loop0
    refine WP.spec_bind (push_loop _ (fun u r => Is r (laneWeight g s.val (turn hM i u))) _ _ rfl ?_ ?_) fun row hrow => ?_
    · intro u it it' y hu' e hy
      rw [hk] at hu'
      simp only [pack.dealer_tables_loop3_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step with slice_get as ⟨w, hw⟩
      have := hu.1
      step with vec_get as ⟨a, ha⟩
      have ha' : a.val = (turn hM i u.val).val := ha ▸ hu.2 _ hu'
      have := (turn hM i u.val).2
      have := (cell _ hs).1
      rw [← hw] at this
      step with vec_get as ⟨z, hz⟩
      step as ⟨y', hy'⟩
      exact ⟨z, y', by rw [hz, hw, ha']; exact (cell _ hs).2 _, hy', rfl⟩
    · intro it it' v e
      simp [pack.dealer_tables_loop3_loop0.body, e]
    rw [hk] at hrow
    step as ⟨x', hx'⟩
    exact ⟨row, x', hrow.1, hrow.2, hx', rfl⟩
  · intro it it' v e
    simp [pack.dealer_tables_loop3.body, e]
  rw [hk] at hsq
  refine WP.spec_bind (invert_spec (S := fun s u => laneWeight g s (turn hM i u)) square.deref (Deal.hκ ok) (by rw [deref_val]; exact hsq)
    (block_free ok hM i)) ?_
  rintro _ ⟨inv, B, rfl, hinv, hB⟩
  dsimp only
  unfold pack.dealer_tables_loop4
  refine WP.spec_bind (push_loop _ (fun u (row : alloc.vec.Vec U32) => Holds row.val (ofFn (coverWeight g i (turn hM i u)))) _ _ rfl ?_ ?_)
    fun cover hc => ?_
  · intro u it it' x hu' e hx
    rw [hk] at hu'
    simp only [pack.dealer_tables_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 m rfl as ⟨row, hrow, _⟩
    have : pack.dealer_tables_loop4_loop0 ⟨0#usize, m⟩ k tl unknown inv u row ⦃ r => Holds r.val (ofFn (coverWeight g i (turn hM i u.val))) ⦄ := by
      unfold pack.dealer_tables_loop4_loop0
      refine index_loop _ (fun n (r : alloc.vec.Vec U32) => r.val.length = g.M ∧ ∀ j : Fin g.M,
        Is r.val[j.val]! (if j.val < n then coverWeight g i (turn hM i u.val) j else 0)) _ _ _ _ (by simp)
        ⟨by simp [hrow, hm], fun j => by rw [hrow, getElem!_pos _ _ (by simp [hm])]; simp; rfl⟩ ?_ ?_
      · rintro j it it' r hj e ⟨l1, l2⟩
        have hj : j.val < g.M := hm ▸ hj
        simp only [pack.dealer_tables_loop4_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
        step with listed_spec as ⟨b, hb⟩
        rw [deref_val, hun, mem_cycle hM _ k2 ⟨_, hj⟩, ← Deal.solved] at hb
        split
        · rename_i c
          refine ⟨_, rfl, l1, fun a => ?_⟩
          have := l2 a
          by_cases c1 : a.val = j.val
          · obtain rfl : a = ⟨_, hj⟩ := Fin.ext c1
            rw [if_neg (lt_irrefl _)] at this
            rwa [if_pos (by simp), coverWeight, if_pos (hb.1 c)]
          · convert this using 2; simp; omega
        · rename_i c
          have : pack.dealer_tables_loop4_loop0_loop0 ⟨0#usize, k⟩ tl inv u j 0#u32 ⦃ z =>
              Is z (∑ s ∈ range g.κ, B u.val s * laneWeight g s ⟨_, hj⟩) ⦄ := by
            unfold pack.dealer_tables_loop4_loop0_loop0
            refine index_loop _ (fun n z => Is z (∑ s ∈ range n, B u.val s * laneWeight g s ⟨_, hj⟩)) _ _ _ _ (by simp) rfl ?_ ?_
            · intro s it it' z hs e hz
              rw [hk] at hs
              simp only [pack.dealer_tables_loop4_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
              have := hinv.1
              step with vec_get as ⟨w, hw⟩
              have := (hinv.2 _ hu').1
              rw [← hw] at this
              step with vec_get as ⟨a, ha⟩
              step with slice_get as ⟨w', hw'⟩
              have := (cell _ hs).1
              rw [← hw'] at this
              step with vec_get as ⟨b, hb⟩
              step with mul_is (a := a) (b := b) (x := B u.val s.val) (y := laneWeight g s.val ⟨_, hj⟩) (by rw [ha, hw]; exact (hinv.2 _ hu').2 _ hs)
                (by rw [hb, hw']; exact (cell _ hs).2 ⟨_, hj⟩) as ⟨p, hp⟩
              step with add_is hz hp as ⟨z', hz'⟩
              exact ⟨_, rfl, by rwa [sum_range_succ]⟩
            · intro it it' z e hz
              simp only [pack.dealer_tables_loop4_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
              exact ⟨_, rfl, hk ▸ hz⟩
          step with this as ⟨z, hz⟩
          step with neg_is hz as ⟨y, hy⟩
          rw [cover_eq ok hM i hB hu' fun h => c (hb.2 h)] at hy
          step as ⟨_, bk, _, hbk⟩
          refine ⟨_, rfl, by simp [hbk, l1], fun a => ?_⟩
          rw [hbk, alloc.vec.Vec.set_val_eq, get_set (by omega)]
          split
          · rename_i c1
            obtain rfl : a = ⟨_, hj⟩ := Fin.ext c1
            rwa [if_pos (by simp)]
          · convert l2 a using 2; simp; omega
      · rintro it it' r e ⟨l1, l2⟩
        simp only [pack.dealer_tables_loop4_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        exact ⟨_, rfl, holds_ofFn l1 fun j => by simpa [hm] using l2 j⟩
    step with this as ⟨r, hr⟩
    step as ⟨x', hx'⟩
    exact ⟨r, x', hr, hx', rfl⟩
  · intro it it' v e
    simp [pack.dealer_tables_loop4.body, e]
  step as ⟨v2, hv2⟩
  step as ⟨v3, hv3⟩
  rw [hk] at hc
  refine ⟨seeds, fill, unknown, cover, ⟨hs, rows_ofFn (hfill.1.trans hm) fun j => hfill.2 j (by have := j.2; omega) j.2, hun, ?_⟩, hv, hv1, hv2, hv3⟩
  exact rows_iff.2 ⟨by simp [cycle_eq hM, hc.1], fun u h => by simpa [cycle_eq hM] using hc.2 u (by simpa [cycle_eq hM] using h)⟩

/-! ## All tables -/

theorem forall₂_push {α β : Type} {R : α → β → Prop} {l l' a b} (h : List.Forall₂ R l l') (h' : R a b) :
    List.Forall₂ R (l ++ [a]) (l' ++ [b]) := List.rel_append h (.cons h' .nil)
theorem map_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} {l l'} (h : List.Forall₂ (fun a b => f a = g b) l l') :
    l.map f = l'.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h, ih]
theorem makes [Wide] : Makes := fun m h k => by
  have := Wide.max
  have no (c : ¬ (2 ≤ m.val ∧ m.val ≤ 128 ∧ 1 ≤ k.val ∧ k.val ≤ h.val + 1 ∧ 2 * (h.val + k.val - 1) < m.val)) :
      ¬ Valid ⟨m.val, h.val, k.val⟩ := fun ⟨⟨a, b, c', _⟩, d, e⟩ => c ⟨d, e, a, b, c'⟩
  unfold pack.Geometry.new key.MOST_HELPERS
  split
  · exact (WP.spec_ok _).2 (no (by scalar_tac))
  split
  · exact (WP.spec_ok _).2 (no (by scalar_tac))
  split
  · exact (WP.spec_ok _).2 (no (by scalar_tac))
  split
  · exact (WP.spec_ok _).2 (no (by scalar_tac))
  step as ⟨i, ei⟩
  split
  · exact (WP.spec_ok _).2 (no (by scalar_tac))
  step as ⟨i1, e1⟩
  step as ⟨i2, e2, _⟩
  step as ⟨i3, e3⟩
  split
  · exact (WP.spec_ok _).2 (no (by scalar_tac))
  have facts : 2 ≤ m.val ∧ m.val ≤ 128 ∧ 1 ≤ k.val ∧ k.val ≤ h.val + 1 ∧ 2 * (h.val + k.val - 1) < m.val := by scalar_tac
  obtain ⟨f1, f2, f3, f4, f5⟩ := facts
  let g : Geometry := ⟨m.val, h.val, k.val⟩
  have hg : Valid g := ⟨⟨f3, f4, f5, by show m.val ≤ 1024; omega⟩, f1, f2⟩
  have inj := Deal.helper_inj (M := m.val) (by omega)
  have inj' := Deal.lane_inj (κ := k.val) (by omega)
  step as ⟨i4, e4⟩
  step as ⟨d, ed, _⟩
  have hd : d.val = g.D₀ := by rw [ed, e4]; rfl
  rw [show pack.Geometry.new_loop0 = pack.Geometry.fits_loop0 from rfl]
  step with points_spec 0#usize m (by simp) (by omega) (alloc.vec.Vec.with_capacity U32 m) rfl as ⟨points, hp⟩
  replace hp : Holds points.val ((List.finRange m.val).map helperPt) := by
    convert hp using 1
    apply List.ext_getElem <;> simp [helperPt]
  unfold pack.Geometry.new_loop1
  refine WP.spec_bind (push_loop _ (fun s r => Is r (-(s : Fq))) _ _ rfl ?_ ?_) fun lanes hl => ?_
  · intro s it it' x hs e hx
    simp only [pack.Geometry.new_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with lane_spec s (by omega) as ⟨y, hy⟩
    step as ⟨x', hx'⟩
    exact ⟨y, x', hy, hx', rfl⟩
  · intro it it' v e
    simp [pack.Geometry.new_loop1.body, e]
  replace hl : Holds lanes.val ((List.finRange k.val).map lanePt) := by
    rw [← List.ofFn_eq_map]; exact holds_ofFn hl.1 fun s => hl.2 s s.2
  have np := (List.nodup_finRange m.val).map inj
  have nl := (List.nodup_finRange k.val).map inj'
  have sp : GyreHelped.Small ((List.finRange m.val).map helperPt) := by simp [GyreHelped.Small]; omega
  have sl : GyreHelped.Small ((List.finRange k.val).map lanePt) := by simp [GyreHelped.Small]; omega
  step with weights_all points.deref lanes.deref (by simpa using hp) (by simpa using hl) np sp sl as ⟨tl, htl⟩
  step with weights_all lanes.deref points.deref (by simpa using hl) (by simpa using hp) nl sl sp as ⟨tp, htp⟩
  replace htl : Rows tl.val (ofFn fun s : Fin g.κ => ofFn fun a : Fin g.M => helperWeight univ a (lanePt s)) := by
    convert htl using 1
    simp only [List.ofFn_eq_map, List.map_map]
    refine List.map_congr_left fun s _ => List.map_congr_left fun a _ => ?_
    rw [Function.comp, weight_map inj, List.toFinset_finRange]; rfl
  replace htp : Rows tp.val (ofFn fun j : Fin g.M => ofFn fun s : Fin g.κ => (laneBasis s).eval (helperPt j)) := by
    convert htp using 1
    simp only [List.ofFn_eq_map, List.map_map]
    refine List.map_congr_left fun j _ => List.map_congr_left fun s _ => ?_
    rw [Function.comp, weight_map inj', List.toFinset_finRange, laneBasis, eval_prod]
    exact prod_congr rfl fun t _ => by simp [mul_comm]
  unfold pack.Geometry.new_loop2
  let J (n : ℕ) (t : pack.Tables) : Prop :=
    List.Forall₂ (fun (v : alloc.vec.Vec Usize) (i : Fin g.M) => nats v.val = (cycle g.M (i + 1) (g.D₀ + 1)).map (·.val)) t.seeded.val
      ((List.finRange g.M).take n) ∧
    List.Forall₂ (fun (v : alloc.vec.Vec _) (i : Fin g.M) => Rows v.val (ofFn fun j => if j ∈ Deal.seeded g i then [] else
      (cycle g.M (i + 1) (g.D₀ + 1)).map fun b => helperWeight (Deal.seeded g i) b (helperPt j))) t.fill.val ((List.finRange g.M).take n) ∧
    List.Forall₂ (fun (v : alloc.vec.Vec Usize) (i : Fin g.M) => nats v.val = (cycle g.M i g.κ).map (·.val)) t.solved.val
      ((List.finRange g.M).take n) ∧
    List.Forall₂ (fun (v : alloc.vec.Vec _) (i : Fin g.M) => Rows v.val ((cycle g.M i g.κ).map fun a => ofFn (coverWeight g i a)))
      t.cover.val ((List.finRange g.M).take n)
  refine WP.spec_bind (index_loop _ (fun n (x : pack.Tables × Bool) => x.2 = true ∧ J n x.1) (fun x => x.2 = true ∧ J m.val x.1) _ _ _
    (by simp) ⟨rfl, .nil, .nil, .nil, .nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨t, b⟩ hi e ⟨rfl, j1, j2, j3, j4⟩
    dsimp only at j1 j2 j3 j4
    have l1 := j1.length_eq
    have l2 := j2.length_eq
    have l3 := j3.length_eq
    have l4 := j4.length_eq
    simp only [List.length_take, List.length_finRange] at l1 l2 l3 l4
    have gm : g.M = m.val := rfl
    simp only [pack.Geometry.new_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine WP.spec_bind (dealer_spec hg t ⟨i.val, hi⟩ i m d k rfl rfl hd rfl points.deref (by simpa [List.ofFn_eq_map] using hp) tl.deref
      (by simpa using htl) (by omega)) ?_
    rintro ⟨_, t'⟩ ⟨rfl, a, b, c, d, ⟨d1, d2, d3, d4⟩, s1, s2, s3, s4⟩
    have tk : (List.finRange g.M).take (i.val + 1) = (List.finRange g.M).take i.val ++ [⟨i.val, hi⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]; simp
    simp only [Std.uncurry_apply_pair, if_true, WP.spec_ok]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [J, tk, s1, s2, s3, s4]
    exact ⟨forall₂_push j1 d1, forall₂_push j2 d2, forall₂_push j3 d3, forall₂_push j4 d4⟩
  · rintro it it' ⟨t, b⟩ e ht
    simp only [pack.Geometry.new_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, ht⟩
  rintro ⟨t, b⟩ ⟨rfl, j⟩
  simp only [J, List.take_of_length_le (show (List.finRange g.M).length ≤ m.val by simp [g])] at j
  obtain ⟨j1, j2, j3, j4⟩ := j
  simp only [Std.uncurry_apply_pair, if_true]
  step as ⟨i5, _⟩
  step as ⟨i6, e6, _⟩
  unfold pack.Geometry.new_loop3
  refine WP.spec_bind (push_loop _ (fun o (row : alloc.vec.Vec U32) => Holds row.val (ofFn fun i : Fin m.val => helperPt i ^ o)) _ _ rfl ?_ ?_)
    fun ex hex => ?_
  · intro o it it' x ho e hx
    simp only [pack.Geometry.new_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    unfold pack.Geometry.new_loop3_loop0
    refine WP.spec_bind (push_loop _ (fun i r => Is r (((i + 1 : ℕ) : Fq) ^ o.val)) _ _ rfl ?_ ?_) fun row hrow => ?_
    · intro i it it' y hi e hy
      simp only [pack.Geometry.new_loop3_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      step with point_spec i (by omega) as ⟨p, hp⟩
      have ec : (UScalar.cast .U32 o).val = o.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      step with pow_is (UScalar.cast .U32 o) hp as ⟨z, hz⟩
      step as ⟨y', hy'⟩
      exact ⟨z, y', ec ▸ hz, hy', rfl⟩
    · intro it it' v e
      simp [pack.Geometry.new_loop3_loop0.body, e]
    step as ⟨x', hx'⟩
    exact ⟨row, x', holds_ofFn hrow.1 fun i => hrow.2 i i.2, hx', rfl⟩
  · intro it it' v e
    simp [pack.Geometry.new_loop3.body, e]
  rw [e6] at hex
  exact (WP.spec_ok _).2 ⟨hg, by simp [nats, hd, g], htl, htp, by rw [List.ofFn_eq_map]; exact map_of_forall₂ j1, j2,
    by rw [List.ofFn_eq_map]; exact map_of_forall₂ j3, j4, rows_ofFn hex.1 fun o => hex.2 o o.2⟩
end Refine.GyreHelpedBatch
