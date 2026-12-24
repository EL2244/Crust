import Refine.MoulinMajority.Proof.Select.CoverScan
/-! # The search for a least cover -/
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset
attribute [local irreducible] bits nb

structure Kept (a : Std.Array U128 129#usize) (E : Finset ℕ) (b : ℕ) (stack : List (U128 × U128)) (best : select.Best) : Prop where
  below : ∀ x ∈ stack, Below a E ∅ (bits x.1) (bits x.2)
  limit : best.limit.val ≤ b + 1
  found : best.found = true → Covers a E (bits best.cover) ∧ bits best.cover ⊆ E ∧ #(bits best.cover) = best.limit.val ∧
    best.limit.val ≤ b
  none : best.found = false → best.limit.val = b + 1
  reach : ∀ W, Covers a E W → #W < best.limit.val → ∃ x ∈ stack, Reach a (bits x.1) (bits x.2) #W
def rank (b : ℕ) (H R C : Finset ℕ) : ℕ := min (b - #C) #(R ∩ H)
def load (b : ℕ) (H : Finset ℕ) (stack : List (U128 × U128)) : ℕ := (stack.map fun x => weight (rank b H (bits x.1) (bits x.2)) 0).sum
theorem weight_mono {r r' : ℕ} (h : r ≤ r') : weight r 0 ≤ weight r' 0 :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) 1
theorem weight_two {r r1 r2 : ℕ} (h1 : r1 < r) (h2 : r2 < r) : weight r1 0 + weight r2 0 < weight r 0 := by
  have := weight_split (b := r) (c := 0) (by omega)
  have e : weight r (0 + 1) = weight (r - 1) 0 := rfl
  have := weight_mono (show r1 ≤ r - 1 by omega)
  have := weight_mono (show r2 ≤ r - 1 by omega)
  omega
theorem rank_lt {b v : ℕ} {H R C R' C' : Finset ℕ} (hb : #C < b) (hv : v ∈ R ∩ H) (hR : R' ⊆ R \ {v}) (hC : #C < #C') :
    rank b H R' C' < rank b H R C := by
  have := card_lt_card (show R' ∩ H ⊂ R ∩ H from ⟨inter_subset_inter_right (hR.trans sdiff_subset),
    fun x => by simpa using hR (mem_inter.1 (x hv)).1⟩)
  unfold rank; omega

theorem visit_spec {a : Std.Array U128 129#usize} {E H : Finset ℕ} {b : ℕ} (hs : Simple a)
    (hH : ∀ v ∈ Icc 1 128, 2 < #(nb a v) → v ∈ H) (stack : alloc.vec.Vec (U128 × U128))
    (best : select.Best) (h : Kept a E b stack.val best) (hne : stack.val ≠ []) (hl : stack.val.length + 1 < Usize.max) :
    select.visit a stack best ⦃ s' best' => Kept a E b s'.val best' ∧ load b H s'.val < load b H stack.val ∧
      s'.val.length ≤ stack.val.length + 1 ⦄ := by
  obtain ⟨init, ⟨R, C⟩, es⟩ : ∃ init x, stack.val = init ++ [x] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have len : stack.val.length = init.length + 1 := by simp [es]
  unfold select.visit
  simp only [lift, bind_tc_ok]
  step as ⟨top, ht⟩
  have ht' : top.val = init.length := by scalar_tac
  step as ⟨R0, C0, e0⟩
  obtain ⟨rfl, rfl⟩ : R0 = R ∧ C0 = C := by simpa [es, ht'] using e0
  step as ⟨s1, e1⟩
  rw [es, ht', List.take_left' rfl] at e1
  have hb := h.below (R0, C0) (by simp [es])
  have hi : ∀ x ∈ init, Below a E ∅ (bits x.1) (bits x.2) := fun x hx => h.below x (by simp [es, hx])
  step with reduced_spec hs R0 C0 hb.apart as ⟨R, C, g1, g2, g3⟩
  have hb := hb.trans g1
  have hr : ∀ W, Covers a E W → #W < best.limit.val → (∃ x ∈ init, Reach a (bits x.1) (bits x.2) #W) ∨
      Reach a (bits R) (bits C) #W := fun W h1 h2 => by
    obtain ⟨x, hx, r⟩ := h.reach W h1 h2
    rw [es, List.mem_append, List.mem_singleton] at hx
    exact hx.imp (fun y => ⟨x, y, r⟩) fun y => g2 _ (by subst y; exact r)
  have hw : load b H init + weight (rank b H (bits R) (bits C)) 0 ≤ load b H stack.val := by
    have := weight_mono (show rank b H (bits R) (bits C) ≤ rank b H (bits R0) (bits C0) from
      min_le_min (Nat.sub_le_sub_left (card_le_card g1.grow) _) (card_le_card (inter_subset_inter_right g1.rest)))
    simpa [load, es] using this
  have hp := weight_pos (rank b H (bits R) (bits C)) 0
  step as ⟨c, hc⟩
  step with greedy_spec hs R as ⟨g, m1, m2, m3⟩
  have := card_bits C
  step as ⟨sum, hsum⟩
  split <;> rename_i c1
  · replace c1 : best.limit.val ≤ sum.val := by clear * - c1; scalar_tac
    refine (spec_ok _).2 ⟨⟨e1 ▸ hi, h.limit, h.found, h.none, fun W h1 h2 => ?_⟩, by rw [e1]; omega, by rw [e1]; omega⟩
    refine e1 ▸ (hr W h1 h2).resolve_right fun ⟨W', x, y⟩ => ?_
    have := m2 W' x
    omega
  replace c1 : sum.val < best.limit.val := by clear * - c1; scalar_tac
  step with busiest_spec (a := a) R as ⟨v, b1, b2, b3, _⟩
  step with nb_at as ⟨x, hx⟩
  step as ⟨d, hd⟩
  rw [bits_and, hx] at hd
  split <;> rename_i c2
  · replace c2 : 2 < d.val := by clear * - c2; scalar_tac
    have hpos : (nb a v.val ∩ bits R).Nonempty := card_pos.1 (by omega)
    have hv : v.val ∈ bits R := b2.resolve_right fun e => by simp [e] at hpos
    have := party_of hv
    have : g.val ≠ 0 := fun z => hpos.ne_empty (m3 z _ hv)
    have hlim := h.limit
    step as ⟨i, ei⟩
    step as ⟨s2, e2⟩
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    step as ⟨s3, e3⟩
    rw [e3, e2, e1]
    have p1 : bits (R &&& ~~~(x &&& R ||| i)) = bits R \ (nb a v.val ∩ bits R ∪ {v.val}) := by
      rw [bits_and_not, bits_or, bits_and, hx, ei]
    have p2 : bits (R &&& ~~~j) = bits R \ {v.val} := by rw [bits_and_not, ej]
    have p3 : bits (C ||| x &&& R) = bits C ∪ nb a v.val ∩ bits R := by rw [bits_or, bits_and, hx]
    have p4 : bits (C ||| k) = bits C ∪ {v.val} := by rw [bits_or, ek]
    have d1 : Disjoint (bits C) (nb a v.val ∩ bits R) := hb.apart.symm.mono_right inter_subset_right
    have d2 : Disjoint (bits C) {v.val} := hb.apart.symm.mono_right (by simpa using hv)
    have w1 : #(bits C) < #(bits C ∪ nb a v.val ∩ bits R) := by rw [card_union_of_disjoint d1]; omega
    have w2 : #(bits C ∪ {v.val}) = #(bits C) + 1 := by rw [card_union_of_disjoint d2, card_singleton]
    have w0 := mem_inter.2 ⟨hv, hH _ (bits_subset R hv) (lt_of_lt_of_le (by omega) (card_le_card (inter_subset_left (s₂ := bits R))))⟩
    have w3 := weight_two (rank_lt (b := b) (by omega) w0 (sdiff_subset_sdiff subset_rfl (subset_union_right (s₁ := nb a v.val ∩ bits R))) w1)
      (rank_lt (C' := bits C ∪ {v.val}) (by omega) w0 subset_rfl (by omega))
    refine ⟨⟨fun y hy => ?_, h.limit, h.found, h.none, fun W h1 h2 => ?_⟩, ?_, by simp; omega⟩
    · simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with (hy | rfl) | rfl
      · exact hi y hy
      · simp only [p1, p3]; exact hb.trans (below_around hs hb.apart)
      · simp only [p2, p4]; exact hb.trans (below_self hb.apart hv)
    · simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, p1, p2, p3, p4, or_assoc]
      exact (hr W h1 h2).imp_right (reach_branch hv)
    · simp only [load, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, p1, p2, p3, p4] at hw ⊢
      omega
  · replace c2 : d.val ≤ 2 := by clear * - c2; scalar_tac
    step with cycles_cover_spec a R hs fun u hu => le_antisymm ((b3 u hu).trans (by omega)) (g3 u hu) as ⟨y, y1, y2, y3⟩
    step as ⟨n, hn⟩
    have small : ∀ m, Reach a (bits R) (bits C) m → n.val ≤ m := fun m ⟨W, x, z⟩ => by
      have := y3 W x
      have := card_union_le (bits C) (bits y)
      rw [bits_or] at hn; omega
    have hlim := h.limit
    split <;> rename_i c3
    · replace c3 : n.val < best.limit.val := by clear * - c3; scalar_tac
      step as ⟨n', hn'⟩
      rw [e1]
      refine ⟨⟨hi, by dsimp only; omega, fun _ => ⟨?_, ?_, hn'.symm, by dsimp only; omega⟩, by simp, fun W h1 h2 => ?_⟩, by omega, by omega⟩
      · simpa using hb.sound _ y2
      · simp only [bits_or]
        exact union_subset (by simpa using hb.within) (y1.trans hb.rest)
      · dsimp only at h2
        refine (hr W h1 (by omega)).resolve_right fun r => ?_
        have := small _ r
        omega
    · replace c3 : best.limit.val ≤ n.val := by clear * - c3; scalar_tac
      refine (spec_ok _).2 ⟨⟨e1 ▸ hi, h.limit, h.found, h.none, fun W h1 h2 => ?_⟩, by rw [e1]; omega, by rw [e1]; omega⟩
      refine e1 ▸ (hr W h1 h2).resolve_right fun r => ?_
      have := small _ r
      omega

def depth (l : List (U8 × U8)) (budget : ℕ) : ℕ := min budget #(busy l)
theorem depth_le {l l' : List (U8 × U8)} {b b' : ℕ} (h : l.Sublist l') (hb : b ≤ b') : 2 ^ (depth l b + 1) ≤ 2 ^ (depth l' b' + 1) :=
  Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (min_le_min hb (card_le_card fun _ hs =>
    mem_filter.2 ⟨(mem_filter.1 hs).1, (mem_filter.1 hs).2.trans_le h.countP_le⟩)))
theorem Partners.busy {l : List (U8 × U8)} {a} (h : Partners l a) (v) (hv : v ∈ Icc 1 128) (h2 : 2 < #(nb a v)) : v ∈ Plan.busy l := by
  refine mem_filter.2 ⟨hv, h2.trans_le ?_⟩
  rw [List.countP_eq_length_filter, ← List.length_map fun p : U8 × U8 => p.1.val + p.2.val - v]
  refine (card_le_card fun w hw => ?_).trans (List.toFinset_card_le _)
  obtain ⟨p, hp, x⟩ := (h v w).1 hw
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, decide_eq_true (mem_edge.2 (by omega))⟩, by omega⟩)
def Searched (l : List (U8 × U8)) (budget work : ℕ) (least : Bool) : select.Cover → Prop
  | .Found U => MoulinMajority.IsCover (edges l).toFinset (bits U) ∧ #(bits U) ≤ budget ∧ bits U ⊆ endsOf l ∧
      (least = true → MoulinMajority.IsLeastCover (edges l).toFinset (bits U))
  | .Over => ∀ W, MoulinMajority.IsCover (edges l).toFinset W → budget < #W
  | .Unknown => work < 2 ^ (depth l budget + 1)

@[step] theorem cover_within_spec (l : Slice (U8 × U8)) (budget work : Usize) (least : Bool) (h : Plain 128 l.val)
    (hb : budget.val ≤ 128) (hw : work.val ≤ 2 ^ 30) :
    select.cover_within l budget work least ⦃ c w => Searched l.val budget.val work.val least c ∧ w.val ≤ work.val ∧
      work.val < w.val + 2 ^ (depth l.val budget.val + 1) ⦄ := by
  unfold select.cover_within select.cover_within_loop
  step with partners_of_spec l h as ⟨a, ha⟩
  have hs := ha.simple h
  step as ⟨lim, hlim⟩
  step as ⟨E, hE⟩
  step as ⟨s0, e0⟩
  have two := Nat.one_le_two_pow (n := depth l.val budget.val + 1)
  refine loop.spec_decr_nat (fun x => x.1.val) (fun x => x.2.1 = least ∧ x.1.val ≤ work.val ∧
    Kept a (endsOf l.val) budget.val x.2.2.2.val x.2.2.1 ∧ work.val + load budget.val (busy l.val) x.2.2.2.val < x.1.val + 2 ^ (depth l.val budget.val + 1) ∧
    x.2.2.2.val.length + x.1.val ≤ work.val + 1) _ _ _ ?_ ?_
  · rintro ⟨w, least', best, stack⟩ ⟨rfl, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have fin : best.found = true → (least' = true → stack.val = []) → Searched l.val budget.val work.val least' (.Found best.cover) :=
      fun f e => by
        obtain ⟨f1, f2, f3, f4⟩ := h2.found f
        refine ⟨ha.covers.1 f1, by omega, f2, fun x => ⟨ha.covers.1 f1, fun W hW => not_lt.1 fun lt => ?_⟩⟩
        simpa [e x] using h2.reach W (ha.covers.2 hW) (by omega)
    have go : stack.val ≠ [] → (if w = 0#usize then ok (done (select.Cover.Unknown, w)) else do
        let work1 ← w - 1#usize
        let (stack1, best1) ← select.visit a stack best
        ok (cont (work1, least', best1, stack1)) : Result (ControlFlow (Usize × Bool × select.Best × alloc.vec.Vec (U128 × U128))
          (select.Cover × Usize))) ⦃ r => match r with
        | done y => Searched l.val budget.val work.val least' y.1 ∧ y.2.val ≤ work.val ∧ work.val < y.2.val + 2 ^ (depth l.val budget.val + 1)
        | cont x => (x.2.1 = least' ∧ x.1.val ≤ work.val ∧ Kept a (endsOf l.val) budget.val x.2.2.2.val x.2.2.1 ∧
            work.val + load budget.val (busy l.val) x.2.2.2.val < x.1.val + 2 ^ (depth l.val budget.val + 1) ∧ x.2.2.2.val.length + x.1.val ≤ work.val + 1) ∧
            x.1.val < w.val ⦄ := fun ne => by
      split
      · rename_i z; subst z
        exact (spec_ok _).2 ⟨by simp only [Searched]; scalar_tac, h1, by dsimp only; omega⟩
      · step as ⟨w1, e1⟩
        step with visit_spec hs ha.busy stack best h2 ne (by scalar_tac) as ⟨s1, b1, v1, v2, v3⟩
        exact ⟨by omega, v1, by omega, by omega, by omega⟩
    simp only [select.cover_within_loop.body]
    step as ⟨em, hem⟩
    split
    · have e : stack.val = [] := by simp_all
      split
      · exact (spec_ok _).2 ⟨fin ‹_› fun _ => e, h1, by dsimp only; omega⟩
      · refine (spec_ok _).2 ⟨fun W hW => not_le.1 fun le => ?_, h1, by dsimp only; omega⟩
        have := h2.none (by simp_all)
        simpa [e] using h2.reach W (ha.covers.2 hW) (by omega)
    have ne : stack.val ≠ [] := by simp_all
    split
    · rename_i x; subst x
      refine spec_mono (go ne) ?_; rintro (_ | _) x <;> simpa only [and_assoc] using x
    split
    · exact (spec_ok _).2 ⟨fin ‹_› fun x => absurd x ‹_›, h1, by dsimp only; omega⟩
    · obtain rfl : least' = false := by simp_all
      refine spec_mono (go ne) ?_; rintro (_ | _) x <;> simpa only [and_assoc] using x
  · dsimp only
    rw [e0]
    refine ⟨rfl, le_rfl, ⟨?_, by scalar_tac, by simp, fun _ => by scalar_tac, fun W hW _ => ?_⟩, ?_, by simp [add_comm]⟩
    · simpa [hE] using Below.refl (disjoint_empty_right _)
    · simpa [hE] using ⟨W, hW, by simp⟩
    · have : 2 ^ (rank budget.val (busy l.val) (bits E) ∅ + 1) ≤ 2 ^ (depth l.val budget.val + 1) :=
        Nat.pow_le_pow_right two_pos (Nat.succ_le_succ (min_le_min (by simp) (card_le_card inter_subset_right)))
      have := Nat.one_le_two_pow (n := rank budget.val (busy l.val) (bits E) ∅ + 1)
      simp only [load, weight, List.nil_append, alloc.vec.Vec.from_val, List.map_singleton, List.sum_singleton, bits_zero, Nat.sub_zero]
      omega
/-- The search gives a least cover within the budget, shows that none exists, or runs out of work. -/
@[step] theorem least_cover_spec (l : Slice (U8 × U8)) (budget work : Usize) (h : Plain 128 l.val)
    (hb : budget.val ≤ 128) (hw : work.val ≤ 2 ^ 30) :
    select.least_cover l budget work ⦃ c w => Searched l.val budget.val work.val true c ∧ w.val ≤ work.val ∧
      work.val < w.val + 2 ^ (depth l.val budget.val + 1) ⦄ := by
  unfold select.least_cover; exact cover_within_spec l budget work true h hb hw
end Refine.Moulin.Plan
