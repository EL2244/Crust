import Refine.Aggregate.Proof.Load.Keys
import Refine.Aggregate.Proof.Regroup.Math
import Rust.AggregateVerify.Funs.TableOwn
open aggregate_verify.table.regroup
namespace Refine.Aggregate.Load.Lanes
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow aggregate_verify Finset

attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
attribute [local step] word_spec slice_spec vec_spec
attribute [local irreducible] mSum rSum cw runW

abbrev Pairs := Slice (Std.Array U64 2#usize)

@[step] theorem find_spec (p : Pairs) (r c : U64) :
    find p r c ⦃ x => x.val ≤ p.val.length ∧
      (x.val < p.val.length → g p.val[x.val]! 0 = r.val ∧ g p.val[x.val]! 1 = c.val) ⦄ := by
  unfold find find_loop
  refine loop.spec_decr_nat (fun x => x.2.val - x.1.val) (fun x => x.2.val ≤ p.val.length) _ _ _ ?_ (by simp)
  rintro ⟨lo, hi⟩ h
  dsimp only at h
  simp only [find_loop.body]
  step* <;> first | (simp_all; done) | scalar_tac

@[step] theorem open_spec (p : Pairs) (left : Slice Bool) (r c : U64) (h : left.val.length = p.val.length) :
    «open» p left r c ⦃ x => x.val ≤ p.val.length ∧ (x.val < p.val.length →
      left.val[x.val]! = true ∧ g p.val[x.val]! 0 = r.val ∧ g p.val[x.val]! 1 = c.val) ⦄ := by
  unfold «open»
  step*

@[step] theorem right_spec (p : Pairs) (i : Usize) (h : i.val < p.val.length) (hs : Small 0 p.val) :
    right p i ⦃ x => x.val < 2 ^ 32 ⦄ := by
  unfold right
  step*
  have := (hs y (y_post ▸ mem_get (by scalar_tac))).2
  scalar_tac

@[step] theorem downs_spec (p : Pairs) (hs : Small 0 p.val) (hl : p.val.length < 2 ^ 32) :
    downs p ⦃ d => d.val.length = p.val.length ∧ ∀ x ∈ d.val, x.val < 2 ^ 32 ⦄ := by
  have first : downs_loop0 ⟨0#usize, p.len⟩ p (alloc.vec.Vec.new _) ⦃ v =>
      ∀ k ∈ v.val, g k 1 < 2 ^ 32 ∧ g k 2 < p.val.length ⦄ := by
    unfold downs_loop0
    refine range_loop _ (fun i v => v.val.length ≤ i ∧ ∀ k ∈ v.val, g k 1 < 2 ^ 32 ∧ g k 2 < p.val.length) _ _ _ _
      (by simp) ?_ ?_
    · rintro it it' v i e - hi ⟨h1, h2⟩
      simp only [downs_loop0.body, e, bind_tc_ok]
      step*
      have := (hs a1 (a1_post ▸ mem_get (by scalar_tac))).1
      refine ⟨rfl, by simp [*], fun k hk => ?_⟩
      simp only [by_column1_post, List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · exact h2 k hk
      · simp [g_make, i2_post, i3_post]; exact ⟨this, by simpa using hi⟩
    · rintro it v e ⟨_, h2⟩
      simp only [downs_loop0.body, e, bind_tc_ok]
      exact done_spec h2
  unfold downs
  step with first as ⟨v0, h0⟩
  step as ⟨v, hv⟩
  step as ⟨d, hd, hd2⟩
  have hk : ∀ k ∈ v.val, g k 1 < 2 ^ 32 ∧ g k 2 < p.val.length := fun k hk => h0 k (hv.subset hk)
  unfold downs_loop1
  refine range_loop _ (fun _ d => d.val.length = p.val.length ∧ ∀ x ∈ d.val, x.val < 2 ^ 32) _ _ _ _ ?_ ?_ ?_
  · rw [hd]; simp
  · rintro it it' d k e h1 hi ⟨h2, h3⟩
    simp only [downs_loop1.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have b1 := hk x (hx ▸ mem_get (by scalar_tac))
    have b2 := hk y (hy ▸ mem_get (by scalar_tac))
    step*
    · rw [i8_post, cast_usize] <;> scalar_tac
    · refine ⟨rfl, by simp [*], fun z hz => ?_⟩
      simp only [index_mut_back_post, alloc.vec.Vec.set_val_eq] at hz
      rcases List.mem_or_eq_of_mem_set hz with hz | rfl
      · exact h3 z hz
      · omega
    all_goals exact ⟨rfl, h2, h3⟩
  · rintro it v e h
    simp only [downs_loop1.body, e, bind_tc_ok]
    exact done_spec h

@[step] theorem reach_spec (p : Pairs) (left : Slice Bool) (i : Usize) (sr sc : U64) (h : left.val.length = p.val.length)
    (hi : i.val < p.val.length) (hs : Small 0 p.val) (h1 : sr.val < 2 ^ 32) (h2 : sc.val < 2 ^ 32) :
    reach p left i sr sc ⦃ _ => True ⦄ := by
  have b := hs.zero hi
  unfold reach reach_loop
  step*
  refine loop.spec_decr_nat (fun x => p.val.length - x.1.val) (fun x => x.2.1.val < 2 ^ 32 ∧ x.2.2.val < 2 ^ 32) _ _ _ ?_
    (by simp_all)
  rintro ⟨len, r, c⟩ ⟨q1, q2⟩
  dsimp only at q1 q2
  simp only [reach_loop.body]
  step*
  have := hs.zero (show i3.val < _ by scalar_tac)
  have := i3_post1 (by scalar_tac)
  scalar_tac

@[step] theorem longest_spec (p : Pairs) (left : Slice Bool) (i : Usize) (d : U64) (h : left.val.length = p.val.length)
    (hi : i.val < p.val.length) (hs : Small 0 p.val) (hd : d.val < 2 ^ 32) :
    longest p left i d ⦃ _ sr sc => sr.val < 2 ^ 32 ∧ sc.val < 2 ^ 32 ⦄ := by
  unfold longest longest_loop
  step as ⟨rt, hrt⟩
  generalize hw : Array.make 4#usize _ _ = ways
  have hways : Small 0 ways.val := by
    subst hw
    intro k hk
    simp only [Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [g] <;> omega
  refine range_loop _ (fun _ x => x.2.1.val < 2 ^ 32 ∧ x.2.2.val < 2 ^ 32) _ _ _ _ (by simp) ?_ ?_
  · rintro it it' ⟨l, sr, sc⟩ w e - hw4 ⟨q1, q2⟩
    simp only [longest_loop.body, e, bind_tc_ok]
    have hb := hways _ (List.getElem_mem (show w.val < ways.val.length by simpa using hw4))
    step with Array.index_usize_spec as ⟨a, ha⟩
    step as ⟨x, hx⟩
    step with Array.index_usize_spec as ⟨a1, ha1⟩
    step as ⟨y, hy⟩
    have : x.val < 2 ^ 32 ∧ y.val < 2 ^ 32 := by rw [hx, hy, ha, ha1]; exact hb
    step* <;> exact ⟨rfl, by simp_all⟩
  · rintro it ⟨l, sr, sc⟩ e h
    simp only [longest_loop.body, e, bind_tc_ok]
    exact done_spec h

noncomputable def lSum (F : ℕ → ℕ → V) (p : List (Std.Array U64 2#usize)) (left : List Bool) : V :=
  ∑ x ∈ range p.length, if left[x]! then F (g p[x]! 0) (g p[x]! 1) else 0
theorem lSum_set (F) (p : List (Std.Array U64 2#usize)) (left : List Bool) (x : ℕ) (h : left.length = p.length)
    (hx : x < p.length) (hl : left[x]! = true) :
    lSum F p (left.set x false) + F (g p[x]! 0) (g p[x]! 1) = lSum F p left := by
  unfold lSum
  rw [← add_sum_erase _ _ (mem_range.2 hx), ← add_sum_erase (range p.length) _ (mem_range.2 hx), hl,
    List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩, add_comm]
  simp only [Bool.false_eq_true, if_false, if_true, zero_add]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  rw [List.set_getElem!_ne]
  have := (mem_erase.1 hy).1
  omega
theorem set_false {left : List Bool} {x y : ℕ} (h : left[y]! = false) : (left.set x false)[y]! = false := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set] at h ⊢
  split_ifs <;> simp_all
noncomputable def runSum (F : ℕ → ℕ → V) (r : table.terms.Run) : V := rSum F r.r0.val r.sr.val r.c0.val r.sc.val r.len.val
attribute [local irreducible] lSum

@[step] theorem take_spec (p : Pairs) (left : Slice Bool) (i : Usize) (sr sc : U64) (most : Usize)
    (h : left.val.length = p.val.length) (hi : i.val < p.val.length) (hs : Small 0 p.val) (h1 : sr.val < 2 ^ 32)
    (h2 : sc.val < 2 ^ 32) (hl : left.val[i.val]! = true) :
    take p left i sr sc most ⦃ r l => l.val.length = p.val.length ∧ l.val[i.val]! = false ∧
      (∀ y : ℕ, left.val[y]! = false → l.val[y]! = false) ∧
      ∀ F, lSum F p.val l.val + runSum F r = lSum F p.val left.val ⦄ := by
  have b := hs.zero hi
  have main : ∀ (s : Slice Bool) (r0 c0 : U64), s.val = left.val.set i.val false → r0.val = g p.val[i.val]! 0 →
      c0.val = g p.val[i.val]! 1 → take_loop p s sr sc most 1#usize r0 c0 ⦃ l len =>
      l.val.length = p.val.length ∧ (∀ y : ℕ, s.val[y]! = false → l.val[y]! = false) ∧
      ∀ F, lSum F p.val l.val + rSum F r0.val sr.val c0.val sc.val len.val = lSum F p.val left.val ⦄ := by
    intro s r0 c0 e1 e2 e3
    unfold take_loop
    refine loop.spec_decr_nat (fun x => most.val - x.2.1.val) (fun x => x.1.val.length = p.val.length ∧
      (∀ y : ℕ, s.val[y]! = false → x.1.val[y]! = false) ∧ 1 ≤ x.2.1.val ∧ x.2.2.1.val < 2 ^ 32 ∧ x.2.2.2.val < 2 ^ 32 ∧
      x.2.2.1.val = r0.val + sr.val * (x.2.1.val - 1) ∧ x.2.2.2.val = c0.val + sc.val * (x.2.1.val - 1) ∧
      ∀ F, lSum F p.val x.1.val + rSum F r0.val sr.val c0.val sc.val x.2.1.val = lSum F p.val left.val) _ _ _ ?_ ?_
    · rintro ⟨l, len, r, c⟩ ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
      dsimp only at q1 q2 q3 q4 q5 q6 q7 q8
      simp only [take_loop.body]
      step*
      have hx : x.val < p.val.length := by scalar_tac
      obtain ⟨u1, u2, u3⟩ := x_post1 hx
      have hb := hs.zero hx
      have m1 : sr.val * len.val = sr.val * (len.val - 1) + sr.val := by
        conv_lhs => rw [← Nat.sub_add_cancel q3, Nat.mul_succ]
      have m2 : sc.val * len.val = sc.val * (len.val - 1) + sc.val := by
        conv_lhs => rw [← Nat.sub_add_cancel q3, Nat.mul_succ]
      simp only [s_post, Slice.set_val_eq, List.length_set, len1_post, Nat.add_sub_cancel]
      refine ⟨q1, fun y hy => set_false (q2 y hy), by omega, by omega, by omega, by omega, by omega, fun F => ?_, by scalar_tac⟩
      rw [← q8 F, ← lSum_set F p.val l.val x.val q1 hx u1, u2, u3, rSum, rSum, sum_range_succ, add_assoc,
        add_comm (F _ _)]
      congr 3 <;> omega
    · refine ⟨by simp [e1, h], fun _ h => h, by simp, e2 ▸ b.1, e3 ▸ b.2, by simp, by simp, fun F => ?_⟩
      rw [← lSum_set F p.val left.val i.val h hi hl, e1, ← e2, ← e3]
      simp [rSum]
  unfold take
  step as ⟨a, ha⟩
  step as ⟨r0, hr⟩
  step as ⟨a1, ha1⟩
  step as ⟨c0, hc⟩
  step as ⟨s, hs⟩
  step with main s r0 c0 (by simp [hs]) (ha ▸ hr) (ha1 ▸ hc) as ⟨l, len, u1, u2, u3⟩
  step as ⟨n, hn⟩
  refine ⟨u1, u2 _ ?_, fun y hy => u2 _ ?_, fun F => ?_⟩
  · rw [hs, Slice.set_val_eq, List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩]
  · rw [hs, Slice.set_val_eq]; exact set_false hy
  · rw [runSum, hn, cast_u64]; exact u3 F

@[step] theorem cover_spec (p : Pairs) (hs : Small 0 p.val) (hl : p.val.length < 2 ^ 32) :
    cover p ⦃ o => ∀ F, (o.val.map (runSum F)).sum = (p.val.map fun k => F (g k 0) (g k 1)).sum ⦄ := by
  unfold cover cover_loop
  step as ⟨d, hd1, hd2⟩
  step as ⟨left, e1, e2⟩
  refine range_loop _ (fun i x => x.1.val.length = p.val.length ∧ x.2.val.length ≤ i ∧ (∀ y < i, x.1.val[y]! = false) ∧
    ∀ F, lSum F p.val x.1.val + (x.2.val.map (runSum F)).sum = (p.val.map fun k => F (g k 0) (g k 1)).sum) _ _ _ _ ?_ ?_ ?_
  · refine ⟨by simp [e1], by simp, by simp, fun F => ?_⟩
    rw [sum_list_range p.val, lSum, e1]
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.map_nil, List.sum_nil, add_zero]
    exact sum_congr rfl fun y hy => by simp [mem_range.1 hy]
  · rintro it it' ⟨l, o⟩ i e - hi ⟨q1, q2, q3, q4⟩
    dsimp only at q1 q2 q3 q4
    simp only [cover_loop.body, e, bind_tc_ok]
    have hi' : i.val < p.val.length := by simpa using hi
    have := hd2 _ (mem_get (hd1 ▸ hi'))
    have hq : l.deref.val.length = p.val.length := by rw [deref_val, q1]
    step*
    · simp only [turn_cont, true_and, s1_post1, out1_post]
      refine ⟨r_post, by simp; omega, fun y hy => ?_, fun F => ?_⟩
      · by_cases e : y = i.val
        · subst e; assumption
        · exact r_post1 y (s1_post ▸ q3 y (by omega))
      · rw [← q4 F, ← s1_post, ← r_post2 F, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        abel
    · refine ⟨rfl, q1, by dsimp only; omega, fun y hy => ?_, q4⟩
      by_cases e : y = i.val
      · subst e; simp_all
      · exact q3 y (by omega)
  · rintro it ⟨l, o⟩ e ⟨q1, q2, q3, q4⟩
    simp only [cover_loop.body, e, bind_tc_ok]
    refine done_spec fun F => ?_
    rw [← q4 F, lSum, sum_eq_zero, zero_add]
    intro y hy
    rw [q3 y (by simpa using hy)]; rfl

end Refine.Aggregate.Load.Lanes
