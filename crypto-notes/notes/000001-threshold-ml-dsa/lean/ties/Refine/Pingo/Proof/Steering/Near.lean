import Refine.Pingo.Proof.Steering.Base
/-! # The six places, and their other cells -/
noncomputable section
namespace Refine.Pingo.St
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow Finset
open Common (Bytes Fq q)
open _root_.JointTest (Rules bestOffset largest offsetVec)
open Refine.Glaze.Steer (Has Upto u32 row_set rows_spec)
open Refine.Glaze.Play (key65 Cols)
open Refine.Glaze.Steering (phase coarse turn sign grid)
open Refine.Mldsa (Poly read_spec set_get)
open Refine.Glaze.Ans (get_set q_eq)
open Ch
abbrev Item := I32 × Usize × Usize
/-- One more item among six, after those that are at least as large. -/
def ins {α : Type} (f : α → ℤ) (y : α) : List α → List α
  | [] => [y]
  | z :: l => if f y ≤ f z then z :: ins f y l else y :: z :: l
def put (y : Item) (l : List Item) : List Item := (ins (·.1.val) y l).take 6
def Falls (l : List Item) : Prop := l.Pairwise fun a b => b.1.val ≤ a.1.val

theorem rank_spec (near : Near) (hs : Falls near.val) (size : I32) (k i : Usize) : steer.rank near size k i ⦃ r => r.val = put (size, k, i) near.val ⦄ := by
  have l6 : near.val.length = 6 := near.property
  obtain ⟨a, b, c, d, e, f, h⟩ : ∃ a b c d e f, near.val = [a, b, c, d, e, f] := by
    match near.val, l6 with | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  have : steer.rank_loop near size 6#usize ⦃ r n => n.val ≤ 6 ∧ (∀ j < n.val, size.val ≤ (near.val[j]!).1.val) ∧ (∀ j < 6, n.val ≤ j → (near.val[j]!).1.val < size.val) ∧
      ∀ j < 6, j ≠ n.val → r.val[j]! = near.val[if j < n.val then j else j - 1]! ⦄ := by
    unfold steer.rank_loop
    refine loop.spec_decr_nat (fun y => y.2.val) (fun y => y.2.val ≤ 6 ∧ (∀ j < 6, y.2.val ≤ j → (near.val[j]!).1.val < size.val) ∧
      ∀ j < 6, j ≠ y.2.val → y.1.val[j]! = near.val[if j < y.2.val then j else j - 1]!) _ _ _ ?_ ⟨by simp, fun j h g => by simp at g; omega, fun j h _ => by rw [if_pos (by simpa using h)]⟩
    rintro ⟨u, n⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [steer.rank_loop.body]
    split <;> rename_i g
    · have g : 0 < n.val := g
      obtain ⟨m, em, hm⟩ := minus n 1#usize g
      have hm : m.val = n.val - 1 := hm
      have v : u.val[m.val]! = near.val[m.val]! := by rw [h3 _ (by omega) (by omega), if_pos (by omega)]
      simp only [em, bind_tc_ok, rd (N := 6#usize) u m (by simp; omega), v]
      generalize hx : near.val[m.val]! = x
      obtain ⟨x1, x2, x3⟩ := x
      simp only [uncurry_apply_pair]
      split <;> rename_i z
      · have z : x1.val < size.val := z
        have nx (j) (hj : j < 6) (g : m.val ≤ j) : (near.val[j]!).1.val < size.val := by
          by_cases c : j = m.val
          · rw [c, hx]; exact z
          · exact h2 j hj (by omega)
        split <;> rename_i y
        · have y : n.val < 6 := y
          rw [upd (N := 6#usize) u n _ y, bind_tc_ok]
          refine (spec_ok _).2 ⟨⟨by dsimp only; omega, nx, fun j hj c => ?_⟩, by dsimp only; omega⟩
          dsimp only at c ⊢
          rw [set_get (N := 6#usize) _ _ _ _ y]
          by_cases c' : j = n.val
          · rw [if_pos c', if_neg (by omega), ← hx, hm, c']
          · rw [if_neg c', h3 j hj c']; congr 1; split_ifs <;> omega
        · have y : ¬ n.val < 6 := y
          exact (spec_ok _).2 ⟨⟨by dsimp only; omega, nx, fun j hj c => by dsimp only at c ⊢; rw [h3 j hj (by omega)]; congr 1; split_ifs <;> omega⟩, by dsimp only; omega⟩
      · have z : ¬ x1.val < size.val := z
        refine (spec_ok _).2 ⟨h1, fun j hj => ?_, h2, h3⟩
        by_cases c : j = m.val
        · rw [c, hx]; exact not_lt.1 z
        · have := List.pairwise_iff_getElem.1 hs j m.val (by omega) (by omega) (by omega)
          rw [← getElem!_pos near.val j (by omega), ← getElem!_pos near.val m.val (by omega), hx] at this; dsimp only at this; omega
    · have g : ¬ 0 < n.val := g
      exact (spec_ok _).2 ⟨h1, fun j hj => by omega, h2, h3⟩
  unfold steer.rank
  refine spec_bind this ?_
  rintro ⟨r, n⟩ ⟨h1, h2, h3, h4⟩
  have lr : r.val.length = 6 := r.property
  have key (z : List Item) (lz : z.length = 6) (hz : ∀ j < 6, z[j]! = if j = n.val then (size, k, i) else r.val[j]!) : z = put (size, k, i) near.val := by
    have s0 := h2 0; have s1 := h2 1; have s2 := h2 2; have s3 := h2 3; have s4 := h2 4; have s5 := h2 5
    have t0 := h3 0; have t1 := h3 1; have t2 := h3 2; have t3 := h3 3; have t4 := h3 4; have t5 := h3 5
    have e6 : z = [z[0]!, z[1]!, z[2]!, z[3]!, z[4]!, z[5]!] := by match z, lz with | [_, _, _, _, _, _], _ => rfl
    rw [e6, hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega), hz 4 (by omega), hz 5 (by omega), put]
    have r0 := h4 0; have r1 := h4 1; have r2 := h4 2; have r3 := h4 3; have r4 := h4 4; have r5 := h4 5
    rw [h] at *
    clear hz h2 h3 h4 e6
    generalize n.val = m at *
    interval_cases m <;> simp at * <;> simp [ins, not_le.2, *]
  simp only [uncurry_apply_pair]
  split <;> rename_i g
  · have g : n.val < 6 := g
    rw [upd (N := 6#usize) r n _ g, spec_ok]
    exact key _ (Std.Array.property _) fun j _ => set_get (N := 6#usize) _ _ _ _ g
  · have g : ¬ n.val < 6 := g
    exact (spec_ok _).2 (key _ lr fun j hj => (if_neg (by omega)).symm)

section
variable {α β : Type} (f : α → ℤ)
theorem ins_take (y : α) : ∀ (l : List α) (n : ℕ), (ins f y (l.take n)).take n = (ins f y l).take n
  | _, 0 => by simp
  | [], _ + 1 => by simp
  | z :: l, n + 1 => by
    simp only [List.take_succ_cons, ins]
    split_ifs
    · simp only [List.take_succ_cons, ins_take y l n]
    · cases n <;> simp [List.take_take]
theorem ins_map (g : β → ℤ) (φ : α → β) (h : ∀ a, g (φ a) = f a) (y : α) : ∀ l : List α, (ins f y l).map φ = ins g (φ y) (l.map φ)
  | [] => rfl
  | z :: l => by simp only [ins, List.map_cons, h]; split_ifs <;> simp [ins_map g φ h y l]
theorem ins_pad (y : α) (p : List α) (h : ∀ z ∈ p, f z < f y) : ∀ l : List α, ins f y (l ++ p) = ins f y l ++ p
  | [] => by cases p with | nil => rfl | cons z p => exact if_neg (not_le.2 (h z List.mem_cons_self))
  | z :: l => by simp only [List.cons_append, ins]; split_ifs <;> simp [ins_pad y p h l]
theorem ins_comm (x y : α) : ∀ l : List α, List.orderedInsert (fun i j => f j ≤ f i) x (ins f y l) = ins f y (List.orderedInsert (fun i j => f j ≤ f i) x l)
  | [] => by simp only [ins, List.orderedInsert]
  | z :: l => by
    by_cases a : f y ≤ f z <;> by_cases b : f z ≤ f x <;> by_cases c : f y ≤ f x <;>
      first | omega | simp [ins, List.orderedInsert, a, b, c, ins_comm x y l]
theorem sort_snoc (y : α) : ∀ l : List α, (l ++ [y]).insertionSort (fun i j => f j ≤ f i) = ins f y (l.insertionSort fun i j => f j ≤ f i)
  | [] => rfl
  | z :: l => by simp only [List.cons_append, List.insertionSort_cons, sort_snoc y l, ins_comm]
end

def V (x : Item) : ℤ × ℕ × ℕ := (x.1.val, x.2.1.val, x.2.2.val)
/-- The six first of the places below n, by falling size. -/
def upTo (lo : Common.Vec 6 ℤ) (n : ℕ) : List (ℤ × ℕ × ℕ) :=
  ((((List.finRange (6 * 256)).take n).insertionSort fun i j => |lo j| ≤ |lo i|).map (fun p => (|lo p|, p.val / 256, p.val % 256)) ++ .replicate 6 (-1, 0, 0)).take 6
theorem upTo_falls (lo n) : (upTo lo n).Pairwise fun a b => b.1 ≤ a.1 := by
  have : Std.Total fun i j => |lo j| ≤ |lo i| := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans _ fun i j => |lo j| ≤ |lo i| := ⟨fun _ _ _ a b => b.trans a⟩
  refine List.Pairwise.sublist (List.take_sublist _ _) (List.pairwise_append.2 ⟨List.pairwise_map.2 (List.pairwise_insertionSort _ _), by simp, fun a ha b hb => ?_⟩)
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
  rw [List.eq_of_mem_replicate hb]; have := abs_nonneg (lo p); dsimp only; omega
set_option maxRecDepth 8000 in
theorem upTo_succ (lo) (p : Place6) : upTo lo (p.val + 1) = (ins (·.1) (|lo p|, p.val / 256, p.val % 256) (upTo lo p.val)).take 6 := by
  rw [upTo, upTo, ins_take, List.take_succ_eq_append_getElem (l := List.finRange _) (by simp), List.getElem_finRange, sort_snoc (fun i => |lo i|),
    ins_map (fun i => |lo i|) (·.1) _ (fun _ => rfl), ins_pad]
  · rfl
  · intro z hz; rw [List.eq_of_mem_replicate hz]; have := abs_nonneg (lo p); dsimp only; omega

set_option maxRecDepth 8000 in
theorem upTo_zero {lo} : (Array.repeat 6#usize ((-1)#i32, 0#usize, 0#usize)).val.map V = upTo lo ((0#usize).val * 256) := by
  rw [upTo, show (0#usize).val * 256 = 0 by simp, List.take_zero, Array.repeat_val, List.map_replicate]
  simp [V]

set_option maxRecDepth 8000 in
theorem nearest_spec (low : Std.Array (Std.Array I32 256#usize) 6#usize) (lo : Common.Vec 6 ℤ) (h : LowIs low lo) (hb : ∀ x, |lo x| < 2 ^ 20) :
    steer.nearest low ⦃ r => NearIs r (largest lo) ⦄ := by
  unfold steer.nearest steer.nearest_loop0
  simp only [K_eq, bind_tc_ok]
  refine index_loop _ (fun k (u : Near) => u.val.map V = upTo lo (k * 256)) _ _ _ _ (by simp) upTo_zero ?_ ?_
  · intro k it it' u hk e a
    have hk : k.val < 6 := hk
    simp only [steer.nearest_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have : steer.nearest_loop0_loop0 ⟨0#usize, 256#usize⟩ low u k ⦃ r => r.val.map V = upTo lo ((k.val + 1) * 256) ⦄ := by
      unfold steer.nearest_loop0_loop0
      refine index_loop _ (fun i (u : Near) => u.val.map V = upTo lo (k.val * 256 + i)) _ _ _ _ (by simp) a ?_ ?_
      · intro i it it' u hi e a
        have hi : i.val < 256 := hi
        have g := h ⟨k.val * 256 + i.val, by omega⟩
        have b := abs_lt.1 (hb ⟨k.val * 256 + i.val, by omega⟩)
        have s := upTo_succ lo ⟨k.val * 256 + i.val, by omega⟩
        dsimp only at g s
        rw [show (k.val * 256 + i.val) / 256 = k.val by omega, show (k.val * 256 + i.val) % 256 = i.val by omega] at g s
        simp only [steer.nearest_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rd low k hk]
        rw [rd (N := 256#usize) _ i hi, bind_tc_ok]
        generalize (low.val[k.val]!).val[i.val]! = x at g
        obtain ⟨y, ey, hy⟩ : ∃ y : I32, core.num.I32.abs x = ok y ∧ y.val = |x.val| := by
          unfold core.num.I32.abs
          split <;> rename_i c
          · obtain ⟨y, e, hy⟩ : ∃ y : I32, -. x = ok y ∧ y.val = -x.val := spec_imp_exists (by step*)
            exact ⟨y, e, by rw [hy, abs_of_neg c]⟩
          · exact ⟨x, rfl, (abs_of_nonneg (not_lt.1 c)).symm⟩
        rw [ey, bind_tc_ok]
        refine spec_bind (rank_spec u (List.pairwise_map.1 (a ▸ upTo_falls lo _ : (u.val.map V).Pairwise fun a b => b.1 ≤ a.1) :) y k i) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [hr, ← Nat.add_assoc, s, put, List.map_take, ins_map (fun x : Item => x.1.val) (·.1) V (fun _ => rfl), a, V, hy, g]
      · intro it it' u e a
        simp only [steer.nearest_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rw [a, Nat.succ_mul]; rfl⟩
    exact spec_bind this fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' u e a
    simp only [steer.nearest_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun n => ?_⟩
    have l : (JointTest.bySize lo).length = 6 * 256 := by rw [JointTest.bySize, List.length_insertionSort, List.length_finRange]
    have lu : u.val.length = 6 := u.property
    have := congrArg (·[n.val]?) a
    rw [upTo, show (6#usize).val * 256 = 6 * 256 from rfl, List.take_of_length_le (l := List.finRange _) (by simp), ← JointTest.bySize] at this
    simp only [List.getElem?_map, List.getElem?_take, n.2, if_true] at this
    rw [List.getElem?_append_left (by rw [List.length_map]; omega), List.getElem?_map, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    rw [Glaze.Play.largest_get _ _ (by omega), getElem!_pos u.val _ (by omega)]
    exact Prod.mk.inj (Prod.mk.inj (Option.some.inj this)).2

theorem others_spec (high : Slice Poly) (low near) (hi lo N) (h1 : HighIs high.val hi) (h2 : LowIs low lo) (h3 : NearIs near N) :
    steer.others high low near ⦃ r => OtherIs r hi lo N ⦄ := by
  unfold steer.others steer.others_loop
  refine index_loop _ (fun m (u : Std.Array U32 6#usize) => ∀ n : Fin 6, n.val < m → (u.val[n.val]!).val = (hi (N n) + if 0 ≤ lo (N n) then 1 else -1).val)
    _ _ _ _ (by simp) nofun ?_ ?_
  · intro m it it' u hm e a
    have hm : m.val < 6 := hm
    obtain ⟨g1, g2⟩ := h3 ⟨m.val, hm⟩
    have v1 := h1.2 (N ⟨m.val, hm⟩)
    have v2 := h2 (N ⟨m.val, hm⟩)
    have := (N ⟨m.val, hm⟩).2
    simp only [steer.others_loop.body, e, bind_tc_ok, uncurry_apply_pair, rd near m hm]
    dsimp only at g1 g2
    generalize near.val[m.val]! = x at g1 g2
    obtain ⟨_, k, i⟩ := x
    dsimp only at g1 g2
    rw [← g1, ← g2] at v1 v2
    simp only [uncurry_apply_pair, rds high k (by rw [h1.1]; omega), rd low k (by simp; omega), bind_tc_ok]
    rw [rd (N := 256#usize) _ i (by simp; omega), bind_tc_ok, rd (N := 256#usize) _ i (by simp; omega), bind_tc_ok]
    generalize (high.val[k.val]!).val[i.val]! = y at v1
    generalize (low.val[k.val]!).val[i.val]! = z at v2
    have lt := ZMod.val_lt (hi (N ⟨m.val, hm⟩))
    obtain ⟨d, ed, hd⟩ : ∃ d : U32, (if z ≥ 0#i32 then ok 1#u32 else ok 15#u32) = ok d ∧ d.val = (if 0 ≤ lo (N ⟨m.val, hm⟩) then 1 else -1 : ZMod 16).val ∧ d.val < 16 := by
      rw [← v2]
      by_cases c : 0 ≤ z.val
      · exact ⟨_, if_pos c, by rw [if_pos c]; decide⟩
      · exact ⟨_, if_neg c, by rw [if_neg c]; decide⟩
    rw [ed, bind_tc_ok]
    step as ⟨s, es⟩
    step as ⟨o, eo⟩
    rw [upd (N := 6#usize) u m _ hm, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun n hn => ?_⟩
    rw [set_get (N := 6#usize) _ _ _ _ hm]
    by_cases c : n.val = m.val
    · obtain rfl : n = ⟨m.val, hm⟩ := Fin.ext c
      rw [if_pos rfl, eo, es, v1, hd.1, ZMod.val_add]
    · rw [if_neg c]; exact a n (by omega)
  · intro it it' u e a
    simp only [steer.others_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun n => a n n.2⟩

end Refine.Pingo.St
