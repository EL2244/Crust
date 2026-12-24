import Refine.GraupelKeygen.Proof.Program.PlaceTwins
import Refine.GraupelKeygen.Proof.Program.PlaceFree
/-! # src/placement.rs and src/layout.rs: the placement of key generation -/
noncomputable section
namespace Refine.GraupelKeygen.Program.Place
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust graupel_keygen moulin_mpc Finset Classical
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog.Pl Layout
open Refine.MoulinUnaided.Prog (LayoutIs placesOf layout_new)

theorem rising_ext : ∀ {l l' : List ℕ}, l.Pairwise (· < ·) → l'.Pairwise (· < ·) → (∀ y, y ∈ l ↔ y ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 (.head _)) List.not_mem_nil
  | a :: _, [], _, _, h => absurd ((h a).1 (.head _)) List.not_mem_nil
  | a :: l, b :: l', p, q, h => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 p
    obtain ⟨q1, q2⟩ := List.pairwise_cons.1 q
    obtain rfl : a = b := by
      rcases List.mem_cons.1 ((h a).1 (.head _)) with e | e
      · exact e
      rcases List.mem_cons.1 ((h b).2 (.head _)) with e' | e'
      · exact e'.symm
      have := q1 a e; have := p1 b e'; omega
    refine congrArg _ (rising_ext p2 q2 fun y => ⟨fun m => ?_, fun m => ?_⟩)
    · exact (List.mem_cons.1 ((h y).1 (.tail _ m))).resolve_left fun e => by have := p1 y m; omega
    · exact (List.mem_cons.1 ((h y).2 (.tail _ m))).resolve_left fun e => by have := q1 y m; omega
def sqAt (i : ℕ) : ℕ := if i < 2 then 50 + i else if i < 13 then 48 + 2 * i else 60 + i
theorem squared_eq : squared = (List.range 35).map sqAt := by decide +kernel
theorem square_at : ∀ i < 35, pairs.idxOf (sqAt i, sqAt i) = 73 + i ∧ pairs[73 + i]? = some (sqAt i, sqAt i) := by decide +kernel
theorem pairs_fine : pairs.Nodup ∧ ∀ x ∈ pairs, x.1 ≤ x.2 ∧ x.2 < 95 := by decide +kernel
/-- The empty slots of the squared ciphertexts. -/
def Free (a : ℕ) : Prop := 16384 * 72 + 10878 ≤ a ∧ a < 16384 * 73 ∨ 16384 * 73 + 10878 ≤ a ∧ a < 16384 * 95
theorem free_iff (a : ℕ) : Free a ↔ (∃ i < 35, sqAt i = a / 16384) ∧ ¬ Busy a := by
  unfold Free Busy sqAt
  constructor
  · intro h
    exact ⟨⟨a / 16384 - 60, by omega, by split_ifs <;> omega⟩, by omega⟩
  · rintro ⟨⟨i, hi, e⟩, b⟩
    split_ifs at e <;> omega
theorem count_free (a : ℕ) : Nat.count Free a = min (a - (16384 * 72 + 10878)) 5506 + min (a - (16384 * 73 + 10878)) 349570 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.count_succ, ih]; unfold Free; split_ifs <;> omega
theorem nth_free {n : ℕ} (hn : n < 347409) : Nat.nth Free n = free n := by
  have : Nat.count Free (free n) = n := by rw [count_free]; unfold free; split_ifs <;> omega
  conv_lhs => rw [← this]
  exact Nat.nth_count (by unfold Free free; split_ifs <;> omega)
def freeKind (v : ℕ) : placement.Square := if v < 163464 then .Opened else .Held
theorem opens_iff (x : ℕ) : ((∃ v < 343680, twinKind v = .Opened ∧ twin v 0 = x) ∨ ∃ i < 347409, freeKind i = .Opened ∧ free i = x) ↔
    Source x := by
  unfold Source twinKind freeKind
  refine or_congr ⟨fun ⟨v, a, b, c⟩ => ⟨v, by split_ifs at b; omega, a, c.symm⟩,
    fun ⟨v, a, b, c⟩ => ⟨v, b, by rw [if_neg (by omega), if_neg (by omega)], c.symm⟩⟩
    ⟨fun ⟨v, a, b, c⟩ => ⟨v, by split_ifs at b; omega, c.symm⟩, fun ⟨v, a, c⟩ => ⟨v, by omega, if_pos a, c.symm⟩⟩
theorem source_squared {a : ℕ} (h : Source a) : ∃ i < 35, sqAt i = a / 16384 := by
  rcases h with ⟨t, h1, h2, rfl⟩ | ⟨n, hn, rfl⟩
  · rw [twin, if_neg (by omega)]
    by_cases c : t - 37890 < 16384 * 8
    · exact ⟨0, by omega, by unfold sqAt; rw [if_pos (by omega)]; omega⟩
    · exact ⟨(t - 37890) / 16384 - 6, by omega, by unfold sqAt; split_ifs <;> omega⟩
  · exact ⟨free n / 16384 - 60, by unfold free; split_ifs <;> omega, by unfold sqAt free; split_ifs <;> omega⟩
theorem shown_eq {l : List ℕ} (up : l.Pairwise (· < ·)) (h : ∀ y, y ∈ l ↔ Shown 95 73 35 sqAt Source y) : l = shown := by
  refine rising_ext up (List.Pairwise.filter _ List.pairwise_lt_range') fun y => (h y).trans ?_
  rw [shown, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, c, hc, s, rfl⟩
    refine ⟨by omega, _, s, ?_⟩
    rw [prod, show (16384 * sqAt i + c) / 16384 = sqAt i by omega, (square_at i hi).1]; omega
  · rintro ⟨-, a, s, rfl⟩
    obtain ⟨i, hi, e⟩ := source_squared s
    refine ⟨i, hi, a % 16384, by omega, by rwa [e, Nat.div_add_mod], ?_⟩
    rw [prod, ← e, (square_at i hi).1, add_assoc 95]

variable [Ext]
/-- The two sets at their places, with no tie yet. -/
def Sets (l : List mac.Placed) : Prop := ∃ A B, l = [A, B] ∧
  (Sited A 1 (3 * 85658) 0 ∧ ∀ a ∈ A.carried.val, a.val = U32.max) ∧ Sited B 16 (3 * 1) 85658 ∧ ∀ a ∈ B.carried.val, a.val = U32.max
theorem place_sets {needs : placement.Needs} (hm : needs.masks.val = 3) {x y : placement.Set} (hs : needs.sets.val = [x, y])
    (hx : x.rows.val = 1 ∧ x.masks.val = 256974) (hy : y.rows.val = 16 ∧ y.masks.val = 3) :
    placement.place needs ⦃ r => Sets r.1.val ∧ StacksAre r.2.1 ∧ Tk r.2.2 (· < 85674) ⦄ := by
  have hl : needs.sets.len.val = 2 := by simp [hs]
  let top (i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then 85658 else 85674
  have each (i : Usize) (hi : i.val < 2) : let z := needs.sets.val[i.val]!
      z.rows.val * ((z.masks.val + 3 - 1) / 3) = top (i + 1) - top i ∧ top i ≤ top (i + 1) ∧ top (i + 1) ≤ 85674 := by
    obtain e | e : i.val = 0 ∨ i.val = 1 := by omega
    all_goals simp [e, hs, top, hx, hy]
  unfold placement.place
  refine spec_bind (Pₘ := fun r => Tk r.1 (· < 85674) ∧ r.2.val.length = 2 ∧
    ∀ s < 2, nats r.2.val[s]!.val = (List.range (top (s + 1) - top s)).map (top s + ·)) ?_ ?_
  · unfold placement.place_loop0
    refine index_loop _ (fun i (x : placement.Taken × Usize × alloc.vec.Vec (alloc.vec.Vec U32)) => Tk x.1 (· < top i) ∧
      x.2.1.val = top i ∧ x.2.2.val.length = i ∧ ∀ s < i, nats x.2.2.val[s]!.val = (List.range (top (s + 1) - top s)).map (top s + ·))
      _ _ _ _ (by simp) ⟨Tk.none.congr (by simp [top]), rfl, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨t, next, pl⟩ hi e ⟨h1, h2, h3, h4⟩
      rw [hl] at hi
      dsimp only at h1 h2 h3 h4
      obtain ⟨e1, e2, e3⟩ := each i hi
      simp only [placement.place_loop0.body, e, bind_tc_ok]
      refine spec_bind (vec_at _ (by simp [hs]; omega)) fun a ha => spec_bind (vec_at _ (by simp [hs]; omega)) fun b hb => ?_
      refine spec_bind (ceil_is hm (by decide)) fun d hd => ?_
      refine spec_bind (mul_is (n := top (i + 1) - top i) (by rw [hd, ha, hb]; exact e1) (by omega)) fun c hc => ?_
      refine spec_bind (first_spec h1 (g := (top i + ·)) (fun _ _ h => by simpa using h)
        (fun v => ⟨fun h => ⟨v - top i, by omega⟩, ?_⟩) fun j hj => by omega) ?_
      · rintro ⟨j, rfl⟩; exact ⟨by omega, by omega⟩
      rintro ⟨v, t'⟩ ⟨r1, r2⟩
      refine spec_bind (push_is pl v (by omega)) fun pl' hp => ?_
      refine spec_bind (add_is (n := top (i + 1)) (by omega) (by omega)) fun n' hn => (spec_ok _).2
        ⟨_, rfl, r2.congr fun z => ⟨?_, fun q => ?_⟩, hn, by simp [hp, h3], fun s lt => ?_⟩
      · rintro (q | ⟨j, hj, rfl⟩) <;> omega
      · by_cases w : z < top i
        exacts [.inl w, .inr ⟨z - top i, by omega, by omega⟩]
      · dsimp only
        rw [hp, bang_push, h3]
        split_ifs with c
        exacts [by subst c; exact hc ▸ r1, h4 s (by omega)]
    · rintro it it' ⟨t, next, pl⟩ e ⟨h1, -, h3, h4⟩
      simp only [placement.place_loop0.body, e, bind_tc_ok]
      rw [hl] at h1 h3 h4
      exact (spec_ok _).2 ⟨_, rfl, h1, h3, h4⟩
  rintro ⟨t, pl⟩ ⟨b1, b2, b3⟩
  dsimp only at b1 b2 b3
  refine spec_bind (ceil_is slots_val (by decide)) fun n hn => ?_
  have hn : n.val = 6 := by
    have := b1.tight 85674 fun _ h => h; have := b1.lt (a := 85673) (by omega)
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hn
    omega
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun m hm' => ?_
  refine spec_bind (stacks_new (by rw [deref_val, hm'.1, hn]; simp [nats, hm, List.range_succ])) fun S hS => ?_
  refine spec_bind (Pₘ := fun l => Sets l.val) ?_ fun l h => (spec_ok _).2 ⟨h, hS, b1⟩
  unfold placement.place_loop1
  refine index_loop _ (fun i (l : alloc.vec.Vec mac.Placed) => if i = 0 then l.val = [] else if i = 1 then
    ∃ A, l.val = [A] ∧ Sited A 1 (3 * 85658) 0 ∧ ∀ a ∈ A.carried.val, a.val = U32.max else Sets l.val) _ _ _ _ (by simp) (if_pos rfl ▸ rfl) ?_ ?_
  · intro i it it' l hi e h
    rw [hl] at hi
    simp only [placement.place_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ (b2 ▸ hi)) fun v hv => ?_
    refine spec_bind (of_eq (clone_vec (fun _ => rfl) v)) fun v' e' => ?_
    refine spec_bind (vec_at _ (by simp [hs]; omega)) fun a ha => spec_bind (vec_at _ (by simp [hs]; omega)) fun b hb => ?_
    have p := b3 i hi
    rw [← hv, ← e'] at p
    obtain c | c : i.val = 0 ∨ i.val = 1 := by omega
    all_goals rw [c] at p ha hb h ⊢
    · refine spec_bind (placed_new hS (n := 1) (s := 85658) (first := 0) (by decide) (by decide) p (by simp [ha, hs, hx])
        (by simp [hb, hs, hx])) fun P hP => ?_
      rw [if_pos rfl] at h
      refine spec_bind (push_is l P (by simp [h])) fun l' hl' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_neg (by decide), if_pos rfl]
      exact ⟨P, by simp [hl', h], hP⟩
    · refine spec_bind (placed_new hS (n := 16) (s := 1) (first := 85658) (by decide) (by decide) (by simpa [top] using p) (by simp [ha, hs, hy])
        (by simp [hb, hs, hy])) fun P hP => ?_
      rw [if_neg (by decide), if_pos rfl] at h
      obtain ⟨A, h, hA⟩ := h
      refine spec_bind (push_is l P (by simp [h])) fun l' hl' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_neg (by decide), if_neg (by decide)]
      exact ⟨A, P, by simp [hl', h], hA, hP⟩
  · intro it it' l e h
    simp only [placement.place_loop1.body, e, bind_tc_ok]
    rw [hl] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem take_sets {l : alloc.vec.Vec mac.Placed} (h : Sets l.val) :
    placement.Placement.new_loop0 ⟨0#usize, l.len⟩ l (alloc.vec.Vec.new Bool) ⦃ t => Tk t (Rowed 257022) ⦄ := by
  obtain ⟨A, B, e0, ⟨hA, -⟩, hB, -⟩ := h
  have hl : l.len.val = 2 := by simp [e0]
  unfold placement.Placement.new_loop0
  refine index_loop _ (fun s t => Tk t (Rowed (if s = 0 then 0 else if s = 1 then 256974 else 257022))) _ _ _ _ (by simp)
    (Tk.none.congr (by simp [Rowed])) ?_ ?_
  · intro s it it' t hs e ht
    rw [hl] at hs
    simp only [placement.Placement.new_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ (by simp [e0]; omega)) fun P hP => ?_
    obtain c | c : s.val = 0 ∨ s.val = 1 := by omega
    all_goals rw [c] at ht hP ⊢; rw [e0] at hP; subst hP
    · exact spec_bind (take_rows_spec hA (by decide) ht) fun u hu => (spec_ok _).2 ⟨_, rfl, hu⟩
    · exact spec_bind (take_rows_spec hB (by decide) ht) fun u hu => (spec_ok _).2 ⟨_, rfl, hu⟩
  · intro it it' t e ht
    simp only [placement.Placement.new_loop0.body, e, bind_tc_ok]
    rw [hl] at ht
    exact (spec_ok _).2 ⟨_, rfl, ht⟩
def twinPairs (n : ℕ) : List (ℕ × ℕ) := rowPairs 6 ++ (List.range n).map fun b => (36 + 2 * b, 36 + 2 * b + 1)
theorem twin_pairs {v : alloc.vec.Vec (Two .Usize)} (hv : twos v.val = rowPairs 6) {f b : Usize} (hf : f.val = 36) (hb : b.val = 19) :
    placement.Placement.new_loop2 ⟨0#usize, b⟩ f v ⦃ w => twos w.val = twinPairs 19 ⦄ := by
  unfold placement.Placement.new_loop2
  refine index_loop _ (fun i (w : alloc.vec.Vec (Two .Usize)) => twos w.val = twinPairs i) _ _ _ _ (by simp)
    (by simpa [twinPairs] using hv) ?_ ?_
  · intro i it it' w hi e hw
    have len : w.val.length = 54 + i := by rw [← twos_len, hw, twinPairs, List.length_append, List.length_map, List.length_range]; rfl
    simp only [placement.Placement.new_loop2.body, e, bind_tc_ok]
    refine spec_bind (mul_is (n := 2 * i) rfl (by omega)) fun a1 h1 => spec_bind (add_is (n := 36 + 2 * i) (by omega) (by omega)) fun a2 h2 => ?_
    refine spec_bind (mul_is (n := 2 * i) rfl (by omega)) fun a3 h3 => spec_bind (add_is (n := 36 + 2 * i) (by omega) (by omega)) fun a4 h4 => ?_
    refine spec_bind (add_is (n := 36 + 2 * i + 1) (by rw [h4]; rfl) (by omega)) fun a5 h5 => ?_
    refine spec_bind (push_is w _ (by omega)) fun w' hw' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hw', twos_push _ (a := a2) (b := a5) rfl, hw, h2, h5, twinPairs, twinPairs, List.range_succ, List.map_append, List.append_assoc]; rfl
  · intro it it' w e hw
    simp only [placement.Placement.new_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hb ▸ hw⟩
theorem square_pairs {s : alloc.vec.Vec Usize} (hs : nats s.val = (List.range 35).map sqAt) {v : alloc.vec.Vec (Two .Usize)}
    (hv : twos v.val = twinPairs 19) {c : Usize} (hc : c.val = 74) :
    placement.Placement.new_loop3 ⟨0#usize, s.len⟩ s v c ⦃ r => twos r.1.val = pairs ∧ r.2.val = 95 ⦄ := by
  have hl : s.len.val = 35 := by simpa using nats_len hs
  unfold placement.Placement.new_loop3
  refine index_loop _ (fun i (x : alloc.vec.Vec (Two .Usize) × Usize) =>
    twos x.1.val = twinPairs 19 ++ (List.range i).map (fun i => (sqAt i, sqAt i)) ∧ x.2.val = max 74 (60 + i)) _ _ _ _ (by simp)
    ⟨by simpa using hv, hc⟩ ?_ ?_
  · rintro i it it' ⟨w, n⟩ hi e ⟨h1, h2⟩
    rw [hl] at hi
    dsimp only at h1 h2
    have len : w.val.length = 73 + i := by rw [← twos_len, h1, List.length_append, List.length_map, List.length_range]; rfl
    have sq : sqAt i < 74 ∧ i.val < 14 ∨ sqAt i = 60 + i ∧ 14 ≤ i.val := by unfold sqAt; split_ifs <;> omega
    simp only [placement.Placement.new_loop3.body, e, bind_tc_ok]
    refine spec_bind (nats_vec_at hs hi) fun a ha => spec_bind (nats_vec_at hs hi) fun b hb => ?_
    refine spec_bind (push_is w _ (by omega)) fun w' hw' => spec_bind (nats_vec_at hs hi) fun d hd => ?_
    have pw : twos w'.val = twinPairs 19 ++ (List.range (i + 1)).map (fun i => (sqAt i, sqAt i)) := by
      rw [hw', twos_push _ (a := a) (b := b) rfl, h1, ha, hb, List.range_succ, List.map_append, List.append_assoc]; rfl
    refine ite_spec (fun q => ?_) fun q => ?_
    · have q : n.val ≤ d.val := by scalar_tac
      refine spec_bind (nats_vec_at hs hi) fun f hf => spec_bind (add_is (n := f + 1) rfl (by omega)) fun g hg =>
        (spec_ok _).2 ⟨_, rfl, pw, by dsimp only; omega⟩
    · have q : ¬ n.val ≤ d.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, pw, by dsimp only; omega⟩
  · rintro it it' ⟨w, n⟩ e ⟨h1, h2⟩
    simp only [placement.Placement.new_loop3.body, e, bind_tc_ok]
    rw [hl] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1.trans (by decide +kernel), h2⟩
theorem Sets.are {l} (h : Sets l) : SetsAre l [] := by
  obtain ⟨A, B, e, ⟨a, a'⟩, b⟩ := h
  refine ⟨A, B, e, ⟨a, fun k hk => ?_, nofun⟩, b⟩
  have lt : k < A.carried.val.length := by rw [a.carried]; omega
  rw [getElem!_pos _ k lt, a' _ (List.getElem_mem lt)]
  cases carrier k <;> simp

theorem new_spec {x : placement.Needs} (hm : x.masks.val = 3) {a b : placement.Set} (hs : x.sets.val = [a, b])
    (ha : a.rows.val = 1 ∧ a.masks.val = 256974) (hb : b.rows.val = 16 ∧ b.masks.val = 3)
    (t1 : Regions x.twins.val 3 (fun i => [0, 153728, 159360, 343680][i]!) twinKind)
    (f1 : Regions x.free.val 2 (fun i => [0, 163464, 347409][i]!) freeKind) (tosses : x.tosses.val = 3) :
    placement.Placement.new x ⦃ pl => PlacementIs pl ⦄ := by
  unfold placement.Placement.new
  refine spec_bind (place_sets hm hs ha hb) ?_
  rintro ⟨sets, S, places⟩ ⟨a1, a2, a3⟩
  refine spec_bind (stacks_ciphertexts a2) fun ft hft => spec_bind (take_sets a1) fun s0 h0 => ?_
  refine spec_bind (twin_slots_spec (l := x.twins.deref) (by simpa using t1) rfl a2 a3 hft) ?_
  rintro ⟨twins, tc⟩ ⟨d1, d2⟩
  refine spec_bind (mul_is (n := 687360) (by have := d1.len; simp at this ⊢; omega) (by omega)) fun w hw => ?_
  refine spec_bind (take_twins h0 d1 hw) fun s2 h2 => ?_
  refine spec_bind (add_is (n := 74) (by rw [hft, show tc.val = _ from d2]) (by omega)) fun fixed hf => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun asked ha => ?_
  refine spec_bind (total_spec (l := x.free.deref) (by simpa using f1)) fun need hn => ?_
  have hn : need.val = 347409 := hn
  refine spec_bind (of_eq (a := alloc.vec.Vec.deref_mut asked) rfl) ?_
  rintro _ rfl
  refine spec_bind (twin_squares_spec (l := x.twins.deref) (by simpa using t1) rfl (tw := twins.deref) (by simpa using d1)
    (a := asked.slice) ⟨?_, fun j => ?_, Tk.none.congr (by simp)⟩) ?_
  · show asked.val.length = _
    rw [ha.1, List.length_replicate, hf]
  · show asked.val[j]! = true ↔ _
    rw [ha.1, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp
  rintro ⟨asked', o1⟩ ⟨g1, g2, g3⟩
  refine spec_bind (squared_spec h2 (by simpa using g1) (fun j => by rw [← asks_iff]; simpa using g2 j) hn) fun sq hs => ?_
  rw [squared_eq] at hs
  have hs' : nats sq.deref.val = (List.range 35).map sqAt := by rw [deref_val]; exact hs
  have small (i : ℕ) (hi : i < 35) : sqAt i < 176 := by unfold sqAt; split_ifs <;> omega
  refine spec_bind (free_slots_spec hs' small h2 (fun i j _ _ => by unfold sqAt; split_ifs <;> omega) (F := Free) free_iff
    (by rw [hn, count_free]; omega) (by omega)) fun fr hfree => ?_
  rw [hn] at hfree
  have hfree := nats_congr hfree fun i hi => nth_free hi
  refine spec_bind (free_squares_spec g3 (l := x.free.deref) (by simpa using f1) (v := fr.deref) (f := free)
    (by rw [deref_val]; exact hfree) (fun i hi => ⟨?_, ?_⟩) fun i _ j _ e => free_inj e) fun o2 ho => ?_
  · rintro ⟨v, hv, -, e⟩
    exact twin_ne_free hv (by decide) e
  · have := free_lt (n := i) hi; omega
  refine spec_bind (stacks_pairs a2) fun p0 hp0 => spec_bind (sub_is (n := 38) (by omega)) fun i3 h3 => ?_
  refine spec_bind (div_is (d := 2) rfl (by decide)) fun i4 h4 => spec_bind (twin_pairs hp0 hft (by omega)) fun p1 hp => ?_
  have pl : p1.len.val = 73 := by
    have := congrArg List.length hp
    rw [twos_len] at this
    simpa using this.trans (by decide +kernel)
  refine spec_bind (opened_spec hs' small (ho.congr opens_iff) 95 (by omega)) ?_
  rintro runs ⟨r1, r2, r3⟩
  rw [pl] at r1 r3
  refine spec_bind (square_pairs hs hp hf) ?_
  rintro ⟨p2, cts⟩ ⟨q1, q2⟩
  have sh : placesOf 95 runs.val = shown := shown_eq r2 fun y => (r3 y).trans (and_iff_left_of_imp fun ⟨i, _, c, _, _, e⟩ => by omega)
  refine spec_bind (layout_new (ps := p2.deref) (runs := runs.deref) q2 ⟨by norm_num, by rw [pairs_len]; norm_num⟩ (by rw [deref_val]; exact q1)
    pairs_fine.1 pairs_fine.2 (fun r hr => ?_) (by simpa using r2)) ?_
  · obtain ⟨⟨i, hi, e⟩, q⟩ := r1 r (by simpa using hr)
    exact ⟨⟨_, e ▸ (square_at i hi).2⟩, q⟩
  rintro L ⟨l1, l2, l3⟩
  rw [deref_val, sh] at l1
  refine spec_bind (starts_spec (l := x.twins.deref) (by simpa using t1)) fun ts hts => ?_
  refine spec_bind (starts_spec (l := x.free.deref) (by simpa using f1)) fun fs hfs => (spec_ok _).2 ?_
  exact ⟨l1, l2 ▸ tosses, l3 ▸ rfl, a1.are, d1, hfree, hts, hfs⟩
theorem placement_is : layout.placement ⦃ pl => PlacementIs pl ⦄ := by
  unfold layout.placement
  simp only [lift, bind_tc_ok]
  refine new_spec rfl (a := ⟨_, _⟩) (b := ⟨_, _⟩) rfl ⟨rfl, by simp [global_simps]⟩ ⟨by simp [global_simps], rfl⟩
    ⟨rfl, rfl, fun i hi => ?_, fun i hi v v1 v2 => ?_, fun i hi => ?_, by simp⟩
    ⟨rfl, rfl, fun i hi => ?_, fun i hi v v1 v2 => ?_, fun i hi => ?_, by simp⟩ rfl
  · interval_cases i <;> simp [alloc.slice.Slice.into_vec, global_simps]
  · interval_cases i <;> simp [alloc.slice.Slice.into_vec] at v1 v2 ⊢ <;> unfold twinKind <;> split_ifs <;> first | rfl | omega
  · interval_cases i <;> simp
  · interval_cases i <;> simp [alloc.slice.Slice.into_vec, global_simps]
  · interval_cases i <;> simp [alloc.slice.Slice.into_vec, freeKind] at v1 v2 ⊢ <;> omega
  · interval_cases i <;> simp
end Refine.GraupelKeygen.Program.Place
