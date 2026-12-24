import Refine.Glaze.Proof.Steer.Image
/-! # The six places nearest an edge, and the moves -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop centre1 Poly intProduct)
open Ans (q_eq get_set)
open Comb (vec_read format_set)

theorem grid_succ (m n : ℕ) : grid (m + 1) n = grid m n ++ (List.range n).map (m, ·) := by simp [grid, List.range_succ]
theorem in_grid {m n : ℕ} {p : ℕ × ℕ} : p ∈ grid m n ↔ p.1 < m ∧ p.2 < n := by
  obtain ⟨a, b⟩ := p
  simp only [grid, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, h, _, h', e1, e2⟩ => ⟨e1 ▸ h, e2 ▸ h'⟩, fun ⟨h, h'⟩ => ⟨a, h, b, h', rfl, rfl⟩⟩
/-- The scan holds the first largest place of the list L among those outside N, with its size, or nothing yet. -/
def Top (f : ℕ × ℕ → ℤ) (N L : List (ℕ × ℕ)) (p : ℕ × ℕ) (size : ℤ) : Prop :=
  match (L.filter (· ∉ N)).argmax f with
  | none => p = (0, 0) ∧ size = -1
  | some y => p = y ∧ size = f y
theorem Top.skip {f N L p size x} (h : Top f N L p size) (hx : x ∈ N) : Top f N (L ++ [x]) p size := by
  unfold Top at h ⊢
  rwa [List.filter_append, List.filter_cons_of_neg (by simpa using hx), List.filter_nil, List.append_nil]
theorem Top.next {f N L p size x} (h : Top f N L p size) (hx : x ∉ N) (h0 : 0 ≤ f x) :
    (size < f x → Top f N (L ++ [x]) x (f x)) ∧ (¬ size < f x → Top f N (L ++ [x]) p size) := by
  unfold Top at h ⊢
  rw [List.filter_append, List.filter_cons_of_pos (by simpa using hx), List.filter_nil, List.argmax_concat]
  cases e : (L.filter (· ∉ N)).argmax f with
  | none => rw [e] at h; exact ⟨fun _ => ⟨rfl, rfl⟩, fun c => absurd (by omega) c⟩
  | some y =>
    rw [e] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun c => by simp [c], fun c => by simp [c]⟩

variable (S : Steering.Key) (lo : ℕ → ℕ → ℤ)
theorem near_length (n : ℕ) : (near S lo n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [near, ih]
/-- The places lie in the grid and differ. -/
theorem near_fresh (hk : 1 ≤ S.P.k) (n : ℕ) (hn : n < 256) : ∃ y, ((grid S.P.k 256).filter (· ∉ near S lo n)).argmax (fun p => |lo p.1 p.2|) = some y ∧
    y.1 < S.P.k ∧ y.2 < 256 ∧ y ∉ near S lo n := by
  obtain ⟨j, hj, hj'⟩ : ∃ j < 256, (0, j) ∉ near S lo n := by
    by_contra c
    push Not at c
    have sub : ((List.range 256).map fun j => ((0, j) : ℕ × ℕ)) ⊆ near S lo n := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; exact c j (List.mem_range.1 hj)
    have := (List.subperm_of_subset (List.nodup_range.map fun _ _ e => (Prod.mk.inj e).2) sub).length_le
    rw [near_length] at this
    simp at this; omega
  cases e : ((grid S.P.k 256).filter (· ∉ near S lo n)).argmax (fun p => |lo p.1 p.2|) with
  | none =>
    have : ((0, j) : ℕ × ℕ) ∈ (grid S.P.k 256).filter (· ∉ near S lo n) := List.mem_filter.2 ⟨in_grid.2 ⟨hk, hj⟩, by simpa using hj'⟩
    rw [List.argmax_eq_none.1 e] at this; cases this
  | some y =>
    obtain ⟨a, b⟩ := List.mem_filter.1 (List.argmax_mem e)
    exact ⟨y, rfl, (in_grid.1 a).1, (in_grid.1 a).2, by simpa using b⟩
theorem near_ok (hk : 1 ≤ S.P.k) (n : ℕ) (hn : n ≤ 256) : (near S lo n).Nodup ∧ ∀ y ∈ near S lo n, y.1 < S.P.k ∧ y.2 < 256 := by
  induction n with
  | zero => exact ⟨List.nodup_nil, nofun⟩
  | succ n ih =>
    obtain ⟨y, e, a, b, c⟩ := near_fresh S lo hk n (by omega)
    obtain ⟨i1, i2⟩ := ih (by omega)
    rw [near, e, Option.getD_some]
    refine ⟨List.Nodup.append i1 (List.nodup_singleton _) (by simpa using c), fun z hz => ?_⟩
    rcases List.mem_append.1 hz with h | h
    · exact i2 z h
    · rw [List.mem_singleton.1 h]; exact ⟨a, b⟩

abbrev place (x : Usize × Usize) : ℕ × ℕ := (x.1.val, x.2.val)
variable {S lo}
theorem scan_spec (v : Slice Ints) (hv : Has i64 v.val S.P.k lo) (hb : ∀ k i, |lo k i| < 2 ^ 30) (N : List (ℕ × ℕ))
    (taken : Vec (Std.Array Bool 256#usize)) (n : Usize) (hn : n.val = S.P.k) (lt : taken.val.length = S.P.k)
    (ht : ∀ k < S.P.k, ∀ i < 256, (taken.val[k]!).val[i]! = true ↔ (k, i) ∈ N) :
    steer.nearest_loop0_loop0 ⟨0#usize, n⟩ v taken 0#usize 0#usize (-1)#i64 ⦃ a b =>
      (a.val, b.val) = (((grid S.P.k 256).filter (· ∉ N)).argmax fun p => |lo p.1 p.2|).getD (0, 0) ⦄ := by
  unfold steer.nearest_loop0_loop0
  refine index_loop _ (fun k (s : Usize × Usize × I64) => Top (fun p => |lo p.1 p.2|) N (grid k 256) (s.1.val, s.2.1.val) s.2.2.val)
    _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨a, b, sz⟩ hk e h
    have hk : k.val < S.P.k := hn ▸ hk
    simp only [steer.nearest_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (?_ : WP.spec _ fun s : Usize × Usize × I64 =>
      Top (fun p => |lo p.1 p.2|) N (grid (k.val + 1) 256) (s.1.val, s.2.1.val) s.2.2.val) fun s hs => (spec_ok _).2 ⟨_, rfl, hs⟩
    unfold steer.nearest_loop0_loop0_loop0
    refine index_loop _ (fun i (s : Usize × Usize × I64) => Top (fun p => |lo p.1 p.2|) N
      (grid k.val 256 ++ (List.range i).map (k.val, ·)) (s.1.val, s.2.1.val) s.2.2.val) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
    · rintro i it it' ⟨a, b, sz⟩ hi e h
      have hi : i.val < 256 := hi
      dsimp only at h
      simp only [steer.nearest_loop0_loop0_loop0.body, e, bind_tc_ok, List.range_succ, List.map_append, List.map_singleton,
        ← List.append_assoc]
      step with vec_read taken k (lt ▸ hk) as ⟨r, er⟩
      step with Mldsa.read_spec r i hi as ⟨t, et⟩
      have tn : t = true ↔ (k.val, i.val) ∈ N := by rw [et, er]; exact ht _ hk _ hi
      split
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, h.skip (tn.1 c)⟩
      · rename_i c
        have nx := h.next (x := (k.val, i.val)) (fun m => c (tn.2 m)) (abs_nonneg _)
        have bd := abs_lt.1 (hb k.val i.val)
        step with slice_read v k (hv.1 ▸ hk) as ⟨r1, er1⟩
        step with Mldsa.read_spec r1 i hi as ⟨x, ex⟩
        have xv : x.val = lo k.val i.val := by rw [ex, er1]; exact hv.2 _ hk _ hi
        step with abs_spec x (by omega) as ⟨y, ey⟩
        rw [xv] at ey
        split
        · rename_i d
          have d : sz.val < y.val := d
          step with slice_read v k (hv.1 ▸ hk) as ⟨r2, er2⟩
          step with Mldsa.read_spec r2 i hi as ⟨x2, ex2⟩
          have xv2 : x2.val = lo k.val i.val := by rw [ex2, er2]; exact hv.2 _ hk _ hi
          step with abs_spec x2 (by omega) as ⟨y2, ey2⟩
          refine ⟨_, rfl, ?_⟩
          dsimp only
          rw [ey2, xv2]; exact nx.1 (ey ▸ d)
        · rename_i d
          have d : ¬ sz.val < y.val := d
          exact (spec_ok _).2 ⟨_, rfl, nx.2 (ey ▸ d)⟩
    · rintro it it' ⟨a, b, sz⟩ e h
      simp only [steer.nearest_loop0_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [grid_succ]; exact h⟩
  · rintro it it' ⟨a, b, sz⟩ e h
    simp only [steer.nearest_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hn, Top] at h
    split at h <;> rename_i c <;> rw [c] <;> exact h.1

theorem near_spec (hk : 1 ≤ S.P.k) (v : Slice Ints) (hv : Has i64 v.val S.P.k lo) (hb : ∀ k i, |lo k i| < 2 ^ 30)
    (taken : Vec (Std.Array Bool 256#usize)) (n : Usize) (hn : n.val = S.P.k) (lt : taken.val.length = S.P.k)
    (ht : ∀ k < S.P.k, ∀ i < 256, (taken.val[k]!).val[i]! = false) (a0 : Std.Array (Usize × Usize) 6#usize) :
    steer.nearest_loop0 ⟨0#usize, 6#usize⟩ v n a0 taken ⦃ a => ∀ j < 6, place a.val[j]! = (near S lo 6)[j]! ⦄ := by
  unfold steer.nearest_loop0
  refine index_loop _ (fun m (s : Std.Array (Usize × Usize) 6#usize × Vec (Std.Array Bool 256#usize)) =>
    (∀ j < m, place s.1.val[j]! = (near S lo m)[j]!) ∧ s.2.val.length = S.P.k ∧
    ∀ k < S.P.k, ∀ i < 256, (s.2.val[k]!).val[i]! = true ↔ (k, i) ∈ near S lo m) _ _ _ _ (by simp)
    ⟨nofun, lt, fun k hk i hi => by rw [ht k hk i hi]; simp [near]⟩ ?_ ?_
  · rintro m it it' ⟨a, t⟩ hm e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hm : m.val < 6 := hm
    simp only [steer.nearest_loop0.body, e, bind_tc_ok]
    step with scan_spec v hv hb (near S lo m.val) t n hn h2 h3 as ⟨i, i1, ei⟩
    obtain ⟨y, ey, y1, y2, -⟩ := near_fresh S lo hk m.val (by omega)
    have nx : near S lo (m.val + 1) = near S lo m.val ++ [(i.val, i1.val)] := by rw [near, ← ei]
    rw [ey, Option.getD_some] at ei
    rw [← ei] at y1 y2
    dsimp only at y1 y2
    step as ⟨r, back, er, eb⟩
    step as ⟨r1, er1⟩
    step as ⟨a2, ea2⟩
    have s' : (back r1).val = t.val.set i.val (t.val[i.val].set i1 true) := by rw [eb, er1, er, alloc.vec.Vec.set_val_eq]
    have ln := near_length S lo m.val
    refine ⟨_, rfl, fun j hj => ?_, by simp [s', h2], fun k hk j hj => ?_⟩ <;> dsimp only
    · rw [ea2, Mldsa.set_get _ _ _ _ hm, nx]
      by_cases c : j = m.val
      · rw [if_pos c, c, getElem!_pos _ _ (by simp [ln]), List.getElem_append_right (by omega)]; simp [ln]
      · rw [if_neg c, h1 j (by omega), getElem!_pos (_ ++ _) _ (by simp [ln]; omega), List.getElem_append_left (by omega),
          getElem!_pos _ _ (by omega)]
    · rw [s', row_set _ _ _ _ y2, nx, List.mem_append, List.mem_singleton, Prod.mk.injEq, ← h3 k hk j hj]
      split <;> simp [*]
  · rintro it it' ⟨a, t⟩ e ⟨h1, -⟩
    simp only [steer.nearest_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

/-- The moves of the first n bits of a choice. -/
def moveTo (S : Steering.Key) (lo : ℕ → ℕ → ℤ) (choice n k i : ℕ) : ℤ :=
  if ∃ j < n, choice.testBit j ∧ (near S lo 6)[j]! = (k, i) then (if 0 ≤ lo k i then 1 else -1) else 0
theorem bit_eq (c : I32) (n : Usize) (ch : ℕ) (hc : c.val = ch) (h : ch < 64) (hn : n.val < 6) :
    (c >>> n : Result I32) ⦃ i => ((i &&& 1#i32) = 1#i32 ↔ ch.testBit n.val) ⦄ := by
  have key : ∀ ch : Fin 64, ∀ n : Fin 6, ((BitVec.ofNat 32 ch.val).sshiftRight n.val &&& 1#32 = 1#32 ↔ ch.val.testBit n.val) := by
    decide
  step as ⟨i, e1, e2⟩
  have cb : c.bv = BitVec.ofNat 32 ch := by
    apply BitVec.eq_of_toInt_eq
    rw [show c.bv.toInt = c.val from rfl, hc, BitVec.toInt_ofNat']
    exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
  rw [← key ⟨ch, h⟩ ⟨n.val, hn⟩, ← cb, ← e2]
  exact ⟨fun e => congrArg IScalar.bv e, fun e => IScalar.eq_of_val_eq (congrArg BitVec.toInt e)⟩
theorem moves_spec (hk : 1 ≤ S.P.k) (v : Vec Ints) (hv : Has i64 v.val S.P.k lo) (a : Std.Array (Usize × Usize) 6#usize)
    (ha : ∀ j < 6, place a.val[j]! = (near S lo 6)[j]!) (c : I32) (ch : ℕ) (hc : c.val = ch) (h64 : ch < 64)
    (hi : ℕ → ℕ → ℤ) (hr : ∀ k i, 0 ≤ hi k i ∧ hi k i < 16) (w : Vec Poly) (hw : Has u32 w.val S.P.k hi) (m : Vec Ints)
    (hm : Has i64 m.val S.P.k fun _ _ => 0) : steer.choose_loop1_loop0 ⟨0#usize, 6#usize⟩ v a c w m ⦃ w' m' =>
      Has u32 w'.val S.P.k (fun k i => (hi k i + move S lo ch k i) % 16) ∧ Has i64 m'.val S.P.k (move S lo ch) ⦄ := by
  obtain ⟨nd, inside⟩ := near_ok S lo hk 6 (by omega)
  have ln := near_length S lo 6
  unfold steer.choose_loop1_loop0
  refine index_loop _ (fun n (s : Vec Poly × Vec Ints) => Has u32 s.1.val S.P.k (fun k i => (hi k i + moveTo S lo ch n k i) % 16) ∧
    Has i64 s.2.val S.P.k (moveTo S lo ch n)) _ _ _ _ (by simp)
    ⟨⟨hw.1, fun k hk i h => by have := hr k i; rw [hw.2 k hk i h]; show _ = (_ + moveTo S lo ch 0 k i) % 16; rw [moveTo, if_neg (by simp)]; omega⟩,
      hm.1, fun k hk i h => by rw [hm.2 k hk i h, moveTo, if_neg (by simp)]⟩ ?_ ?_
  · rintro n it it' ⟨s, t⟩ hn e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hn : n.val < 6 := hn
    simp only [steer.choose_loop1_loop0.body, e, bind_tc_ok, lift]
    step with bit_eq c n ch hc h64 hn as ⟨i, ei⟩
    split
    · rename_i d
      have bit := ei.1 d
      step with Mldsa.read_spec a n hn as ⟨k, j', e1⟩
      step with Mldsa.read_spec a n hn as ⟨k', j, e2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e1.trans e2.symm)
      have pl : (near S lo 6)[n.val]! = (k.val, j'.val) := by rw [← ha _ hn, ← e1]
      have ins := inside (k.val, j'.val) (by rw [← pl, getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
      obtain ⟨k1, j1⟩ : k.val < S.P.k ∧ j'.val < 256 := ins
      have old : moveTo S lo ch n.val k.val j'.val = 0 := if_neg fun ⟨u, hu, _, eu⟩ => by
        rw [← pl, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)] at eu
        exact absurd (nd.getElem_inj_iff.1 eu) (by omega)
      have new : moveTo S lo ch (n.val + 1) k.val j'.val = if 0 ≤ lo k.val j'.val then 1 else -1 :=
        if_pos ⟨n.val, by omega, bit, pl⟩
      have same : ∀ x y, ¬ (x = k.val ∧ y = j'.val) → moveTo S lo ch (n.val + 1) x y = moveTo S lo ch n.val x y := fun x y hxy =>
        if_congr ⟨fun ⟨u, hu, b, eu⟩ => ⟨u, by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | rfl
          · exact h
          · rw [pl] at eu; exact absurd ⟨(Prod.mk.inj eu).1.symm, (Prod.mk.inj eu).2.symm⟩ hxy, b, eu⟩,
          fun ⟨u, hu, b, eu⟩ => ⟨u, by omega, b, eu⟩⟩ rfl rfl
      step with vec_read v k (hv.1 ▸ k1) as ⟨r, er⟩
      step with Mldsa.read_spec r j' j1 as ⟨x, ex⟩
      have xv : x.val = lo k.val j'.val := by rw [ex, er]; exact hv.2 _ k1 _ j1
      refine spec_bind (?_ : WP.spec _ fun p : Bool × I64 => (p.1 = true ↔ 0 ≤ lo k.val j'.val) ∧
        p.2.val = if 0 ≤ lo k.val j'.val then 1 else -1) ?_
      · split
        · rename_i g
          have g : 0 ≤ lo k.val j'.val := xv ▸ g
          exact (spec_ok _).2 ⟨by simp [g], by rw [if_pos g]; rfl⟩
        · rename_i g
          have g : ¬ 0 ≤ lo k.val j'.val := xv ▸ g
          exact (spec_ok _).2 ⟨by simp [g], by rw [if_neg g]; rfl⟩
      rintro ⟨up, i4⟩ ⟨u1, u2⟩
      dsimp only at u1 u2 ⊢
      have l1 := h1.1
      have l2 := h2.1
      step as ⟨a1, back, ea, eb⟩
      step as ⟨a2, e3⟩
      have was := h1.2 _ k1 _ j1
      have hr' := hr k.val j'.val
      dsimp only at was
      rw [old, u32] at was
      refine spec_bind (?_ : WP.spec _ fun y : U32 => (y.val : ℤ) = (hi k.val j'.val + if 0 ≤ lo k.val j'.val then 1 else -1) % 16) ?_
      · split
        · rename_i g
          step with vec_read s k (by omega) as ⟨r3, er3⟩
          step with Mldsa.read_spec r3 j' j1 as ⟨y, ey⟩
          rw [← er3, ← ey] at was
          step as ⟨z, ez⟩
          step as ⟨z', ez'⟩
          rw [if_pos (u1.1 g)]; omega
        · rename_i g
          step with vec_read s k (by omega) as ⟨r3, er3⟩
          step with Mldsa.read_spec r3 j' j1 as ⟨y, ey⟩
          rw [← er3, ← ey] at was
          step as ⟨z, ez⟩
          step as ⟨z', ez'⟩
          rw [if_neg (fun h => g (u1.2 h))]; omega
      intro i5 e5
      step as ⟨a3, back1, ea1, eb1⟩
      step as ⟨a4, e4⟩
      have s' : (back1 a4).val = s.val.set k.val (s.val[k.val].set j' i5) := by rw [eb1, e4, ea1, alloc.vec.Vec.set_val_eq]
      have t' : (back a2).val = t.val.set k.val (t.val[k.val].set j' i4) := by rw [eb, e3, ea, alloc.vec.Vec.set_val_eq]
      refine ⟨_, rfl, ⟨by simp [s', l1], fun x hx y hy => ?_⟩, by simp [t', l2], fun x hx y hy => ?_⟩ <;> dsimp only
      · rw [s', row_set _ _ _ _ j1]
        split
        · rename_i g; rw [g.1, g.2, new]; exact e5
        · rename_i g; rw [same x y g]; exact h1.2 x hx y hy
      · rw [t', row_set _ _ _ _ j1]
        split
        · rename_i g; rw [g.1, g.2, new]; exact u2
        · rename_i g; rw [same x y g]; exact h2.2 x hx y hy
    · rename_i d
      have same : moveTo S lo ch (n.val + 1) = moveTo S lo ch n.val := by
        funext x y
        refine if_congr ⟨fun ⟨u, hu, b, eu⟩ => ⟨u, ?_, b, eu⟩, fun ⟨u, hu, b, eu⟩ => ⟨u, by omega, b, eu⟩⟩ rfl rfl
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | rfl
        · exact h
        · exact absurd (ei.2 b) d
      exact (spec_ok _).2 ⟨_, rfl, by rw [same]; exact ⟨h1, h2⟩⟩
  · rintro it it' ⟨s, t⟩ e h
    simp only [steer.choose_loop1_loop0.body, e, bind_tc_ok]
    have : moveTo S lo ch (6#usize : Usize).val = move S lo ch := by funext x y; unfold moveTo move; congr
    rw [this] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.Glaze.Steer
