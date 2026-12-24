import Refine.Glaze.Proof.Steer.Phase
/-! # The best offset -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop centre1 Poly intProduct)
open Ans (q_eq get_set)
open Comb (vec_read format_set)
namespace Tab

abbrev u8 (x : U8) : ℤ := x.val
def cost (r u : ℤ) : ℤ := max (r - min u (256 - u)) 0 ^ 2
theorem cost_range {r u : ℤ} (hr : r ≤ 256) (h0 : 0 ≤ u) (h : u < 256) : 0 ≤ cost r u ∧ cost r u ≤ 2 ^ 16 := by
  have a : 0 ≤ max (r - min u (256 - u)) 0 := le_max_right _ _
  have b : max (r - min u (256 - u)) 0 ≤ 256 := by omega
  exact ⟨sq_nonneg _, by unfold cost; nlinarith⟩
theorem cost_spec (r : I64) (h0 : 0 ≤ r.val) (hr : r.val ≤ 256) (c : Std.Array U32 256#usize) :
    steer.Table.costs_loop ⟨0#i64, 256#i64⟩ r c ⦃ t => ∀ u : ℕ, u < 256 → ((t.val[u]!).val : ℤ) = cost r.val u ⦄ := by
  unfold steer.Table.costs_loop
  refine signed_loop steps64 _ (fun k (t : Std.Array U32 256#usize) => ∀ u : ℕ, u < k → ((t.val[u]!).val : ℤ) = cost r.val u) _ 256 _ rfl
    ?_ ?_ _ rfl _ nofun
  · intro k u it it' t eu hk e a
    simp only [steer.Table.costs_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, ei⟩
    refine spec_bind (?_ : WP.spec _ fun m : I64 => m.val = min u.val i.val) fun m em => ?_
    · simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, liftFun2, bind_tc_ok,
        core.cmp.impls.PartialOrdI64.lt]
      split <;> simp only [spec_ok] <;> simp_all
      omega
    step as ⟨i2, e2⟩
    step as ⟨x, ex⟩
    have ex' : x.val = max (r.val - min (k : ℤ) (256 - k)) 0 := by
      rw [ex, ← eu, ← show i.val = 256 - u.val from ei, ← em, ← e2]; simp
    have xb : 0 ≤ x.val ∧ x.val ≤ 256 := by omega
    have : 0 ≤ x.val * x.val ∧ x.val * x.val ≤ 256 * 256 := ⟨mul_nonneg xb.1 xb.1, mul_le_mul xb.2 xb.2 xb.1 (by decide)⟩
    step as ⟨i3, e3⟩
    have iv : (IScalar.hcast UScalarTy.Usize u).val = k := by
      rw [IScalar.hcast_val_eq, eu, Int.emod_eq_of_lt (by omega) (by
        rcases System.Platform.numBits_eq with n | n <;> simp only [UScalarTy.numBits, n] <;> omega)]; rfl
    step as ⟨t', et⟩
    refine .inl ⟨_, rfl, fun v hv => ?_⟩
    rw [et, Mldsa.set_get _ _ _ _ (by rw [iv]; exact hk), iv]
    split
    · rename_i c
      rw [c, IScalar.hcast_val_eq, cost, ← ex', sq, ← e3]; simp only [UScalarTy.numBits]; omega
    · exact a v (by omega)
  · intro it it' t e a
    simp only [steer.Table.costs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩

variable {T : steer.Table} {S : Steering.Key} (W : ℕ → ℕ → ℤ)
variable (S) in
def second (b k i : ℕ) : ℤ := coarse (phase (W k i) + turn (fun j => phase (S.col 1 k j)) b i + 2048)
variable (S) in
def first (e k i : ℕ) : ℤ := coarse (sign e * turn (fun j => phase (S.col 0 k j)) (e % 256) i)
variable (S) in
def rowScore (e k : ℕ) : ℤ := ∑ i ∈ range 256, cost (reach S) ((W k i + first S e k i) % 256)
variable (S) in
/-- The score of the offset e, where W holds c1. -/
def total (e : ℕ) : ℤ := ∑ k ∈ range S.P.k, rowScore S W e k
theorem score_eq (b e : ℕ) : offsetScore S W (b, e) = total S (second S W b) e := rfl
theorem reach_le (h : TableIs T S) : 0 ≤ reach S ∧ reach S ≤ 256 := by
  obtain ⟨a, b, c, -⟩ := h.reach
  rw [q_eq] at a
  omega
theorem term_range (h : TableIs T S) (x : ℤ) : 0 ≤ cost (reach S) (x % 256) ∧ cost (reach S) (x % 256) ≤ 2 ^ 16 :=
  cost_range (reach_le h).2 (by omega) (by omega)
theorem sum_range_le {f : ℕ → ℤ} {B : ℤ} (n : ℕ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ B) : 0 ≤ ∑ i ∈ range n, f i ∧ ∑ i ∈ range n, f i ≤ n * B :=
  ⟨sum_nonneg fun i _ => (h i).1, by simpa using sum_le_card_nsmul (range n) f B fun i _ => (h i).2⟩
theorem row_range (h : TableIs T S) (e k : ℕ) : 0 ≤ rowScore S W e k ∧ rowScore S W e k ≤ 2 ^ 24 := by
  simpa [rowScore] using sum_range_le 256 fun i => term_range h (W k i + first S e k i)

theorem second_spec (h : TableIs T S) (w : Slice Poly) (hw : Has u32 w.val S.P.k W) (hW : ∀ k < S.P.k, ∀ i < 256, W k i < q)
    (c : Vec (Std.Array U8 256#usize)) (hc : c.val.length = S.P.k) (n b : Usize) (hn : n.val = S.P.k) (hb : b.val < 8) :
    steer.Table.best_offset_loop0_loop0 ⟨0#usize, n⟩ T w c b ⦃ T' c' => T' = T ∧ Has u8 c'.val S.P.k (second S W b.val) ⦄ := by
  unfold steer.Table.best_offset_loop0_loop0
  refine index_loop _ (fun k (v : Vec (Std.Array U8 256#usize)) => v.val.length = S.P.k ∧
    ∀ k' < k, ∀ i < 256, u8 (v.val[k']!).val[i]! = second S W b.val k' i) _ _ _ _ (by simp) ⟨hc, nofun⟩ ?_ ?_
  · rintro k it it' v hk e ⟨a1, a2⟩
    have hk : k.val < S.P.k := hn ▸ hk
    simp only [steer.Table.best_offset_loop0_loop0.body, e, bind_tc_ok]
    step with vec_read T.second k (h.lens.2.2.1 ▸ hk) as ⟨a, ea⟩
    step as ⟨i0, e0⟩
    step with from_spec a i0 (by omega) as ⟨s, ls, es⟩
    refine spec_bind (fill_row u8 (second S W b.val k.val) k.val v _ (a1 ▸ hk) ?_ ?_) ?_
    · intro i it it' u hu hi e
      simp only [steer.Table.best_offset_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
      step with slice_get w k (hw.1 ▸ hk) as ⟨r, er⟩
      step with Mldsa.read_spec r i hi as ⟨x, ex⟩
      have xv : (UScalar.hcast IScalarTy.I64 x).val = W k.val i.val := by rw [widen32, ex, er]; exact hw.2 _ hk _ hi
      step with phase_spec (UScalar.hcast IScalarTy.I64 x) (by rw [widen32]; positivity) (by rw [xv]; exact hW _ hk _ hi) as ⟨p, ep⟩
      step with slice_get s i (by omega) as ⟨y, ey⟩
      have yv : (y.val : ℤ) = turn (fun j => phase (S.col 1 k.val j)) b.val i.val % 2 ^ 16 := by
        rw [ey, es _ hi, ea, h.second _ hk _ (by omega), e0, lay_turn _ _ _ (by omega) hi]
      refine spec_bind (coarse_word _) fun z ez => ?_
      step as ⟨a2, back, e2, eb⟩
      step as ⟨a3, e3⟩
      refine ⟨_, z, rfl, by rw [eb, e3, e2, alloc.vec.Vec.set_val_eq], ?_⟩
      rw [u8, ez, second]
      refine coarse_congr ?_
      rw [add16, add16, ep, xv, yv]
      show _ = _
      simp only [show ((2048#u16 : U16).val : ℤ) = 2048 from rfl]
      omega
    · intro it it' u e; simp only [steer.Table.best_offset_loop0_loop0_loop0.body, e, bind_tc_ok]; rfl
    · rintro u ⟨b1, b2, b3⟩
      refine (spec_ok _).2 ⟨_, rfl, b1.trans a1, fun k' hk' i hi => ?_⟩
      by_cases c : k' = k.val
      · rw [c]; exact b2 i hi
      · rw [b3 k' c]; exact a2 k' (by omega) i hi
  · rintro it it' v e a
    simp only [steer.Table.best_offset_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hn ▸ a⟩

theorem row_spec (h : TableIs T S) (t : Std.Array U32 256#usize) (ht : ∀ u : ℕ, u < 256 → ((t.val[u]!).val : ℤ) = cost (reach S) u)
    (s : Slice U8) (c : Std.Array U8 256#usize) (f g : ℕ → ℤ) (ls : 256 ≤ s.val.length)
    (hs : ∀ i < 256, u8 s.val[i]! = g i) (hc : ∀ i < 256, u8 c.val[i]! = f i) :
    steer.Table.scan_loop0_loop0_loop0 ⟨0#usize, 256#usize⟩ t s 0#u32 c ⦃ r =>
      (r.val : ℤ) = ∑ i ∈ range 256, cost (reach S) ((f i + g i) % 256) ⦄ := by
  unfold steer.Table.scan_loop0_loop0_loop0
  refine index_loop _ (fun n (r : U32) => (r.val : ℤ) = ∑ i ∈ range n, cost (reach S) ((f i + g i) % 256)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e a
    have hi : i.val < 256 := hi
    simp only [steer.Table.scan_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec c i hi as ⟨x, ex⟩
    step with slice_get s i (by omega) as ⟨y, ey⟩
    have v : ((UScalar.cast .Usize (core.num.U8.wrapping_add x y)).val : ℤ) = (f i.val + g i.val) % 256 := by
      rw [← hc _ hi, ← hs _ hi, ← ex, ← ey, U8.cast_Usize_val_eq, core.num.U8.wrapping_add_val_eq]
      simp only [UScalar.size, UScalarTy.numBits, u8]; omega
    step with Mldsa.read_spec t (UScalar.cast .Usize (core.num.U8.wrapping_add x y)) (by show _ < 256; omega) as ⟨z, ez⟩
    have zv : (z.val : ℤ) = cost (reach S) ((f i.val + g i.val) % 256) := by rw [ez, ht _ (by omega), v]
    have b1 := term_range h (f i.val + g i.val)
    have b2 := (sum_range_le i.val fun j => term_range h (f j + g j)).2
    have : (i.val : ℤ) * 2 ^ 16 ≤ 256 * 2 ^ 16 := by omega
    step as ⟨r', er⟩
    exact ⟨_, rfl, by rw [sum_range_succ, ← a, ← zv, er]; push_cast; rfl⟩
  · intro it it' r e a
    simp only [steer.Table.scan_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩

theorem score_spec (h : TableIs T S) (t : Std.Array U32 256#usize) (ht : ∀ u : ℕ, u < 256 → ((t.val[u]!).val : ℤ) = cost (reach S) u)
    (c : Slice (Std.Array U8 256#usize)) (hc : Has u8 c.val S.P.k W) (n e : Usize) (hn : n.val = S.P.k)
    (he : e.val < 512) (m : U64) :
    steer.Table.scan_loop0_loop0 ⟨0#usize, n⟩ T t c m e 0#u64 ⦃ T' r => T' = T ∧
      (r.val < m.val ↔ total S W e.val < m.val) ∧ (r.val < m.val → (r.val : ℤ) = total S W e.val) ⦄ := by
  have k8 := h.k
  unfold steer.Table.scan_loop0_loop0
  rw [total]
  refine span_loop stepsSize _ (fun k (r : U64) => (r.val : ℤ) = ∑ j ∈ range k, rowScore S W e.val j) _ _ _ _ rfl ?_ ?_
  · intro k it it' r _ hk e' a
    have hk : k.val < S.P.k := hn ▸ hk
    simp only [steer.Table.scan_loop0_loop0.body, e', bind_tc_ok, lift]
    refine spec_bind (?_ : WP.spec _ fun s : Slice U8 => 256 ≤ s.val.length ∧ ∀ i < 256, u8 s.val[i]! = first S e.val k.val i) fun s hs => ?_
    · split
      · rename_i d
        have d : e.val < 256 := d
        step with vec_read T.coarse_pos k (h.lens.1 ▸ hk) as ⟨a, ea⟩
        step as ⟨i0, e0⟩
        refine spec_mono (from_spec a i0 (by omega)) fun s ⟨ls, es⟩ => ⟨ls, fun i hi => ?_⟩
        rw [u8, es _ hi, ea, h.pos _ hk _ (by omega), e0, lay_turn _ _ _ d hi, first, sign, if_pos d, Nat.mod_eq_of_lt d, one_mul]
      · rename_i d
        have d : ¬ e.val < 256 := d
        step with vec_read T.coarse_neg k (h.lens.2.1 ▸ hk) as ⟨a, ea⟩
        step as ⟨i1, e1⟩
        step as ⟨i0, e0⟩
        refine spec_mono (from_spec a i0 (by omega)) fun s ⟨ls, es⟩ => ⟨ls, fun i hi => ?_⟩
        rw [u8, es _ hi, ea, h.neg _ hk _ (by omega), e0, lay_turn _ _ _ (by omega) hi, first, sign, if_neg d,
          show e.val % 256 = i1.val by omega, neg_one_mul]
    step with slice_get c k (hc.1 ▸ hk) as ⟨ck, ec⟩
    step with row_spec h t ht s ck (W k.val) (first S e.val k.val) hs.1 hs.2
      (fun i hi => by rw [ec]; exact hc.2 _ hk i hi) as ⟨row, er⟩
    have rv : ((UScalar.cast .U64 row).val : ℤ) = rowScore S W e.val k.val := by rw [U32.cast_U64_val_eq, er]; rfl
    have b1 := row_range W h e.val k.val
    have b2 := (sum_range_le k.val fun j => row_range W h e.val j).2
    have : (k.val : ℤ) * 2 ^ 24 ≤ 8 * 2 ^ 24 := by omega
    step as ⟨r', er'⟩
    have v : (r'.val : ℤ) = ∑ j ∈ range (k.val + 1), rowScore S W e.val j := by
      rw [sum_range_succ, ← a, ← rv, er']; push_cast; rfl
    split
    · rename_i d
      have d : m.val ≤ r'.val := d
      have le : ∑ j ∈ range (k.val + 1), rowScore S W e.val j ≤ ∑ j ∈ range S.P.k, rowScore S W e.val j :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun j _ _ => (row_range W h e.val j).1
      exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩)
    · exact (spec_ok _).2 (.inl ⟨_, rfl, v⟩)
  · intro it it' r e' a
    simp only [steer.Table.scan_loop0_loop0.body, e', bind_tc_ok]
    rw [show max (0#usize : Usize).val n.val = S.P.k by simp [hn]] at a
    exact (spec_ok _).2 ⟨_, rfl, rfl, show r.val < m.val ↔ _ by omega, fun _ => a⟩

/-- o is the first offset of least score m among l. -/
def Best (f : ℕ × ℕ → ℤ) (l : List (ℕ × ℕ)) (m : ℤ) (o : ℕ × ℕ) : Prop :=
  o = (l.argmin f).getD (0, 0) ∧ m = (l.argmin f).elim (2 ^ 64 - 1) f
theorem grid_succ (m n : ℕ) : grid (m + 1) n = grid m n ++ (List.range n).map (m, ·) := by
  simp [grid, List.range_succ, List.flatMap_append]
theorem scan_spec (h : TableIs T S) (t : Std.Array U32 256#usize) (ht : ∀ u : ℕ, u < 256 → ((t.val[u]!).val : ℤ) = cost (reach S) u)
    (c : Slice (Std.Array U8 256#usize)) (hc : Has u8 c.val S.P.k W) (f : ℕ × ℕ → ℤ) (b : ℕ) (hf : ∀ e < 512, f (b, e) = total S W e)
    (m : U64) (o : ℕ × ℕ) (h0 : Best f (grid b 512) m.val o) :
    steer.Table.scan T t c m ⦃ r e => r.val ≤ m.val ∧ (r.val < m.val → r.val < 2 ^ 28) ∧ (m.val = 2 ^ 64 - 1 → r.val < m.val) ∧
      Best f (grid (b + 1) 512) r.val (if r.val < m.val then (b, e.val) else o) ⦄ := by
  have k8 := h.k
  unfold steer.Table.scan steer.Table.scan_loop0
  refine index_loop _ (fun e (s : steer.Table × U64 × Usize) => s.1 = T ∧ s.2.1.val ≤ m.val ∧ (s.2.1.val < m.val → s.2.1.val < 2 ^ 28) ∧
    (0 < e → m.val = 2 ^ 64 - 1 → s.2.1.val < m.val) ∧
    Best f (grid b 512 ++ (List.range e).map (b, ·)) s.2.1.val (if s.2.1.val < m.val then (b, s.2.2.val) else o)) _ _ _ _ (by simp)
    ⟨rfl, le_rfl, fun z => (lt_irrefl _ z).elim, fun z => (lt_irrefl _ z).elim, by simpa using h0⟩ ?_ ?_
  · rintro e it it' ⟨_, s, j⟩ he e' ⟨rfl, a0, a3, a4, a1, a2⟩
    dsimp only at a0 a1 a2 a3 a4
    simp only [steer.Table.scan_loop0.body, e', bind_tc_ok]
    step with score_spec W h t ht c hc c.len e (by simpa using hc.1) he s as ⟨T', r, eT, r1, r2⟩
    subst eT
    have top : total S W e.val < 2 ^ 28 := by
      have := (sum_range_le S.P.k fun j => row_range W h e.val j).2
      have : (S.P.k : ℤ) * 2 ^ 24 ≤ 8 * 2 ^ 24 := by omega
      rw [total]; omega
    rw [← hf _ he] at r1 r2 top
    rw [List.range_succ, List.map_append, ← List.append_assoc]
    generalize grid b 512 ++ (List.range e.val).map (b, ·) = l at a1 a2
    have step : (l ++ [e.val].map (b, ·)).argmin f = if f (b, e.val) < s.val then some (b, e.val) else l.argmin f := by
      rw [List.map_singleton, List.argmin_concat, a2]
      cases l.argmin f with
      | none => exact (if_pos (top.trans (show (2 : ℤ) ^ 28 < 2 ^ 64 - 1 by decide))).symm
      | some o => rfl
    split
    · rename_i d
      have d : r.val < s.val := d
      have := r2 d
      refine (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; omega, fun _ => by dsimp only; omega, fun _ _ => by dsimp only; omega, ?_⟩
      dsimp only
      rw [Best, step, if_pos (r1.1 d), if_pos (by omega)]
      exact ⟨rfl, r2 d⟩
    · rename_i d
      have d : ¬ r.val < s.val := d
      have := mt r1.2 d
      refine (spec_ok _).2 ⟨_, rfl, rfl, a0, a3, fun _ _ => by dsimp only; omega, ?_⟩
      dsimp only
      rw [Best, step, if_neg this]
      exact ⟨a1, a2⟩
  · rintro it it' ⟨_, s, j⟩ e' ⟨-, a0, a3, a4, a⟩
    simp only [steer.Table.scan_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a0, a3, a4 (by decide), by rw [grid_succ]; exact a⟩
theorem costs_spec (h : TableIs T S) : steer.Table.costs T ⦃ t => ∀ u : ℕ, u < 256 → ((t.val[u]!).val : ℤ) = cost (reach S) u ⦄ := by
  have hQ := Q_val
  obtain ⟨r0, r1, r2, -⟩ := h.reach
  unfold steer.Table.costs
  generalize T.reach = p at r0 r1 r2
  obtain ⟨x, _⟩ := p
  dsimp only at r0 r1 r2 ⊢
  step as ⟨i1, e1⟩
  have e1' : i1.val = x.val * 2 ^ 16 := by
    rw [e1, Int.shiftLeft_eq]
    exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)
  step as ⟨i2, e2⟩
  step as ⟨r, er⟩
  have rv : r.val = reach S := by
    rw [er, e2, hQ, Int.tdiv_eq_ediv_of_nonneg (by omega), Int.shiftRight_eq_div_pow, e1', ← r0, q_eq]; rfl
  have rb := reach_le h
  exact rv ▸ cost_spec r (by omega) (by omega) _
end Tab
open Tab

theorem mem_grid {m n : ℕ} {p : ℕ × ℕ} : p ∈ grid m n ↔ p.1 < m ∧ p.2 < n := by
  obtain ⟨a, b⟩ := p
  simp only [grid, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, h, _, g, rfl, rfl⟩ => ⟨h, g⟩, fun ⟨h, g⟩ => ⟨_, h, _, g, rfl, rfl⟩⟩
theorem least_lt (f : ℕ × ℕ → ℤ) : (((grid 8 512).argmin f).getD (0, 0)).1 < 8 ∧ (((grid 8 512).argmin f).getD (0, 0)).2 < 512 := by
  cases e : (grid 8 512).argmin f with
  | none => decide
  | some o => exact mem_grid.1 (List.argmin_mem e)
theorem best_lt (S W) : (best S W).1 < 8 ∧ (best S W).2 < 512 := least_lt _
theorem best_offset_spec {T S} (h : TableIs T S) (w : Slice Poly) (W : ℕ → ℕ → ℤ) (hw : Has u32 w.val S.P.k W)
    (hW : ∀ k < S.P.k, ∀ i < 256, W k i < q) : steer.Table.best_offset T w ⦃ b e => (b.val, e.val) = best S W ⦄ := by
  unfold steer.Table.best_offset
  step with costs_spec h as ⟨t, ht⟩
  step with rows_spec core.clone.CloneU8 (fun _ => rfl) 0#u8 w.len as ⟨c, lc, _⟩
  have hn : w.len.val = S.P.k := by simpa using hw.1
  unfold steer.Table.best_offset_loop0
  refine index_loop _ (fun b (s : steer.Table × U64 × Usize × Usize × Vec (Std.Array U8 256#usize)) => s.1 = T ∧
    Best (offsetScore S W) (grid b 512) s.2.1.val (s.2.2.1.val, s.2.2.2.1.val) ∧ s.2.2.2.2.val.length = S.P.k) _ _ _ _ (by simp)
    ⟨rfl, ⟨rfl, rfl⟩, lc.trans hn⟩ ?_ ?_
  · rintro b it it' ⟨_, m, i, j, c⟩ hb e ⟨rfl, a1, a2⟩
    simp only [steer.Table.best_offset_loop0.body, e, bind_tc_ok]
    step with second_spec W h w hw hW c a2 w.len b hn hb as ⟨T', c', eT, hc⟩
    subst eT
    step with scan_spec _ h t ht c'.deref (by rw [deref_val]; exact hc) _ b.val (fun e _ => score_eq W b.val e) m _ a1 as ⟨r, e', le, _, _, g⟩
    split <;> rename_i d
    · rw [if_pos (show r.val < m.val from d)] at g
      exact (spec_ok _).2 ⟨_, rfl, rfl, g, hc.1⟩
    · have d' : ¬ r.val < m.val := d
      rw [if_neg d', show r.val = m.val by omega] at g
      exact (spec_ok _).2 ⟨_, rfl, rfl, g, hc.1⟩
  · rintro it it' ⟨_, m, i, j, c⟩ e ⟨-, a1, -⟩
    simp only [steer.Table.best_offset_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1.1⟩

end Refine.Glaze.Steer
