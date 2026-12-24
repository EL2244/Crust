import Refine.MoulinUnaided.Proof.Engine.LinkSpan
/-! # src/engine/project.rs: the linking claims -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.project
/-- The links hold toss 1 and the summed projections, and no weights or the weights η. -/
structure LinksAre (k : Links) (t : Wire.Coin) (pr : Fin 3 → Fin 256 → ℤ) (η : Option (ℕ → ℕ → ℤ)) : Prop where
  (toss : coinOf k.toss = t) (projections : Ints k.projections.val 768 (rows pr)) (small : ∀ i r, |pr i r| < 2 ^ 75)
  bw : match η with
    | none => k.bw.val = []
    | some η => k.bw.val.length = 12 ∧ ∀ c < 12, Residues k.bw.val[c]! (modOf c) 256 (η c)
/-- A pass over list i has read pos columns of the rows f and counts passed values. Its span holds n elements of stride
d, under the weights φ c for link c. Input u has added cnt u values, and y u c is its sum for link c. -/
structure PassAt (p : Pass) (f : ℕ → Stream) (η : ℕ → ℕ → ℤ) (i inputs pos passed d n : ℕ) (φ : ℕ → ℕ → ℤ) (cnt : ℕ → ℕ)
    (y : ℕ → ℕ → O) : Prop where
  (list : p.i.val = i ∧ i < 3) (few : inputs ≤ 2) (matrix : MatrixAt p.matrix f i pos) (passed : p.passed.val = passed)
  table : Link.Tab p.table.val 5184 (Link.entries η i 4)
  span : ∃ w, d * w = 128 ∧ 0 < n ∧ p.degree.val = 128 * w ∧ p.span.val = 128 * w * n ∧ 128 * w * n ≤ 16384 ∧
    Link.Factors p.weights.val i w n φ
  (len : p.sums.val.length = count (modOf (4 * i)) * inputs) (inside : ∀ u < inputs, cnt u ≤ 2 ^ 22 ∧ ∀ c, In 128 (y u c))
  sums : ∀ u < inputs, ∀ g < count (modOf (4 * i)), ∃ x, SumsAre p.sums.val[count (modOf (4 * i)) * u + g]! 7 2 (128 * 4) x ∧
    ∀ j < 128 * 4, |x j| ≤ cnt u * 2 ^ 98 ∧ x j ≡ coefs 128 (y u) j [ZMOD prime (first (modOf (4 * i)) + g)]
/-- The lifts of n elements of stride d under the weights φ on their coefficients in a row. -/
def lifted (d n : ℕ) (φ : ℕ → ℤ) (v : ℕ → O) : O := ∑ e ∈ range n, Moulin.Engine.lift (fun t => φ (16384 / d * e + t / d)) (v e)
variable [X : Ext] {H : Calls} {k : Links} {t : Wire.Coin} {pr : Fin 3 → Fin 256 → ℤ} {η : ℕ → ℕ → ℤ}
open Link
omit X in
theorem shift_one : (1#usize <<< 16#i32 : Result Usize) ⦃ r => r.val = 2 ^ 16 ⦄ ∧ (1#usize <<< 22#i32 : Result Usize) ⦃ r => r.val = 2 ^ 22 ⦄ := by
  constructor <;> step as ⟨a, ea⟩ <;> rcases System.Platform.numBits_eq with h | h <;>
    simp_all [Usize.size, Usize.numBits, Nat.shiftLeft_eq]
theorem coin_yields (hH : Serves H) (t : toss.Coin) {i r : Usize} (hi : i.val < 2 ^ 16) (hr : r.val < 2 ^ 16) :
    toss.Coin.stream t i r ⦃ s => Yields s ((coinOf t).stream H i r) ⦄ := by
  have lab : bytes labels.TOSS.val = purpose "toss" := by unfold labels.TOSS; rw [toStr_bytes _ (by decide)]; decide
  have num (x : U16) : bytes (core.num.U16.to_le_bytes x).val = Wire.le 2 x.val := by rw [u16_to_le, Wire.le_eq]
  unfold toss.Coin.stream
  refine spec_bind shift_one.1 fun a ea => ?_
  simp only [massert, show i < a by scalar_tac, if_true, bind_tc_ok]
  refine spec_bind shift_one.1 fun b eb => ?_
  simp only [show r < b by scalar_tac, if_true, Std.lift, bind_tc_ok]
  refine spec_mono (Wire.answers.g _ _) fun s hs => ?_
  rw [lab] at hs
  simp only [parts, Array.val_to_slice, List.map_cons, List.map_nil, Array.make_val, num,
    show (UScalar.cast .U16 i).val = i.val by scalar_tac, show (UScalar.cast .U16 r).val = r.val by scalar_tac] at hs
  rw [(show H = Wire.calls from hH)]; exact hs
omit X in
theorem sum_fours (g : ℕ → ℤ) : ∀ n, ∑ r ∈ range (4 * n), g r = ∑ a ∈ range n, ∑ k ∈ range 4, g (4 * a + k)
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, sum_range_add, sum_fours g n, sum_range_succ _ n]
omit X in
theorem prime_wide (g : ℕ) : 2 ^ (8 * ((Nat.size (prime g) + 7) / 8 - 1)) ≤ prime g ∧ 0 < Nat.size (prime g) := by
  have := @prime_range g
  have a : 0 < Nat.size (prime g) := Nat.size_pos.2 (by omega)
  exact ⟨Nat.lt_size.1 (by omega), a⟩
theorem spans_at {i : Usize} (hi : i.val < 3) {β} {k : Usize → Result β} {Q : β → Prop} (h : ∀ s : Usize, s.val = spanOf i → k s ⦃ Q ⦄) :
    (SPANS >>= fun a => a.index_usize i >>= k) ⦃ Q ⦄ := by
  unfold SPANS ring.ESCROW ring.N
  simp only [bind_assoc_eq, bind_tc_ok]
  refine spec_bind (umul 2 1024 rfl rfl (by norm_num)) fun x ex => spec_bind (At.arr _ hi) fun s es => h s ?_
  rw [es]
  generalize i.val = j at hi
  interval_cases j
  exacts [rfl, rfl, ex]
theorem links_new (toss) (l : alloc.vec.Vec I128) (hl : Ints l.val 768 (rows pr)) (small : ∀ i r, |pr i r| < 2 ^ 75) (n : Usize)
    (hn : n.val ≤ 128) : Links.new toss l n ⦃ r => Ends (fun k _ => LinksAre k (coinOf toss) pr none) r
      (check .Projection (E2 n pr)) ⦄ := by
  unfold Links.new
  refine spec_bind (short_spec l.deref (by simpa using hl) (fun i r => (small i r).trans (by norm_num)) n hn) fun b hb => ?_
  cases b
  · simp [error.check, ct.open, core.result.Result.Insts.CoreOpsTry.branch, check, ← hb, Ends,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · simp only [error.check, ct.open, core.result.Result.Insts.CoreOpsTry.branch, check, ← hb, bind_tc_ok, if_true]
    exact spec.ret ⟨rfl, hl, small, rfl⟩
theorem links_weigh (hH : Serves H) (h : LinksAre k t pr none) (toss) :
    Links.weigh k toss ⦃ k => LinksAre k t pr (some fun c => apart (modOf c) ((coinOf toss).stream H c)) ⦄ := by
  simp only [Links.weigh, counts.2.1, bind_tc_ok]
  refine index_loop _ (fun j (x : Links) => x.toss = k.toss ∧ x.projections = k.projections ∧ x.bw.val.length = j ∧
    ∀ c < j, Residues x.bw.val[c]! (modOf c) 256 (apart (modOf c) ((coinOf toss).stream H c))) _ _ 12#usize _ (by simp)
    ⟨rfl, rfl, congrArg List.length h.bw, by simp⟩ ?_ ?_
  · rintro c it it' x hc e ⟨e1, e2, len, old⟩
    have hc : c.val < 12 := hc
    simp only [Links.weigh_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, each_four, rows_val]
    step as ⟨q, eq⟩
    have em : modOf (4 * q.val) = modOf c := by rw [← mod_link (c := c.val % 4) (by omega) (by omega), eq, Nat.div_add_mod]
    have le := end_le (modOf c)
    rw [link_modulus (by omega), em, bind_tc_ok]
    refine spec_bind (residues_zero _ 256#usize (by decide)) fun z hz => spec_bind (first_spec _) fun a ea => ?_
    refine spec_bind (end_spec _) fun b eb => ?_
    let r (g : ℕ) := kept (Nat.size (prime g)) (prime g) ((coinOf toss).stream H c g)
    refine spec_bind (rows_loop (fun g z => ∀ i < 256, z i = r (first (modOf c) + g) i) _ (residues_iff.1 hz) ea eb ?_ ?_) ?_
    · intro g it it' s F hg e hs _
      simp only [Links.weigh_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, rows_val]
      refine spec_bind (coin_yields hH toss (by omega) (by omega)) fun st hst => spec_bind (row_mut_spec hs g hg) ?_
      rintro ⟨row, back⟩ ⟨hrow, hback⟩
      refine spec_bind (Pₘ := fun l => Ring.Words l.val 256 (r g)) ?_ fun l hl =>
        spec.ret ⟨_, _, rfl, hback l _ hl, fun i _ => by rw [Nat.add_sub_cancel' hg.1]⟩
      refine index_loop _ (fun j y => Yields y.1 (after (Nat.size (prime g)) (prime g) ((coinOf toss).stream H c g) j) ∧
        y.2.val.length = 256 ∧ ∀ i < j, ((y.2.val[i]!).val : ℤ) = r g i) _ _ 256#usize _ (by simp) ⟨hst, hrow.1, by simp⟩ ?_ ?_
      · rintro j it it' ⟨st, row⟩ hj e ⟨y1, y2, y3⟩
        simp only [Links.weigh_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        refine prime_at (by omega) fun p hp => spec_bind (draw_next hp y1) ?_
        rintro ⟨v, st'⟩ ⟨d1, -, d2⟩
        refine spec_bind (At.slice_set row (y2 ▸ hj) v) fun row' er => spec.ret ⟨_, rfl, d2, by simp [er, y2], fun i hi => ?_⟩
        rw [er, At.get_set]
        split_ifs with s
        exacts [s.1 ▸ d1, y3 i (by have : j.val ≠ i := fun z => s ⟨z, y2 ▸ hj⟩; omega)]
      · intro it it' y e w
        simp only [Links.weigh_loop0_loop0_loop0.body, e, bind_tc_ok]
        exact spec.ret ⟨_, rfl, w.2⟩
    · intro it it' s e
      simp only [Links.weigh_loop0_loop0.body, e, bind_tc_ok]; rfl
    rintro s ⟨F, hs, hF⟩
    have hs : Residues s (modOf c) 256 (apart (modOf c) ((coinOf toss).stream H c)) := hs.residues fun g hg i hi =>
      (hF g hg i hi).trans ((joined_spec _ (r := fun g => r g i) fun g _ =>
        kept_lt (prime_zero _) i).2 g hg).symm
    refine spec_bind (alloc.vec.Vec.push_spec x.bw s (by have := usize_big; omega)) fun v ev =>
      spec.ret ⟨_, rfl, e1, e2, by simp [ev, len], fun j hj => ?_⟩
    by_cases z : j = c.val
    · rw [ev, z, show (x.bw.val ++ [s])[c.val]! = s by rw [← len]; simp]; exact hs
    · rw [ev, getElem!_pos (_ ++ _) j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]; exact old j (by omega)
  · rintro it it' x e ⟨e1, e2, w⟩
    simp only [Links.weigh_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, e1 ▸ h.toss, e2 ▸ h.projections, h.small, w⟩
theorem links_test (h : LinksAre k t pr (some η)) (l : Slice ring.residues.Residues) {cl : ℕ → O} (hl : 12 ≤ l.val.length)
    (hc : ∀ c < 12, Holds l.val[c]! (modOf c) 128 1 fun _ => cl c) : Links.test k l ⦃ r => Ends (fun _ _ => True) r
      (check .Link (∀ c < 12, co (cl c) 0 ≡ ∑ r : Fin 256, η c r * nth pr (c / 4) r [ZMOD value (modOf c)])) ⦄ := by
  have bw : k.bw.val.length = 12 ∧ _ := h.bw
  simp only [Links.test, counts.2.1, bind_tc_ok]
  refine spec_bind (all_loop _ (fun c => co (cl c) 0 ≡ ∑ r : Fin 256, η c r * nth pr (c / 4) r [ZMOD value (modOf c)]) _ 12#usize true
    (by simp) ?_ ?_) fun b hb => ?_
  · intro c it it' x _ hc' e
    have hc' : c.val < 12 := hc'
    have le := end_le (modOf c)
    have hr := bw.2 c hc'
    simp only [Links.test_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, each_four, rows_val]
    refine spec_bind (At.vec k.bw (by omega)) ?_
    rintro _ rfl
    step as ⟨q, eq⟩
    refine spec_bind (umul 256 _ rfl eq (by omega)) fun a ea => ?_
    rw [hr.modulus]
    refine spec_bind (first_spec _) fun lo e1 => spec_bind (end_spec _) fun hi e2 => ?_
    let S := ∑ r ∈ range 256, η c r * rows pr (256 * (c.val / 4) + r)
    refine spec_bind (all_loop _ (fun g => S ≡ co (cl c) 0 [ZMOD prime g]) lo hi x (by omega) ?_ ?_) fun b hb => spec.ret ⟨_, rfl, ?_⟩
    · intro g it it' x g1 g2 e
      simp only [Links.test_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, rows_val]
      have back : first (modOf c) + (g.val - first (modOf c)) = g.val := by omega
      refine prime_at (by omega) fun p hp => spec_bind (At.vec k.bw (by omega)) ?_
      rintro _ rfl
      refine spec_bind (row_spec (residues_iff.1 hr) g (by omega)) fun w hw => ?_
      rw [back] at hw
      refine spec_bind (Pₘ := fun s => (s.val : ℤ) = S % prime g) ?_ fun s hs => ?_
      · refine index_loop _ (fun j (s : U64) => (s.val : ℤ) = (∑ r ∈ range j, η c r * rows pr (256 * (c.val / 4) + r)) % prime g) _ _
          256#usize _ (by simp) (by simp) ?_ ?_
        · intro r it it' s hr' e hs
          have hr' : r.val < 256 := hr'
          simp only [Links.test_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
          refine spec_bind (At.slice w (hw.1 ▸ hr')) fun u eu => spec_bind (uadd _ _ ea rfl (by omega)) fun i1 f1 => ?_
          refine spec_bind (At.vec k.projections (by rw [h.projections.1]; omega)) fun v ev => ?_
          have ev : v.val = rows pr (256 * (c.val / 4) + r) := by rw [ev, f1]; exact h.projections.2 _ (by omega)
          have eu : (u.val : ℤ) = η c r % prime g := by rw [eu]; exact hw.2 r hr'
          have small : |v.val| < 2 ^ 126 := by
            rw [ev, rows, (at_row hr').1, (at_row hr').2, nth, dif_pos hr', nth, dif_pos (show c.val / 4 < 3 by omega)]
            exact (h.small _ _).trans (by norm_num)
          refine spec_bind (of_wide_spec hp v small) fun v' ev' => spec_bind (prime_mul hp u v') fun m em => ?_
          have := @prime_range g
          have l1 := word_lt eu
          have l2 := word_lt ev'
          rw [signed_small (by omega), signed_small (by omega), eu, ev', ev, ← Int.mul_emod] at em
          refine spec_bind (prime_add hp s m (word_lt hs) (word_lt em)) fun s' es => spec.ret ⟨_, rfl, ?_⟩
          rw [es, hs, em, ← Int.add_emod, sum_range_succ]
        · intro it it' s e w
          simp only [Links.test_loop0_loop0_loop0.body, e, bind_tc_ok]
          exact spec.ret ⟨_, rfl, w⟩
      refine spec_bind (At.slice l (by omega)) ?_
      rintro _ rfl
      refine spec_bind (row_spec (residues_iff.1 (hc c hc').res) g (by omega)) fun w' hw' => ?_
      rw [back] at hw'
      refine spec_bind (At.slice w' (by rw [hw'.1]; decide)) fun u eu => spec.ret ⟨_, rfl, ?_⟩
      have eu : (u.val : ℤ) = co (cl c) 0 % prime g := by rw [eu]; exact hw'.2 0 (by decide)
      rw [Bool.and_eq_true, decide_eq_true_iff, Int.ModEq, ← hs, ← eu, Nat.cast_inj, UScalar.eq_equiv]
    · intro it it' x e
      simp only [Links.test_loop0_loop0.body, e, bind_tc_ok]; exact spec.ret rfl
    have eS : S = ∑ r : Fin 256, η c r * nth pr (c.val / 4) r := by
      refine (Finset.sum_range _).trans ?_
      exact sum_congr rfl fun r _ => by rw [rows, (at_row r.isLt).1, (at_row r.isLt).2, nth, dif_pos r.isLt]
    rw [hb, ← eS]
    refine and_congr_right fun _ => ⟨fun z => (crt _ fun g hg => z _ (by omega) (by omega)).symm, fun z g g1 g2 => ?_⟩
    have := z.symm.of_dvd (value_dvd (g := g - first (modOf c)) (by omega))
    rwa [show first (modOf c) + (g - first (modOf c)) = g by omega] at this
  · intro it it' x e
    simp only [Links.test_loop0.body, e, bind_tc_ok]; exact spec.ret rfl
  · have hb : b = true ↔ ∀ c < 12, co (cl c) 0 ≡ ∑ r : Fin 256, η c r * nth pr (c / 4) r [ZMOD value (modOf c)] := by simpa using hb
    cases b <;> simp [error.check, ct.open, check, ← hb, Ends]
theorem links_pass (hH : Serves H) (h : LinksAre k t pr (some η)) (i u : Usize) (hi : i.val < 3) (hu : 0 < u.val ∧ u.val ≤ 2) :
    Links.pass k i u ⦃ p => PassAt p (t.stream H (i + 1)) η i u 0 256 128 2 (fun c => η (4 * i + c)) 0 0 ⦄ := by
  have le := end_le (modOf (4 * i))
  simp only [Links.pass, link_modulus hi, bind_tc_ok, base_val, rows_val, codes_val]
  refine spec_bind (on_rows_spec h.bw hi) fun rows hr => spec_bind groups_val fun g eg => ?_
  refine spec_bind (umul 64 81 eg rfl (by norm_num)) fun _ _ => spec_bind groups_val fun g' eg' => ?_
  refine spec_bind (umul 64 81 eg' rfl (by norm_num)) fun n en => spec_bind (table_spec hr en rfl) fun tb ht => ?_
  refine spec_bind (count_spec _) fun m em => spec_bind (umul _ _ rfl em (by nlinarith)) fun a ea => ?_
  have a8 : a.val ≤ 8 := by rw [ea]; nlinarith
  refine spec_bind (Pₘ := fun v => v.val.length = a.val ∧ ∀ s ∈ v.val, SumsAre s 7 2 (128 * 4) 0) ?_ fun v hv => ?_
  · refine index_loop _ (fun j (v : alloc.vec.Vec _) => v.val.length = j ∧ ∀ s ∈ v.val, SumsAre s 7 2 (128 * 4) 0) _ _ a _ (by simp)
      ⟨rfl, by simp⟩ ?_ ?_
    · rintro j it it' v hj e ⟨len, all⟩
      simp only [Links.pass_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, each_four, base_val]
      refine spec_bind (umul 4 128 rfl rfl (by norm_num)) fun b eb => ?_
      refine spec_bind (sums_zero (e := 7) (by norm_num) 128#usize rfl LIFT_BITS (by unfold LIFT_BITS; decide) b
        (by rw [eb]; norm_num)) fun s hs => ?_
      rw [show primesFor LIFT_BITS.val = 2 by unfold LIFT_BITS; rfl, eb] at hs
      refine spec_bind (alloc.vec.Vec.push_spec v s (by have := usize_big; omega)) fun v' ev =>
        spec.ret ⟨_, rfl, by simp [ev, len], fun s' h' => ?_⟩
      rcases List.mem_append.1 (ev ▸ h') with z | z
      exacts [all _ z, List.mem_singleton.1 z ▸ hs]
    · intro it it' v e w
      simp only [Links.pass_loop1.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, w⟩
  refine spec_bind (matrix_new hH k.toss i hi) fun mx hm => ?_
  refine spec_bind (adjoints_spec hi (w := 1) (n := 2) one_pos two_pos rfl (by norm_num) (l := rows.deref) (by simpa using hr)
    (φ := fun c => η (4 * i + c)) fun g hg c hc r _ => ?_) fun ws hw => ?_
  · rw [rho, show (4 * g + c) / 4 = g by omega, if_pos hg, show (4 * g + c) % 4 = c by omega]
    exact Int.mod_modEq _ _
  have len : v.val.length = count (modOf (4 * i)) * u.val := by rw [hv.1, ea, mul_comm]
  refine spec.ret ⟨⟨rfl, hi⟩, hu.2, h.toss ▸ hm, rfl, ht, ⟨1, rfl, two_pos, rfl, rfl, by norm_num, hw⟩, len,
    fun _ _ => ⟨Nat.zero_le _, fun _ => In_zero h128⟩, fun a ha g hg => ⟨0, hv.2 _ ?_, fun j _ => ⟨by simp, ?_⟩⟩⟩
  · have := row_le (n := count (modOf (4 * i))) ha
    rw [getElem!_pos _ _ (by dsimp only; rw [len, mul_comm _ u.val]; omega)]; exact List.getElem_mem _
  · simp [coefs, co_zero]
variable {p : Pass} {f : ℕ → Stream} {i inputs pos passed d n : ℕ} {φ : ℕ → ℕ → ℤ} {cnt : ℕ → ℕ} {y : ℕ → ℕ → O}
  (h : PassAt p f η i inputs pos passed d n φ cnt y)
include h
theorem pass_skip (len : Usize) (hl : spanOf i ∣ len.val) :
    Pass.skip p len ⦃ p => PassAt p f η i inputs (pos + len) passed d n φ cnt y ⦄ := by
  obtain ⟨m, em⟩ := hl
  have pos' : 0 < spanOf i := by unfold spanOf; split <;> norm_num
  unfold Pass.skip
  refine spans_at (h.list.1 ▸ h.list.2) fun s es => spec_bind (Usize.div_spec _ (by rw [es, h.list.1]; omega)) fun q eq => ?_
  rw [es, h.list.1, em, Nat.mul_div_cancel_left _ pos'] at eq
  refine spec_bind (Pₘ := fun x => MatrixAt x f i (pos + len)) ?_ fun x hx => spec.ret { h with matrix := hx }
  refine index_loop _ (fun j x => MatrixAt x f i (pos + spanOf i * j)) _ _ q _ (by simp) h.matrix ?_ ?_
  · intro j it it' x _ e w
    simp only [Pass.skip_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (matrix_next w) fun x' w' => spec.ret ⟨_, rfl, by rwa [Nat.mul_succ, ← add_assoc]⟩
  · intro it it' x e w
    simp only [Pass.skip_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by rwa [em, ← eq]⟩
theorem pass_next (most : passed + spanOf i ≤ 2 ^ 22) : Pass.next_span p ⦃ p =>
    PassAt p f η i inputs (pos + spanOf i) (passed + spanOf i) (strideOf i) (spanOf i * strideOf i / 16384)
      (fun c t => ∑ r ∈ range 256, η (4 * i + c) r * entryAt (f r) (pos + t)) cnt y ⦄ := by
  obtain ⟨ei, hi⟩ := h.list
  have hi' : p.i.val < 3 := ei ▸ hi
  have le := end_le (modOf (4 * i))
  obtain ⟨B, w, m, hB, eB, ew, em, eL, hm⟩ : ∃ B w m, B ≤ 32 ∧ spanOf i = 512 * B ∧ strideOf i * w = 128 ∧
      spanOf i * strideOf i / 16384 = m ∧ spanOf i = 128 * w * m ∧ 0 < m := by
    interval_cases i
    exacts [⟨32, 128, 1, by decide⟩, ⟨32, 128, 1, by decide⟩, ⟨4, 8, 2, by decide⟩]
  have hw : 0 < w := Nat.pos_of_mul_pos_left (ew ▸ (by norm_num : 0 < 128))
  unfold Pass.next_span
  refine spec_bind (matrix_next h.matrix) fun mx hm' => spans_at hi' fun s es => spec_bind (zeros s) fun z hz => ?_
  obtain ⟨c1, c2⟩ := hm'.codes
  rw [ei] at es
  rw [es, eB] at hz
  rw [show spanOf i / 16 = 32 * B by omega] at c1 c2
  refine spec_bind (Usize.div_spec _ (by simp)) fun q eq => ?_
  refine spec_bind (span_spec hB c1 (fun b hb g hg c hc => (c2 b hb g hg c hc).1) h.table hz (by simpa [c1] using eq)) fun ws hws => ?_
  refine spec_bind (At.arr DEGREES hi') fun deg ed => spans_at hi' fun s' es' => ?_
  have ed : deg.val = 128 * w := by
    rw [ed, ei]; unfold DEGREES ring.N ring.ESCROW
    have : strideOf i * deg.val = strideOf i * deg.val := rfl
    interval_cases i <;> simp [strideOf] at ew ⊢ <;> omega
  rw [ei] at es'
  refine spec_bind (adjoints_spec hi' hw hm ed (by omega) (l := ws.deref) (by rw [← eL, eB]; simpa using hws)
    (φ := fun c t => ∑ r ∈ range 256, η (4 * i + c) r * entryAt (f r) (pos + t)) fun g hg c hc t ht => ?_) fun v hv => ?_
  · rw [ei] at hg ⊢
    rw [sofar, sum_fours _ 64]
    refine Int.ModEq.sum fun G hG => Int.ModEq.sum fun k hk => ?_
    obtain ⟨lt, d⟩ := c2 (t / 16) (by omega) G (mem_range.1 hG) (t % 16) (by omega)
    rw [(at_row lt).1, (at_row lt).2, digit, d k (mem_range.1 hk), add_assoc, Nat.div_add_mod, rho,
      show (4 * g + c) / 4 = g by omega, if_pos hg, show (4 * g + c) % 4 = c by omega, mul_comm (η _ _)]
    exact (Int.mod_modEq _ _).mul_left _
  refine spec_bind (uadd _ _ h.passed es' (by omega)) fun a ea => ?_
  unfold MOST_PASSED
  refine spec_bind shift_one.2 fun top et => ?_
  simp only [massert, show a ≤ top by scalar_tac, if_true, bind_tc_ok]
  exact spec.ret { h with
    matrix := hm', passed := ea, span := ⟨w, ew, em ▸ hm, ed, em ▸ es'.trans eL, by rw [em]; omega, em ▸ ei ▸ hv⟩ }
theorem add_at (u : Usize) (hu : u.val < inputs) {r m' N z} (hr : Residues r m' N z) (hm : Within (modOf (4 * i)) m')
    (start : Usize) (hs : start.val + 16384 / d * n ≤ N) {v : ℕ → O} (hv : ∀ e < n, In d (v e))
    (hz : ∀ j < 16384 / d * n, z (start + j) = coefs d v j) (most : cnt u + 16384 / d * n ≤ 2 ^ 22) :
    Pass.add p u r start ⦃ p => PassAt p f η i inputs pos passed d n φ (Function.update cnt u (cnt u + 16384 / d * n))
      (Function.update y u fun c => y u c + lifted d n (φ c) v) ⦄ := by
  obtain ⟨ei, hi⟩ := h.list
  obtain ⟨w, ew, hn, ed, es, top, hF⟩ := h.span
  have le := end_le (modOf (4 * i))
  have few := h.few
  have hw : 0 < w := Nat.pos_of_mul_pos_left (ew ▸ (by norm_num : 0 < 128))
  have D : 16384 / d = 128 * w := Nat.div_eq_of_eq_mul_right (Nat.pos_of_mul_pos_right (ew ▸ (by norm_num : 0 < 128)))
    (by rw [mul_left_comm, ew]; norm_num)
  rw [D] at hs hz most ⊢
  simp only [Pass.add, link_modulus (ei ▸ hi : p.i.val < 3), bind_tc_ok, ei]
  refine spec_bind (count_spec _) fun m em => ?_
  generalize hc : count (modOf (4 * i)) = K at *
  let Old (a g : ℕ) (s : ring.evals.Sums) := ∃ x, SumsAre s 7 2 (128 * 4) x ∧
    ∀ j < 128 * 4, |x j| ≤ cnt a * 2 ^ 98 ∧ x j ≡ coefs 128 (y a) j [ZMOD prime (first (modOf (4 * i)) + g)]
  let New (g : ℕ) (s : ring.evals.Sums) := ∃ x, SumsAre s 7 2 (128 * 4) x ∧ ∀ j < 128 * 4, |x j| ≤ (cnt u + 128 * w * n : ℕ) * 2 ^ 98 ∧
    x j ≡ coefs 128 (fun c => y u c + lifted d n (φ c) v) j [ZMOD prime (first (modOf (4 * i)) + g)]
  have len : p.sums.val.length = K * inputs := hc ▸ h.len
  have row := row_le (n := K) hu
  refine spec_bind (Pₘ := fun s => s.val.length = K * inputs ∧ ∀ a < inputs, ∀ g < K,
    if a = u.val then New g s.val[K * a + g]! else Old a g s.val[K * a + g]!) ?_ fun s ⟨s1, s2⟩ => ?_
  · refine index_loop _ (fun j (s : alloc.vec.Vec _) => s.val.length = K * inputs ∧ ∀ a < inputs, ∀ g < K,
      if a = u.val ∧ g < j then New g s.val[K * a + g]! else Old a g s.val[K * a + g]!) _ _ m _ (by simp)
      ⟨len, fun a ha g hg => by rw [if_neg (by simp)]; exact hc ▸ h.sums a ha g (hc ▸ hg)⟩ ?_ ?_
    · rintro g it it' s hg e ⟨s1, s2⟩
      rw [em] at hg
      simp only [Pass.add_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
      refine spec_bind (first_spec _) fun a ea => spec_bind (uadd _ _ ea rfl (by omega)) fun b eb => ?_
      refine spec_bind (centred_row_spec hr b start p.span (by unfold Within at hm; omega) (by omega)) fun l hl => ?_
      rw [es, eb] at hl
      have hl : Ints l.deref.val (128 * w * n) fun j => Int.bmod (coefs d v j) (prime (first (modOf (4 * i)) + g)) :=
        ⟨by simpa using hl.1, fun j hj => by simpa [hz j hj] using hl.2 j hj⟩
      refine spec_bind (evals_of_parts hw p.degree ed LIFT_BITS (by unfold LIFT_BITS; decide) _ hl
        ⟨dvd_mul_right _ n, by positivity, by omega⟩ fun _ _ => (half_prime _ _).trans_lt (by norm_num)) fun x hx => ?_
      refine spec_bind (count_spec _) fun m' em' => spec_bind (umul K _ (hc ▸ em') rfl (by nlinarith)) fun i5 e5 => ?_
      refine spec_bind (uadd _ _ e5 rfl (by nlinarith)) fun i6 e6 => spec_bind (At.vec_cell s (by rw [s1, mul_comm]; omega)) ?_
      rintro ⟨_, back⟩ ⟨rfl, eb'⟩
      refine spec_bind (At.vec p.weights (by rw [hF.1, hc]; exact hg)) ?_
      rintro _ rfl
      have old := s2 u hu g hg
      rw [if_neg (by simp), ← e6] at old
      obtain ⟨x0, h0, b0⟩ := old
      refine spec_bind (add_inner_spec (rows := 4) h0 (hF.2 g (hc ▸ hg)) hx ⟨le_rfl, by unfold LIFT_BITS; decide⟩) fun s' hs' => ?_
      dsimp only at eb'
      refine spec.ret ⟨_, rfl, by rw [eb']; simpa using s1, fun a ha g' hg' => ?_⟩
      rw [eb', At.get_set]
      by_cases z : a = u.val ∧ g' = g.val
      · obtain ⟨rfl, rfl⟩ := z
        rw [if_pos ⟨rfl, Nat.lt_succ_self _⟩, if_pos ⟨e6, by rw [s1, mul_comm]; omega⟩]
        refine ⟨_, hs', fun j hj => ⟨(abs_add_le _ _).trans ?_, ?_⟩⟩
        · refine (add_le_add (b0 j hj).1 (inner_le hw (turns_le fun _ _ => half_prime _ _) (fun _ => half_prime _ _) j)).trans_eq ?_
          push_cast; ring
        · have k := inner_lift (c := j / 128) ew φ hv (Nat.mod_lt j (show 0 < 128 by norm_num))
          rw [Nat.div_add_mod] at k
          refine ((b0 j hj).2.add (inner_modEq (turns_modEq fun _ _ => bmod_modEq _ _) (fun _ => bmod_modEq _ _) j)).trans ?_
          rw [k]; exact congrArg (· % _) (co_add _ _ _).symm
      · have ne : i6.val ≠ K * a + g' := fun q => z (by
          have := congrArg (· / K) q
          have := congrArg (· % K) q
          simp only [e6, (at_row hg).1, (at_row hg).2, (at_row hg').1, (at_row hg').2] at *
          omega)
        rw [if_neg (show ¬ (i6.val = K * a + g' ∧ _) from fun q => ne q.1)]
        have := s2 a ha g' hg'
        rwa [if_congr (show a = u.val ∧ g' < g.val ↔ a = u.val ∧ g' < g.val + 1 by omega) rfl rfl] at this
    · rintro it it' s e ⟨s1, s2⟩
      simp only [Pass.add_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, s1, fun a ha g hg => by simpa only [em, hg, and_true] using s2 a ha g hg⟩
  refine spec.ret { h with len := hc ▸ s1, inside := fun a ha => ?_, sums := fun a ha g hg => ?_ }
  · by_cases z : a = u.val
    · subst z
      simp only [Function.update_self]
      exact ⟨most, fun c => ((h.inside _ ha).2 c).add h128 (In_sum h128 _ _ fun _ _ => in_lift _ _)⟩
    · simp only [Function.update_of_ne z]; exact h.inside a ha
  · have := s2 a ha g (hc ▸ hg)
    rw [hc]
    by_cases z : a = u.val
    · subst z
      simp only [Function.update_self]; rwa [if_pos rfl] at this
    · simp only [Function.update_of_ne z]; rwa [if_neg z] at this
omit X h in
theorem coefs_from {d w a j : ℕ} (ew : d * w = 128) (v : ℕ → O) :
    coefs d v (16384 / d * a + j) = coefs d (fun e => v (a + e)) j := by
  have pos : 0 < 16384 / d := Nat.div_pos (by have := Nat.le_of_dvd (by norm_num) (⟨w, ew.symm⟩ : d ∣ 128); omega)
    (Nat.pos_of_mul_pos_right (ew ▸ (by norm_num : 0 < 128)))
  rw [coefs, coefs, Nat.mul_add_div pos, Nat.mul_add_mod]
/-- The values start at element a of a vector of m elements. -/
theorem pass_add (u : Usize) (hu : u.val < inputs) {r m' m v a} (hr : Holds r m' d m v) (hm : Within (modOf (4 * i)) m')
    (start : Usize) (hs : start.val = 16384 / d * a ∧ a + n ≤ m ∧ 16384 / d * m < 2 ^ 26) (most : cnt u + 16384 / d * n ≤ 2 ^ 22) :
    Pass.add p u r start ⦃ p => PassAt p f η i inputs pos passed d n φ (Function.update cnt u (cnt u + 16384 / d * n))
      (Function.update y u fun c => y u c + lifted d n (φ c) fun e => v (a + e)) ⦄ := by
  obtain ⟨w, ew, -⟩ := h.span
  refine add_at h u hu hr.res hm start ?_ (fun e he => hr.inside _ (by omega)) (fun j _ => hs.1 ▸ coefs_from ew v) most
  rw [hs.1, ← mul_add]; exact Nat.mul_le_mul_left _ hs.2.1
theorem pass_add_integers (u : Usize) (hu : u.val < inputs) (l : Slice I64) {m v a b} (hl : Short l.val d m v b)
    (start : Usize) (hs : start.val = 16384 / d * a ∧ a + n ≤ m) (most : cnt u + 16384 / d * n ≤ 2 ^ 22) :
    Pass.add_integers p u l start ⦃ p => PassAt p f η i inputs pos passed d n φ (Function.update cnt u (cnt u + 16384 / d * n))
      (Function.update y u fun c => y u c + lifted d n (φ c) fun e => v (a + e)) ⦄ := by
  obtain ⟨ei, hi⟩ := h.list
  obtain ⟨w, ew, hn, ed, es, top, -⟩ := h.span
  have D : 16384 / d = 128 * w := Nat.div_eq_of_eq_mul_right (Nat.pos_of_mul_pos_right (ew ▸ (by norm_num : 0 < 128)))
    (by rw [mul_left_comm, ew]; norm_num)
  have fit : start.val + 16384 / d * n ≤ l.val.length := by rw [hl.ints.1, hs.1, ← mul_add]; exact Nat.mul_le_mul_left _ hs.2
  have : l.val.length ≤ Usize.max := l.property
  rw [← D] at es top
  simp only [Pass.add_integers, link_modulus (ei ▸ hi : p.i.val < 3), bind_tc_ok, ei]
  refine spec_bind (Usize.add_spec (by omega)) fun e he => ?_
  have he : e.val = start.val + 16384 / d * n := by rw [← es]; simpa using he
  rw [Slice.index_SliceIndexRangeUsizeSliceInst]
  refine spec_bind (At.part l (by omega) (by omega)) fun s hs' => ?_
  refine spec_bind (residues_of _ s (n := 16384 / d * n) (x := coefs d fun e => v (a + e)) ⟨by omega, fun j hj => ?_⟩ (by omega))
    fun r hr => add_at h u hu hr ⟨le_rfl, le_rfl⟩ 0#usize (by simp) (fun e he => hl.inside _ (by omega)) (fun j _ => by simp) most
  rw [hs'.2.1 j (by omega), hl.ints.2 _ (by rw [← hl.ints.1]; omega), hs.1, coefs_from ew]
theorem pass_finish : Pass.finish p ⦃ r => r.val.length = inputs ∧ ∀ u < inputs, Holds r.val[u]! (modOf (4 * i)) 128 4 (y u) ⦄ := by
  obtain ⟨ei, hi⟩ := h.list
  have le := end_le (modOf (4 * i))
  have few := h.few
  have len := h.len
  have sums := h.sums
  simp only [Pass.finish, link_modulus (ei ▸ hi : p.i.val < 3), bind_tc_ok, ei, each_four, base_val]
  generalize hm : modOf (4 * i) = m at *
  have K0 : 0 < count m := by cases m <;> decide
  refine spec_bind (umul 4 128 rfl rfl (by norm_num)) fun b eb => spec_bind (residues_zero m b (by omega)) fun z hz => ?_
  refine spec_bind (count_spec _) fun c ec => spec_bind (Usize.div_spec _ (by omega)) fun q eq => ?_
  have eq : q.val = inputs := by simpa [len, ec, Nat.mul_div_cancel_left _ K0] using eq
  refine spec_bind (alloc.vec.from_elem_spec _ z q residues_clone) fun cl hcl => ?_
  let I (j : ℕ) (o : alloc.vec.Vec ring.residues.Residues) := o.val.length = inputs ∧ ∀ u < inputs, ∃ F, RowsAre o.val[u]! m 512 F ∧
    ∀ g < count m, j ≤ count m * u + g → ∀ t < 512, F g t = coefs 128 (y u) t % prime (first m + g)
  have go : ∀ j (v : alloc.vec.Vec ring.evals.Sums) o, v.val = p.sums.val.take j → j ≤ count m * inputs → I j o →
      Pass.finish_loop v m o ⦃ I 0 ⦄ := by
    intro j
    induction j with
    | zero =>
      intro v o hv _ w
      unfold Pass.finish_loop
      rw [loop]
      refine spec_bind (Pₘ := fun r => r = .done o) ?_ (by rintro _ rfl; exact spec.ret w)
      obtain ⟨⟨r, v'⟩, e, e1, -⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global v)
      obtain rfl : r = none := by simpa [hv] using e1
      simp only [Pass.finish_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec.ret rfl
    | succ j ih =>
      intro v o hv hj w
      unfold Pass.finish_loop
      rw [loop]
      obtain ⟨⟨r, v'⟩, e, e1, e2⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global v)
      have lt : j < p.sums.val.length := by omega
      rw [hv, List.take_succ_eq_append_getElem lt] at e1 e2
      rw [List.getLast?_concat] at e1
      rw [List.dropLast_concat] at e2
      dsimp only at e1 e2
      subst e1
      refine spec_bind (Pₘ := fun r => ∃ o', r = .cont (v', o') ∧ I j o') ?_ (by rintro _ ⟨o', rfl, w'⟩; exact ih v' o' e2 (by omega) w')
      have lv : (alloc.vec.Vec.len v').val = j := by simp [e2]; omega
      have hu : j / count m < inputs := Nat.div_lt_of_lt_mul (by omega)
      have hg : j % count m < count m := Nat.mod_lt _ K0
      simp only [Pass.finish_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (count_spec _) fun c1 f1 => spec_bind (Usize.div_spec _ (by omega)) fun u eu => ?_
      refine spec_bind (first_spec _) fun a ea => spec_bind (count_spec _) fun c2 f2 => ?_
      refine spec_bind (Usize.rem_spec _ (by omega)) fun g0 eg0 => ?_
      rw [lv, f1] at eu
      rw [lv, f2] at eg0
      refine spec_bind (uadd _ _ ea eg0 (by omega)) fun g eg => prime_at (by omega) fun pr hp => ?_
      refine spec_bind (At.vec_cell o (by rw [w.1]; omega)) ?_
      rintro ⟨_, back⟩ ⟨rfl, eb'⟩
      obtain ⟨F, hF, old⟩ := w.2 u (by omega)
      refine spec_bind (row_mut_spec hF g (by omega)) ?_
      rintro ⟨row, put⟩ ⟨hrow, hput⟩
      obtain ⟨x, hx, bx⟩ := sums _ hu _ hg
      rw [Nat.div_add_mod, getElem!_pos _ j lt] at hx
      refine spec_bind (sums_residues hx two_pos hp row hrow.1) fun s hs => ?_
      refine spec.ret ⟨_, rfl, by rw [eb']; simpa using w.1, fun u' hu' => ?_⟩
      dsimp only at eb' hput
      rw [eb', At.get_set]
      have back' := Nat.div_add_mod j (count m)
      by_cases z : u.val = u'
      · rw [if_pos ⟨z, by rw [w.1]; omega⟩, ← z]
        refine ⟨_, hput s (fun t => coefs 128 (y u) t % prime g) ⟨hs.1, fun t ht => ?_⟩, fun g' hg' le' t ht => ?_⟩
        · have cap2 : (2 : ℤ) ^ 22 * 2 ^ 98 ≤ cap 2 := by simp [cap, aux, prod_range_succ]
          have c := (h.inside _ hu).1
          rw [(hs.2 t ht).2 ((bx t ht).1.trans (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by norm_num)) cap2)), eg, eu]
          exact (bx t ht).2
        · rw [eg, Nat.add_sub_cancel_left]
          by_cases s : g' = j % count m
          · rw [s, Function.update_self]
          · rw [Function.update_of_ne s]; exact old g' hg' (by rw [eu] at le' ⊢; omega) t ht
      · rw [if_neg fun s => z s.1]
        obtain ⟨F', hF', old'⟩ := w.2 u' hu'
        refine ⟨F', hF', fun g' hg' le' => old' g' hg' (Nat.lt_of_le_of_ne le' fun s => z ?_)⟩
        rw [eu, s, (at_row hg').1]
  refine spec_mono (go _ p.sums cl (by rw [← len, List.take_length]) le_rfl ⟨by simp [hcl.1, eq], fun u hu =>
    ⟨fun g i => (0 : ℕ → ℤ) i % prime (first m + g), ?_, fun g hg le' => absurd le' (by have := row_le (n := count m) hu; rw [mul_comm _ inputs]; omega)⟩⟩) fun o w =>
      ⟨w.1, fun u hu => ?_⟩
  · rw [hcl.1, getElem!_pos _ u (by simpa [eq] using hu), List.getElem_replicate]
    rw [eb] at hz; exact residues_iff.1 hz
  · obtain ⟨F, hF, all⟩ := w.2 u hu
    exact ⟨hF.residues fun g hg => all g hg (Nat.zero_le _), fun c _ => (h.inside u hu).2 c⟩
end Refine.MoulinUnaided.Engine
