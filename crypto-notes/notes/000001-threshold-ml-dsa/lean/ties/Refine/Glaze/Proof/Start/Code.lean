import Refine.Glaze.Statement.Parts.Start
import Refine.Glaze.Proof.Listed.Loops
/-! # check::start computes the text -/
noncomputable section
namespace Refine.Glaze.Start
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Mldsa (set_get read_spec)
open Nonce (fits128 wideOf)
open Listed (Half Table Waves cosine atRoot half_spec shl shr cosines_spec wave_spec term_le at_spec larger_spec)

abbrev Full := Std.Array I128 256#usize

theorem within_mem (x : ℤ) {low high : ℤ} (h : low ≤ high) : low ≤ within x low high ∧ within x low high ≤ high := by
  unfold within; omega
theorem within_spec (x low high : I128) (hl : -2 ^ 127 < low.val) (hh : -2 ^ 127 < high.val) :
    check.within x low high ⦃ r => r.val = within x.val low.val high.val ⦄ := by
  have := Fx.bnd x; have := Fx.bnd low; have := Fx.bnd high
  unfold check.within
  step with larger_spec x low as ⟨a, ea⟩
  step with Listed.neg_spec a (by rw [abs_lt]; omega) as ⟨b, eb⟩
  step with Listed.neg_spec high (by rw [abs_lt]; omega) as ⟨c, ec⟩
  step with larger_spec b c as ⟨d, ed⟩
  refine spec_mono (Listed.neg_spec d (by rw [abs_lt]; omega)) fun r e => ?_
  unfold within; omega
theorem root_spec (x : I128) (h : 0 ≤ x.val) : fixed.sqrt x ⦃ r => r.val = (x.val * 2 ^ 64).sqrt ⦄ := by
  unfold fixed.sqrt
  have c := Fx.hcastU x
  have b := Fx.bnd x
  rw [Int.emod_eq_of_lt h (by omega)] at c
  simp only [lift, bind_tc_ok]
  generalize IScalar.hcast UScalarTy.U128 x = m at c ⊢
  step as ⟨hi, ehi⟩
  step as ⟨lo, elo⟩
  step as ⟨r, er⟩
  have e : hi.val * 2 ^ 128 + lo.val = (x.val * 2 ^ 64).toNat := by
    rw [ehi, elo, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits]]
    omega
  have le : r.val ≤ 2 ^ 96 := by rw [er, e]; exact (Nat.sqrt_lt'.2 (by omega)).le
  rw [Fx.hcastI, Fx.bmod128 (by rw [abs_lt]; omega), Int.sqrt, ← e, ← er]
theorem gate_spec (k u c : I128) {β : Type} (f : I128 → Result β) (P : β → Prop)
    (h : ∀ r : I128, r.val = (if u.val < c.val then 0 else k.val) → f r ⦃ P ⦄) : (do
      let m ← fixed.mask (u >= c)
      let s ← lift (UScalar.hcast .I128 m)
      let r ← lift (k &&& s)
      f r) ⦃ P ⦄ := by
  step as ⟨m, hm⟩
  have v := hm.val
  simp only [lift, bind_tc_ok]
  have e : (UScalar.hcast .I128 m).bv = m.bv := BitVec.setWidth_eq _
  refine h _ ?_
  split at v <;> rename_i t
  · have : m.bv = BitVec.allOnes _ := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_allOnes]; exact v)
    rw [if_neg (not_lt.2 (by simpa using t))]
    exact congrArg IScalar.val ((IScalar.eq_equiv_bv_eq _ k).2 (by rw [IScalar.bv_and, e, this]; exact BitVec.and_allOnes (x := k.bv)))
  · have : m.bv = 0#_ := BitVec.eq_of_toNat_eq v
    rw [if_pos (by simpa using t)]
    exact congrArg IScalar.val ((IScalar.eq_equiv_bv_eq _ 0#i128).2 (by rw [IScalar.bv_and, e, this]; exact BitVec.and_zero (x := k.bv)))

variable (rooted : Bool) (a : Wide)
theorem half_le (t : ℕ) : |half a t| ≤ 2 ^ 60 := by
  have := within_mem (if t = 0 then a 0 / 2 ^ 40 else a (.ofNat 256 t) / 2 ^ 41 - a (.ofNat 256 (256 - t)) / 2 ^ 41)
    (low := -2 ^ 58) (high := 2 ^ 58) (by norm_num)
  rw [half, abs_le]; omega
/-- The divisor is at least 2^44, so the image is at most 2^68. -/
theorem divisor_ge {v : ℤ} (h : 2 ^ 44 ≤ v) : 2 ^ 44 ≤ if rooted then (v * 2 ^ 64).sqrt else v := by
  split
  · have : 2 ^ 44 ≤ Nat.sqrt (v * 2 ^ 64).toNat := Nat.le_sqrt'.2 (by omega)
    rw [Int.sqrt]; exact_mod_cast this
  · exact h
theorem over_le {w : ℤ} (h : 2 ^ 44 ≤ w) : 0 ≤ 2 ^ 48 * 2 ^ 64 / w ∧ 2 ^ 48 * 2 ^ 64 / w ≤ 2 ^ 68 :=
  ⟨Int.ediv_nonneg (by norm_num) (by omega), Int.ediv_le_of_le_mul (by omega) (by omega)⟩
theorem image_le (z : ℕ) : |image rooted a z| ≤ 2 ^ 68 := by
  have := over_le (divisor_ge rooted (within_mem (atRoot (half a) z / 2 ^ 40) (low := 2 ^ 44) (high := 2 ^ 66) (by norm_num)).1)
  unfold image
  dsimp only
  split
  · norm_num
  · exact abs_le.2 ⟨le_trans (by norm_num) this.1, this.2⟩
theorem sum_le (t n : ℕ) : |∑ z ∈ range n, image rooted a z * cosine t z| ≤ n * 2 ^ 117 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 117) fun z _ => ?_).trans (by simp))
  exact (term_le (image_le rooted a z) t z).trans (by norm_num)
theorem back_le (t : ℕ) : |back rooted a t| ≤ 2 ^ 117 := by
  have := abs_le.1 (sum_le rooted a t 128)
  rw [back, abs_le]; omega

theorem wide_get (x : Full) (t : ℕ) (h : t < 256) : (wideOf x)[(Fin.ofNat 256 t)] = (x.val[t]!).val := by
  simp only [wideOf, Fin.getElem_fin, Vector.getElem_ofFn, Fin.val_ofNat, Nat.mod_eq_of_lt h]
theorem halves_spec (x : Full) (n : Usize) (hn : n.val = 128) (most : I128) (hm : most.val = 2 ^ 58) (p : Half)
    (h0 : (p.val[0]!).val = half ((wideOf x)[·]) 0) :
    check.start_loop0 ⟨1#usize, n⟩ x most p ⦃ r => ∀ t < 128, (r.val[t]!).val = half ((wideOf x)[·]) t ⦄ := by
  have hN := N_val
  unfold check.start_loop0
  refine spec_mono (fill_loop _ (fun t (v : I128) => v.val = half ((wideOf x)[·]) t) _ _ _ (by simp [hn]) (by simp [hn]) ?_ ?_) ?_
  · intro t it it' y t1 ht e _ _
    have ht : t.val < 128 := hn ▸ ht
    have t1 : 1 ≤ t.val := t1
    simp only [check.start_loop0.body, e, bind_tc_ok]
    step with read_spec x t (by simp; omega) as ⟨u, eu⟩
    step with shr u 41#i32 41 rfl (by norm_num) as ⟨u1, eu1⟩
    step as ⟨j, ej⟩
    step with read_spec x j (by simp; omega) as ⟨w, ew⟩
    step with shr w 41#i32 41 rfl (by norm_num) as ⟨w1, ew1⟩
    have := Fx.bnd u; have := Fx.bnd w
    have := fits128 (x := u1.val - w1.val) (by rw [abs_lt]; omega)
    step as ⟨d, ed⟩
    step with Listed.neg_spec most (by rw [hm]; norm_num) as ⟨low, el⟩
    step with within_spec d low most (by omega) (by omega) as ⟨v, ev⟩
    step as ⟨y', ey⟩
    refine ⟨v, ?_, by rw [ey]⟩
    rw [ev, half, if_neg (by omega), wide_get x _ (by omega), wide_get x _ (by omega), ed, eu1, ew1, eu, ew, el, hm, ej, hN]
  · intro it it' y e; simp [check.start_loop0.body, e]
  · intro r h t ht
    by_cases z : t = 0
    · rw [z, h.2 0 (.inl (by decide)), h0]
    · exact h.1 t (show 1 ≤ t by omega) (hn ▸ ht)
theorem images_spec (n : Usize) (hn : n.val = 128) (y : Half) (hy : ∀ z < 128, (y.val[z]!).val = atRoot (half a) z) :
    check.start_loop1 ⟨0#usize, n⟩ rooted y ⦃ r => ∀ z < 128, (r.val[z]!).val = image rooted a z ⦄ := by
  unfold check.start_loop1
  refine spec_mono (fill_loop _ (fun z (v : I128) => v.val = image rooted a z) _ _ _ (by simp) (by simp [hn]) ?_ ?_) ?_
  · intro z it it' x _ hz e _ old
    have hz : z.val < 128 := hn ▸ hz
    simp only [check.start_loop1.body, e, bind_tc_ok]
    step with read_spec x z hz as ⟨u, eu⟩
    rw [old _ (.inr le_rfl)] at eu
    step with shr u 40#i32 40 rfl (by norm_num) as ⟨u1, eu1⟩
    step with shl 1#i128 44#i32 44 rfl (by norm_num) (by decide) as ⟨low, el⟩
    have el : low.val = 2 ^ 44 := el
    step with shl 1#i128 66#i32 66 rfl (by norm_num) (by decide) as ⟨high, eh⟩
    have eh : high.val = 2 ^ 66 := eh
    step with within_spec u1 low high (by omega) (by omega) as ⟨v, ev⟩
    rw [eu1, eu, hy _ hz, el, eh] at ev
    have v1 : 2 ^ 44 ≤ v.val := ev ▸ (within_mem _ (by norm_num)).1
    step with shl 1#i128 48#i32 48 rfl (by norm_num) (by decide) as ⟨one, eo⟩
    have eo : one.val = 2 ^ 48 := eo
    refine spec_bind (Pₘ := fun w : I128 => w.val = if rooted then (v.val * 2 ^ 64).sqrt else v.val) (by
      cases rooted
      · exact (spec_ok _).2 rfl
      · exact root_spec v (by omega)) fun w ew => ?_
    have w1 : 2 ^ 44 ≤ w.val := ew ▸ divisor_ge rooted v1
    have q := over_le w1
    have td : (one.val * 2 ^ 64).tdiv w.val = 2 ^ 48 * 2 ^ 64 / w.val := by rw [eo, Int.tdiv_eq_ediv_of_nonneg (by norm_num)]
    step with div_spec one w (by omega) (by rw [td, abs_lt]; omega) as ⟨k, ek⟩
    step with read_spec x z hz as ⟨s, es⟩
    rw [old _ (.inr le_rfl)] at es
    step with shl 1#i128 84#i32 84 rfl (by norm_num) (by decide) as ⟨c, ec⟩
    have ec : c.val = 2 ^ 84 := ec
    refine gate_spec k s c _ _ fun g eg => ?_
    step as ⟨y', ey⟩
    exact ⟨g, by rw [eg, es, hy _ hz, ec, ek, td, ew, ev, image], by rw [ey]⟩
  · intro it it' y e; simp [check.start_loop1.body, e]
  · exact fun r h z hz => h.1 z (Nat.zero_le _) (hn ▸ hz)
theorem backs_spec (n : Usize) (hn : n.val = 128) {c : Table} (hc : Waves c) (p y : Half)
    (hy : ∀ z < 128, (y.val[z]!).val = image rooted a z) :
    check.start_loop2 ⟨0#usize, n⟩ c p y ⦃ r => ∀ t < 128, (r.val[t]!).val = back rooted a t ⦄ := by
  unfold check.start_loop2
  refine spec_mono (fill_loop _ (fun t (v : I128) => v.val = back rooted a t) _ _ _ (by simp) (by simp [hn]) ?_ ?_) ?_
  · intro t it it' x _ ht e _ _
    have ht : t.val < 128 := hn ▸ ht
    simp only [check.start_loop2.body, e, bind_tc_ok]
    step with half_spec as ⟨m, em⟩
    have inner : check.start_loop2_loop0 ⟨0#usize, m⟩ c y t 0#i128 ⦃ s => s.val = ∑ z ∈ range 128, image rooted a z * cosine t.val z ⦄ := by
      unfold check.start_loop2_loop0
      refine index_loop _ (fun u (s : I128) => s.val = ∑ z ∈ range u, image rooted a z * cosine t.val z) _ _ _ _
        (by simp) (by simp) ?_ ?_
      · intro z it it' s hz e hs
        have hz : z.val < 128 := em ▸ hz
        simp only [check.start_loop2_loop0.body, e, bind_tc_ok]
        step with read_spec y z hz as ⟨u, eu⟩
        refine wave_spec hc t z ht hz _ _ fun v ev => ?_
        have b := term_le (image_le rooted a z.val) t.val z.val
        rw [← hy _ hz, ← eu, ← ev] at b
        step with times_spec u v (b.trans_lt (by norm_num)) as ⟨w, ew⟩
        have sum : s.val + w.val = ∑ z ∈ range (z.val + 1), image rooted a z * cosine t.val z := by
          rw [hs, ew, eu, hy _ hz, ev, sum_range_succ]
        have := abs_le.1 (sum_le rooted a t.val (z.val + 1))
        have := fits128 (x := s.val + w.val) (by rw [sum, abs_lt]; omega)
        step as ⟨s', es⟩
        exact ⟨_, rfl, es.trans sum⟩
      · intro it it' s e hs
        simp only [check.start_loop2_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, em ▸ hs⟩
    step with inner as ⟨s, es⟩
    step with shr s 7#i32 7 rfl (by norm_num) as ⟨v, ev⟩
    step as ⟨y', ey⟩
    exact ⟨v, by rw [ev, es, back], by rw [ey]⟩
  · intro it it' y e; simp [check.start_loop2.body, e]
  · exact fun r h t ht => h.1 t (Nat.zero_le _) (hn ▸ ht)
theorem whole_spec (n : Usize) (hn : n.val = 128) (p : Half) (hp : ∀ t < 128, (p.val[t]!).val = back rooted a t) (o : Full)
    (h0 : ∀ j < 256, (o.val[j]!).val = if j = 0 then back rooted a 0 else 0) :
    check.start_loop3 ⟨1#usize, n⟩ p o ⦃ r => ((wideOf r)[·]) = start rooted a ⦄ := by
  have hN := N_val
  unfold check.start_loop3
  refine index_loop _ (fun t (y : Full) => 1 ≤ t ∧ ∀ j < 256, (y.val[j]!).val =
    if j < t then back rooted a j else if 256 - t < j then -back rooted a (256 - j) else 0) _ _ _ _ (by simp [hn]) ⟨le_rfl, ?_⟩ ?_ ?_
  · intro j hj
    rw [h0 j hj]
    by_cases c : j = 0
    · subst c; simp
    · rw [if_neg c, if_neg (by simp; omega), if_neg (by simp; omega)]
  · rintro t it it' y ht e ⟨t1, hy⟩
    have ht : t.val < 128 := hn ▸ ht
    simp only [check.start_loop3.body, e, bind_tc_ok]
    step with read_spec p t ht as ⟨u, eu⟩
    step as ⟨y1, e1⟩
    step with read_spec p t ht as ⟨w, ew⟩
    step as ⟨k, ek⟩
    have eu : u.val = back rooted a t.val := by rw [eu, hp _ ht]
    have ew : w.val = back rooted a t.val := by rw [ew, hp _ ht]
    step with Listed.neg_spec w (by rw [ew]; exact (back_le rooted a _).trans_lt (by norm_num)) as ⟨v, ev⟩
    step as ⟨z, ez⟩
    refine ⟨_, rfl, by omega, fun j hj => ?_⟩
    rw [ez, set_get _ _ _ _ (by simp; omega), e1, set_get _ _ _ _ (by simp; omega)]
    by_cases c : j = k.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), ev, ew, show 256 - j = t.val by omega]
    · rw [if_neg c]
      by_cases d : j = t.val
      · rw [if_pos d, if_pos (by omega), eu, d]
      · rw [if_neg d, hy j hj]
        split_ifs <;> first | rfl | omega
  · rintro it it' y e ⟨-, hy⟩
    simp only [check.start_loop3.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, funext fun j => ?_⟩
    have := j.isLt
    have g : (wideOf y)[j] = (y.val[j.val]!).val := by simp only [wideOf, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [g, hy j j.isLt, hn, start]
    split_ifs <;> first | rfl | omega
theorem start_spec (x : Full) : check.start x rooted ⦃ r => ((wideOf r)[·]) = start rooted ((wideOf x)[·]) ⦄ := by
  unfold check.start
  step with cosines_spec as ⟨c, hc⟩
  step with shl 1#i128 58#i32 58 rfl (by norm_num) (by decide) as ⟨most, hm⟩
  have hm : most.val = 2 ^ 58 := hm
  step with read_spec x 0#usize (by decide) as ⟨u, eu⟩
  step with shr u 40#i32 40 rfl (by norm_num) as ⟨u1, eu1⟩
  step with Listed.neg_spec most (by rw [hm]; norm_num) as ⟨low, el⟩
  step with within_spec u1 low most (by omega) (by omega) as ⟨v, ev⟩
  step as ⟨p0, e0⟩
  step with half_spec as ⟨n0, h0⟩
  step with halves_spec x n0 h0 most hm p0 (by
    rw [e0, set_get _ _ _ _ (by decide), if_pos (by decide), ev, eu1, eu, el, hm, half, if_pos rfl]
    exact congrArg (fun q : ℤ => within (q / 2 ^ 40) (-2 ^ 58) (2 ^ 58)) (wide_get x 0 (by norm_num)).symm) as ⟨p1, e1⟩
  step with at_spec p1 hc _ e1 (fun t _ => half_le _ t) as ⟨y, ey⟩
  step with half_spec as ⟨n1, h1⟩
  step with images_spec rooted _ n1 h1 y ey as ⟨y1, ey1⟩
  step with half_spec as ⟨n2, h2⟩
  step with backs_spec rooted _ n2 h2 hc p1 y1 ey1 as ⟨p2, e2⟩
  step with read_spec p2 0#usize (by decide) as ⟨w, ew⟩
  step as ⟨o, eo⟩
  step with half_spec as ⟨n3, h3⟩
  refine whole_spec rooted _ n3 h3 p2 e2 o fun j hj => ?_
  rw [eo, set_get _ _ _ _ (by decide)]
  split <;> rename_i z
  · rw [if_pos (show j = 0 from z), ew]; exact e2 0 (by norm_num)
  · rw [if_neg (show ¬ j = 0 from z), repeat_get _ _ _ (by simpa using hj)]; rfl

theorem computes : Computes := fun a => ⟨start_spec false a, start_spec true a⟩

end Refine.Glaze.Start
