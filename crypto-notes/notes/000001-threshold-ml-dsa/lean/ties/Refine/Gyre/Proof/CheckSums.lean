import Refine.Gyre.Proof.CheckWeights
/-! # The thirty values that a fold opens -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Finset
open _root_.Gyre _root_.Gyre.Engine

theorem table_read {t : Array Word16 15#usize} (ht : Table t) {i : Usize} {u : ℕ} (e : i.val + 16 = u) (hu : u < 31) :
    Array.index_usize t i ⦃ a => ∀ j : Usize, j.val < 16 → Array.index_usize a j ⦃ x => Is x (lw u j.val) ⦄ ⦄ := by
  refine spec_mono (row_array ht rfl (by omega)) fun a ha j hj => ?_
  step as ⟨x, hx⟩
  have := ha.at ⟨j.val, hj⟩
  rw [hx, ← getElem!_pos a.val j.val (by simpa using hj), ← e, Nat.add_comm]
  exact this
theorem extend_row [gyre.Ext] {t : Array Word16 15#usize} (ht : Table t) {v : Slice U32} {n : ℕ} {f : ℕ → Fq} (hv : Reads v.val n f)
    {a : Usize} (ha : a.val + 16 ≤ n) (u : Usize) (hu : u.val < 15) :
    check.extend_loop0_loop0 ⟨0#usize, 16#usize⟩ t v a u 0#u64 ⦃ s =>
      s.val ≤ 16 * 2 ^ 46 ∧ (s.val : Fq) = ∑ j ∈ range 16, lw (u.val + 16) j * f (a.val + j) ⦄ := by
  unfold check.extend_loop0_loop0
  have := hv.1
  refine index_loop _ (fun k (s : U64) => s.val ≤ k * 2 ^ 46 ∧ (s.val : Fq) = ∑ j ∈ range k, lw (u.val + 16) j * f (a.val + j))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have hj' : j.val < 16 := by simpa using hj
    simp only [check.extend_loop0_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (table_read ht rfl (by omega)) fun row hrow => spec_bind (hrow j hj') fun x hx => ?_
    step as ⟨i, hi⟩
    refine spec_bind (read_slice hv hi (by omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have hq : (q - 1) * (q - 1) ≤ 2 ^ 46 := by norm_num [q]
    have hq' : q < 2 ^ 24 := by norm_num [q]
    have x1 := hx.1
    have y1 := hy.1
    have hp : x.val * y.val ≤ (q - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
    simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, UScalar.cast_val_eq, UScalar.size,
      UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (show x.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y.val < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show x.val * y.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show s.val + x.val * y.val < 2 ^ 64 by omega)]
    exact ⟨by omega, by rw [Nat.cast_add, Nat.cast_mul, h2, hx.2, hy.2, sum_range_succ]⟩
  · rintro it it' s e hs
    simp only [check.extend_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem extend_spec [gyre.Ext] {t : Array Word16 15#usize} (ht : Table t) {v : Slice U32} {n : ℕ} {f : ℕ → Fq} (hv : Reads v.val n f)
    {a : Usize} (ha : a.val + 16 ≤ n) : check.extend t v a ⦃ r => Reads r.val 31 (ip fun j => f (a.val + j)) ⦄ := by
  unfold check.extend check.extend_loop0
  have := hv.1
  step as ⟨s, back, h1, h2, h3⟩
  step as ⟨i, hi⟩
  step as ⟨s1, e1, l1⟩
  step as ⟨s2, e2⟩
  refine index_loop _ (fun k (o : Array U32 31#usize) => ∀ u < 16 + k, Is o.val[u]! (ip (fun j => f (a.val + j)) u))
    _ _ _ _ (by simp) ?_ ?_ ?_
  · intro u hu
    have hu' : u < 16 := by simpa using hu
    have := hv.2 (a.val + u) (by omega)
    rw [h3, e2, ip, if_pos hu', List.getElem!_setSlice!_middle _ _ _ _ (by simp; scalar_tac), e1, Nat.sub_zero,
      List.getElem!_slice _ _ _ _ (by scalar_tac)]
    exact this
  · rintro u it it' o hu e ho
    have hu' : u.val < 15 := by simpa using hu
    simp only [check.extend_loop0.body, e, bind_tc_ok]
    refine spec_bind (extend_row ht hv ha u hu') fun s hs => spec_bind (Mldsa.reduce_spec s (by omega)) fun x hx => ?_
    step as ⟨p, hp⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, fun w hw => ?_⟩
    rw [ho', Mldsa.set_get o p x w (by scalar_tac)]
    split_ifs with c
    · refine ⟨hx ▸ Nat.mod_lt _ (by norm_num [q]), ?_⟩
      rw [hx, ZMod.natCast_mod, hs.2, ip, if_neg (by omega), c, hp, Nat.add_comm u.val 16]
    · exact ho w (by omega)
  · rintro it it' o e ho
    simp only [check.extend_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp, ho⟩
theorem extend_wide_spec [gyre.Ext] {t : Array Word16 15#usize} (ht : Table t) {v : Slice Word16} {m : ℕ} {V : ℕ → Engine.Ext Fq}
    (hv : Row v.val m V) (h0 : ∀ i, m ≤ i → V i = 0) {a u : Usize} {s : ℕ} (ha : a.val = 16 * s) (hs : s < 2 ^ 27) (hu : u.val < 31) :
    check.extend_wide t v a u ⦃ r => ExtIs r (at16 V (.of (u.val : Fq)) s) ⦄ := by
  unfold check.extend_wide check.extend_wide_loop
  have hl := hv.1
  have big := usize_big
  rw [at16, interpolate_nat]
  split
  · rename_i c
    have c' : u.val < 16 := by scalar_tac
    rw [if_pos c']
    step as ⟨i, hi⟩
    split
    · step as ⟨i2, hi2⟩
      exact row_slice hv (by omega) (by scalar_tac)
    · exact (spec_ok _).2 (zero_is.of_eq (h0 _ (by scalar_tac)).symm)
  · rename_i c
    have c' : 16 ≤ u.val := by scalar_tac
    rw [if_neg (by omega)]
    refine spec_bind (index_loop _ (fun k x => Acc x (∑ j ∈ range k, lw u.val j • V (j + 16 * s)) (k * 2 ^ 46))
      (fun x => Acc x (∑ j ∈ range 16, lw u.val j • V (j + 16 * s)) (16 * 2 ^ 46)) _ _ _ (by simp) (by simpa using acc_zero) ?_ ?_)
      fun x hx => acc_settle hx (by norm_num)
    · rintro j it it' x hj e hx
      have hj' : j.val < 16 := by simpa using hj
      simp only [check.extend_wide_loop.body, e, bind_tc_ok]
      step as ⟨i, hi⟩
      split
      · step as ⟨i2, hi2⟩
        refine spec_bind (table_read ht (u := u.val) (by omega) hu) fun row hrow => spec_bind (hrow j hj') fun w hw => ?_
        step as ⟨i4, hi4⟩
        exact spec_bind (row_slice hv (k := j.val + 16 * s) (by omega) (by scalar_tac)) fun y hy =>
          spec_bind (acc_gather hx hw hy (by omega)) fun x' hx' =>
          (spec_ok _).2 ⟨_, rfl, hx'.mono (sum_range_succ _ _).symm (by omega)⟩
      · refine (spec_ok _).2 ⟨_, rfl, hx.mono ?_ (by omega)⟩
        rw [sum_range_succ, h0 (j.val + 16 * s) (by scalar_tac), smul_zero, add_zero]
    · rintro it it' x e hx
      simp only [check.extend_wide_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩

theorem later_sums_spec [gyre.Ext] {x y : Slice Word16} {m : ℕ} {X Y : ℕ → Engine.Ext Fq} (hx : Row x.val m X) (hy : Row y.val m Y)
    (x0 : ∀ i, m ≤ i → X i = 0) (y0 : ∀ i, m ≤ i → Y i = 0) (hm : m < 2 ^ 30) :
    check.later_sums x y ⦃ r => Row r.val 30 fun u => hAt ((m + 15) / 16) X Y (u + 1) ⦄ := by
  unfold check.later_sums check.later_sums_loop0
  have hl := hx.1
  have big := usize_big
  refine spec_bind table_spec fun t ht => ?_
  step as ⟨n, hn⟩
  have en : n.val = (m + 15) / 16 := by simp [hn, hl]
  refine index_loop _ (fun k (o : Array Word16 30#usize) => Row o.val 30 fun u => hAt k X Y (u + 1)) _ _ _ _ (by simp)
    ((row_replicate zero_is 30).congr fun _ _ => (Finset.sum_range_zero _).symm) ?_ ?_
  · rintro s it it' o hs e ho
    simp only [check.later_sums_loop0.body, check.later_sums_loop0_loop0, e, bind_tc_ok]
    refine spec_bind (index_loop _ (fun k (o : Array Word16 30#usize) => Row o.val 30 fun u =>
        hAt (if u < k then s.val + 1 else s.val) X Y (u + 1))
      (fun o => Row o.val 30 fun u => hAt (s.val + 1) X Y (u + 1)) _ _ _ (by simp) (ho.congr fun _ _ => by simp) ?_ ?_)
      fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
    · rintro u it2 it2' o hu e2 ho
      have hu' : u.val < 30 := by simpa using hu
      simp only [check.later_sums_loop0_loop0.body, e2, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨w, hw⟩
      refine spec_bind (extend_wide_spec ht hx x0 hp (by omega) (by omega)) fun a ha => ?_
      step as ⟨p2, hp2⟩
      step as ⟨w2, hw2⟩
      refine spec_bind (extend_wide_spec ht hy y0 hp2 (by omega) (by omega)) fun b hb => spec_bind (times_spec ha hb) fun c hc =>
        spec_bind (row_array ho rfl hu') fun d hd => spec_bind (plus_spec hd hc) fun z hz => ?_
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho', Array.set_val_eq]
      refine ho.set (hz.of_eq ?_) fun j _ hj => by rw [if_congr (show j < u.val ↔ j < u.val + 1 by omega) rfl rfl]
      rw [if_neg (by omega), if_pos (by omega), hw, hw2, hAt, hAt, sum_range_succ]
    · rintro it2 it2' o e2 ho
      simp only [check.later_sums_loop0_loop0.body, e2, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ho.congr fun u hu => by rw [if_pos (by simpa using hu)]⟩
  · rintro it it' o e ho
    simp only [check.later_sums_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, en ▸ ho⟩

/-- Thirty unreduced sums, where sum `u` is at most `B u`. -/
def Accs (s : Array (Array U64 16#usize) 30#usize) (V : ℕ → Engine.Ext Fq) (B : ℕ → ℕ) : Prop := ∀ u < 30, Acc s.val[u]! (V u) (B u)
theorem gather_all [gyre.Ext] {o : Slice Word16} {m : ℕ} {C : ℕ → Engine.Ext Fq} (ho : Row o.val m C) {s : Usize} (hs : s.val < m)
    {x y : Array U32 31#usize} {f g : ℕ → Fq} (hx : Reads x.val 31 f) (hy : Reads y.val 31 g) {a V} {B : ℕ} (ha : Accs a V fun _ => B)
    (hB : B < 2 ^ 60) : check.first_sums_loop0_loop0 ⟨0#usize, 30#usize⟩ o a s x y ⦃ r =>
      Accs r (fun u => V u + (f (u + 1) * g (u + 1)) • C s.val) fun _ => B + 2 ^ 46 ⦄ := by
  unfold check.first_sums_loop0_loop0
  refine index_loop _ (fun k r => Accs r (fun u => if u < k then V u + (f (u + 1) * g (u + 1)) • C s.val else V u)
    fun u => if u < k then B + 2 ^ 46 else B) _ _ _ _ (by simp) (fun u hu => by simpa using ha u hu) ?_ ?_
  · rintro u it it' r hu e hr
    have hu' : u.val < 30 := by simpa using hu
    simp only [check.first_sums_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨b, back, hb, hback⟩
    step as ⟨i, hi⟩
    step as ⟨p, hp⟩
    step as ⟨i2, hi2⟩
    step as ⟨p2, hp2⟩
    have ip : Is p (f (u.val + 1)) := by
      rw [hp, ← getElem!_pos x.val i.val (by scalar_tac), hi]; exact hx.2 _ (by omega)
    have ip2 : Is p2 (g (u.val + 1)) := by
      rw [hp2, ← getElem!_pos y.val i2.val (by scalar_tac), hi2]; exact hy.2 _ (by omega)
    have ab : Acc b (V u.val) B := by
      have := hr u.val hu'
      rw [hb, ← getElem!_pos r.val u.val (by scalar_tac)]
      simpa using this
    refine spec_bind (mul_is ip ip2) fun z hz => spec_bind (row_slice ho rfl hs) fun c hc =>
      spec_bind (acc_gather ab hz hc hB) fun b' hb' => (spec_ok _).2 ⟨_, rfl, fun w hw => ?_⟩
    rw [hback, Mldsa.set_get r u b' w hu']
    by_cases c : w = u.val
    · subst c; simpa using hb'
    · have := hr w hw
      simp only [if_neg c, show w < u.val + 1 ↔ w < u.val by omega]
      exact this
  · rintro it it' r e hr
    simp only [check.first_sums_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun u hu => by simpa [hu] using hr u hu⟩
theorem reduce_all [gyre.Ext] {a V} {B : ℕ} (ha : Accs a V fun _ => B) (hB : B < 2 ^ 52) :
    check.first_sums_loop0_loop1 ⟨0#usize, 30#usize⟩ a ⦃ r => Accs r V fun _ => 2 ^ 46 ⦄ := by
  unfold check.first_sums_loop0_loop1
  refine index_loop _ (fun k r => Accs r V fun u => if u < k then 2 ^ 46 else B) _ _ _ _ (by simp)
    (fun u hu => by simpa using ha u hu) ?_ ?_
  · rintro u it it' r hu e hr
    have hu' : u.val < 30 := by simpa using hu
    simp only [check.first_sums_loop0_loop1.body, check.first_sums_loop0_loop1_loop0, e, bind_tc_ok]
    refine spec_bind (index_loop _ (fun k (r : Array (Array U64 16#usize) 30#usize) => ∀ w < 30, ∀ c : Fin 16,
        ((r.val[w]!).val[c.val]!).val ≤ (if w < u.val ∨ w = u.val ∧ c.val < k then 2 ^ 46 else B) ∧
        (((r.val[w]!).val[c.val]!).val : Fq) = V w c)
      (fun r => Accs r V fun w => if w < u.val + 1 then 2 ^ 46 else B) _ _ _ (by simp)
      (fun w hw c => by simpa using hr w hw c) ?_ ?_) fun r' hr' => (spec_ok _).2 ⟨_, rfl, hr'⟩
    · rintro i it2 it2' r hi e2 hr
      have hi' : i.val < 16 := by simpa using hi
      simp only [check.first_sums_loop0_loop1_loop0.body, e2, bind_tc_ok, lift]
      step as ⟨b, hb⟩
      step as ⟨x, hx⟩
      rw [← getElem!_pos r.val u.val (by scalar_tac)] at hb
      rw [← getElem!_pos b.val i.val (by scalar_tac), hb] at hx
      have h0 := hr u.val hu' ⟨i.val, hi'⟩
      rw [← hx, if_neg (by simp)] at h0
      refine spec_bind (Mldsa.reduce_spec x (by omega)) fun z hz => ?_
      step as ⟨b1, back, hb1, hback⟩
      step as ⟨b2, hb2⟩
      rw [← getElem!_pos r.val u.val (by scalar_tac)] at hb1
      refine ⟨_, rfl, fun w hw c => ?_⟩
      have hz' : z.val < q := hz ▸ Nat.mod_lt _ (by norm_num [q])
      have hq : q < 2 ^ 24 := by norm_num [q]
      rw [hback, Mldsa.set_get r u b2 w hu']
      by_cases c1 : w = u.val
      · rw [if_pos c1, hb2, Mldsa.set_get b1 i _ c.val hi', hb1]
        by_cases c2 : c.val = i.val
        · have ez : (UScalar.cast .U64 z).val = z.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
          rw [if_pos c2, if_pos (by omega), ez]
          exact ⟨by omega, by rw [hz, ZMod.natCast_mod, h0.2, c1]; congr 1; exact Fin.ext c2.symm⟩
        · have := hr w hw c
          rw [if_neg c2, ← c1, if_congr (show w < w ∨ w = w ∧ c.val < i.val + 1 ↔ w < u.val ∨ w = u.val ∧ c.val < i.val by omega) rfl rfl]
          exact this
      · rw [if_neg c1, if_congr (show w < u.val ∨ w = u.val ∧ c.val < i.val + 1 ↔ w < u.val ∨ w = u.val ∧ c.val < i.val by omega) rfl rfl]
        exact hr w hw c
    · rintro it2 it2' r e2 hr
      simp only [check.first_sums_loop0_loop1_loop0.body, e2, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, fun w hw c => ?_⟩
      have := hr w hw c
      have hc := c.isLt
      rwa [if_congr (show w < u.val ∨ w = u.val ∧ c.val < (16#usize).val ↔ w < u.val + 1 by simp; omega) rfl rfl] at this
  · rintro it it' r e hr
    simp only [check.first_sums_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun u hu => by simpa [hu] using hr u hu⟩
theorem first_sums_spec [gyre.Ext] {c : check.Claims} {o : Slice Word16} {m : ℕ} {C : ℕ → Engine.Ext Fq} {f g : ℕ → Fq}
    (ho : Row o.val m C) (hx : Has c.x.val (16 * m) f) (hy : Has c.y.val (16 * m) g) (hm : m < 2 ^ 27) :
    check.first_sums c o ⦃ r => Row r.val 30 fun u =>
      ∑ s ∈ range m, (ip (fun j => f (16 * s + j)) (u + 1) * ip (fun j => g (16 * s + j)) (u + 1)) • C s ⦄ := by
  unfold check.first_sums check.first_sums_loop0 check.first_sums_loop1
  have hl : (Slice.len o).val = m := ho.1
  have big := usize_big
  let V (k u : ℕ) := ∑ s ∈ range k, (ip (fun j => f (16 * s + j)) (u + 1) * ip (fun j => g (16 * s + j)) (u + 1)) • C s
  refine spec_bind table_spec fun t ht => ?_
  refine spec_bind (index_loop _ (fun k r => Accs r (V k) fun _ => (k % 32 + 1) * 2 ^ 46) (fun r => Accs r (V m) fun _ => 32 * 2 ^ 46)
    _ _ _ (by simp) ?_ ?_ ?_) fun a ha => ?_
  · intro u hu
    rw [getElem!_pos _ _ (by rw [Array.repeat_val, List.length_replicate]; simpa using hu)]
    simp only [Array.repeat_val, List.getElem_replicate]
    exact acc_zero.mono (by simp [V]) (Nat.zero_le _)
  · rintro s it it' r hs e hr
    simp only [check.first_sums_loop0.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    refine spec_bind (extend_spec ht (n := 16 * m) (f := f) (by simpa using hx.reads) (by omega)) fun x hx' => ?_
    step as ⟨p2, hp2⟩
    refine spec_bind (extend_spec ht (n := 16 * m) (f := g) (by simpa using hy.reads) (by omega)) fun y hy' =>
      spec_bind (gather_all ho (by omega) hx' hy' hr (by omega)) fun r1 hr1 => ?_
    have hr1' : Accs r1 (V (s.val + 1)) fun _ => (s.val % 32 + 1) * 2 ^ 46 + 2 ^ 46 := fun u hu =>
      (hr1 u hu).mono (by simp only [V, sum_range_succ, hp, hp2]) le_rfl
    step as ⟨k, hk⟩
    split
    · refine spec_bind (reduce_all hr1' (by omega)) fun r2 hr2 => (spec_ok _).2 ⟨_, rfl, fun u hu => (hr2 u hu).mono rfl (by beta_reduce; omega)⟩
    · rename_i c
      have : s.val % 32 ≠ 31 := fun h => c (UScalar.eq_of_val_eq (by rw [hk, h]; rfl))
      exact (spec_ok _).2 ⟨_, rfl, fun u hu => (hr1' u hu).mono rfl (by beta_reduce; omega)⟩
  · rintro it it' r e hr
    simp only [check.first_sums_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun u hu => (hr u hu).mono (by rw [hl]) (by beta_reduce; omega)⟩
  refine spec_bind (fill_loop _ (fun u x => ExtIs x (V m u)) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr =>
    spec_bind (wipe_array (fun _ => wipe_array (fun _ => (spec_ok _).2 trivial) _) _) fun _ _ =>
    (spec_ok _).2 ⟨by simp, fun u hu => hr.1 u (Nat.zero_le _) (by simpa using hu)⟩
  · intro u it it' x _ hu e _ _
    have hu' : u.val < 30 := by simpa using hu
    simp only [check.first_sums_loop1.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [← getElem!_pos a.val u.val (by scalar_tac)] at hb
    refine spec_bind (acc_settle (hb ▸ ha u.val hu') (by norm_num)) fun z hz => ?_
    step as ⟨y, hy⟩
    exact ⟨z, hz, by rw [hy]⟩
  · intro it it' x e
    simp [check.first_sums_loop1.body, e]
end Refine.Gyre
