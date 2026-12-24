import Refine.SeedEngineFirm.Proof.Sweep.TakeValues
import Refine.SeedEngineFirm.Proof.Sweep.TakeBits
/-! # take reads a row from the sums -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)

variable {ι : Type} {m len : ℕ} {e : small.Small} {I : Finset ι} {w w' : ι → Weights} {x : ι → ℕ → ℕ} {u : Units} {y : Weights}

theorem broad_part (n k a lanes d : Usize) (hk : k.val = m) (words part : zeroize.Zeroizing (alloc.vec.Vec U64)) (hl : words.val.val.length = m * n.val)
    (hp : part.val.val.length = m * lanes.val) (ha : a.val + (d.val * lanes.val + lanes.val) ≤ n.val) :
    Drawn.take_broad_loop1_loop0 ⟨0#usize, k⟩ n a words lanes part d ⦃ r => r.val.val.length = m * lanes.val ∧
      ∀ c < m, ∀ j < lanes.val, r.val.val[c * lanes.val + j]! = words.val.val[c * n.val + (a.val + (d.val * lanes.val + j))]! ⦄ := by
  have := part.val.property
  have := words.val.property
  unfold Drawn.take_broad_loop1_loop0
  refine index_loop _ (fun i (r : zeroize.Zeroizing (alloc.vec.Vec U64)) => r.val.val.length = m * lanes.val ∧
    ∀ c < i, ∀ j < lanes.val, r.val.val[c * lanes.val + j]! = words.val.val[c * n.val + (a.val + (d.val * lanes.val + j))]!) _ _ _ _ (by simp) ⟨hp, by simp⟩ ?_ ?_
  · rintro c it it' r hc nx ⟨lr, q⟩
    have := row_le (n := lanes.val) (hk ▸ hc)
    have := row_le (n := n.val) (hk ▸ hc)
    simp only [Drawn.take_broad_loop1_loop0.body, nx, bind_tc_ok, z_read, z_lend]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e3 : i2.val * lanes.val = c.val * lanes.val + lanes.val := by rw [e2]; ring
    step as ⟨i3, e3'⟩
    refine spec_bind (range_vec_mut _ i1 i3 (by omega) (by omega)) fun ⟨s, back⟩ ⟨ls, hb⟩ => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    refine part_vec _ i7 lanes (by omega) fun s2 h2 l2 => spec_bind (Polys.copy_spec _ s s2 (by omega)) fun s3 h3 =>
      (spec_ok _).2 ⟨_, rfl, by simp [hb, lr], fun b hb' j hj => ?_⟩
    dsimp only
    rw [hb, h3, get_put _ _ (by omega), l2, e1]
    by_cases g : b = c.val
    · subst b; rw [if_pos (by omega), h2, get_part _ _ (by omega)]; congr 1; omega
    · rw [if_neg fun h => g ((Gr.in_plane (c := c.val) (a := 0) (len := lanes.val) hj (by omega)).1 (by omega)).1]; exact q b (by omega) j hj
  · rintro it it' r nx h
    simp only [Drawn.take_broad_loop1_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
theorem broad_parts (he : IsSmall e m) (n a lanes parts : Usize) (h8 : parts.val ≤ m) (words part : zeroize.Zeroizing (alloc.vec.Vec U64))
    (hl : words.val.val.length = m * n.val) (hp : part.val.val.length = m * lanes.val) (ha : a.val + parts.val * lanes.val ≤ n.val)
    (cols : Array (Array U64 8#usize) 8#usize) {g : Lam 32} (hc : ∀ d < m, Gr.el m (zetaL m 32) cols.val[d]!.val = g * zetaL m 32 ^ d)
    (out : alloc.vec.Vec U64) (ho : out.val = List.replicate (m * lanes.val) 0#u64) :
    Drawn.take_broad_loop1 ⟨0#usize, parts⟩ n e.m e.low a words cols lanes out part ⦃ r => r.val.length = m * lanes.val ∧ ∀ j < lanes.val,
      Gr.pt m lanes.val (zetaL m 32) r.val j =
        g * ∑ d ∈ range parts.val, Gr.pt m n.val (zetaL m 32) words.val.val (a.val + (d * lanes.val + j)) * zetaL m 32 ^ d ⦄ := by
  have m8 := he.1.bounds.2.1
  unfold Drawn.take_broad_loop1
  refine index_loop _ (fun i (s : alloc.vec.Vec U64 × zeroize.Zeroizing (alloc.vec.Vec U64)) => s.2.val.val.length = m * lanes.val ∧
    s.1.val.length = m * lanes.val ∧ ∀ j < lanes.val, Gr.pt m lanes.val (zetaL m 32) s.1.val j =
      g * ∑ d ∈ range i, Gr.pt m n.val (zetaL m 32) words.val.val (a.val + (d * lanes.val + j)) * zetaL m 32 ^ d) _ _ _ _ (by simp)
    ⟨hp, by simp [ho], fun j _ => by simp only [Gr.pt, ho, zero_rep (z := 0#u64) rfl]; simp⟩ ?_ ?_
  · rintro d it it' ⟨r, pt⟩ hd nx ⟨lp, lr, q⟩
    dsimp only at lr lp q
    have := row_le (n := lanes.val) hd
    simp only [Drawn.take_broad_loop1.body, nx, bind_tc_ok, z_read]
    refine spec_bind (broad_part n e.m a lanes d he.2.1 words pt hl lp (by omega)) fun pt' ⟨l1, g1⟩ => spec_bind (Polys.lend_vec _) fun ⟨s, back⟩ ⟨g2, b2⟩ =>
      spec_bind (Residue.at_spec cols d (by simp; omega)) fun col hcol => spec_bind (Gr.add_scaled_spec (root_zeta he.1 (n := 32) (by omega) (by omega)) he
        lanes.val s _ col 32#usize (fun _ => two_pow_L le_rfl) (by rw [g2, lr]) (by simpa using l1)) fun s2 ⟨l3, g3⟩ =>
      (spec_ok _).2 ⟨_, rfl, l1, by simp [b2, l3], fun j hj => ?_⟩
    dsimp only
    rw [b2, g3 j hj, g2, q j hj, sum_range_succ, mul_add, hcol, hc d (by omega), deref_val, mul_assoc, mul_comm (_ ^ _)]
    congr 3
    exact sum_congr rfl fun c hc => by rw [g1 c (mem_range.1 hc) j hj]
  · rintro it it' ⟨r, pt⟩ nx ⟨_, h⟩
    simp only [Drawn.take_broad_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem cut_points (s : Slice U64) : lifts.cut s 32#usize ⦃ r => r.val.length = s.val.length ∧ Under 32 r.val ∧
    ∀ n j, Gr.pt m n (zetaL m 32) r.val j = Gr.pt m n (zetaL m 32) s.val j ⦄ := by
  refine spec_mono (Gr.cut_spec s 32#usize (by simp)) fun r hr => ⟨by simpa using congrArg List.length hr, fun v hv => ?_, fun n j => ?_⟩
  · have : v.val ∈ nats r.val := List.mem_map_of_mem hv
    obtain ⟨a, -, ha⟩ := List.mem_map.1 (hr ▸ this)
    rw [← ha]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · refine sum_congr rfl fun c _ => congrArg (· * _) ?_
    rw [← Gr.nats_at, ← Gr.nats_at, hr, ← cast_mod_pow (two_pow_L (n := 32) le_rfl) (nats s.val)[_]!]
    congr 1
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases (nats s.val)[c * n + j]? <;> rfl

theorem take_numbers (W : Words64) (he : IsSmall e m) (hu : IsUnits m u y) (hw : ∀ r, (w' r).l 32 = y.l 32 * (w r).l 32) (D : Drawn) {ring : Ring}
    (hc : unitClass ring = 3) (count a : Usize) (wide : Bool) (hD : D.len.val = len) (h : Cells m m 3 len (wordsAt D 0).val (valuesAt D 0).val I w x)
    (hl : len < 2 ^ 48) (ha : a.val + rowUnits m ring count.val wide ≤ len) (hL : ∀ n, ring = .L n → wide = false) :
    Drawn.take_broad D e (ring, count, wide) a (some u) ⦃ d => IsVec m m (widened ring) count.val d
      (combine (widened ring) count.val I w' fun r => rowOf m ring count.val wide fun t => x r (a.val + t)) ⦄ := by
  have := umax W
  obtain ⟨m2, m8, -⟩ := he.1.bounds
  have em := he.2.1
  have hn : count.val < 2 ^ 48 := by
    have : 1 * count.val ≤ m * count.val := Nat.mul_le_mul_right _ (by omega)
    cases ring <;> simp only [unitClass, Nat.reduceEqDiff] at hc <;> simp only [rowUnits] at ha <;> [split at ha; skip] <;> omega
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  obtain ⟨h1, -, h2⟩ := h
  unfold Drawn.take_broad
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (words_at D _ (by rw [flag_val]; exact Nat.zero_lt_two)) fun words hwd => spec_bind (row_spec W he ring count wide hn) fun n en =>
    spec_bind (class_spec ring) fun ⟨c, _⟩ ⟨ec, _⟩ => ?_
  rw [flag_val] at hwd
  replace hwd : words.val = wordsAt D 0 := hwd
  rw [← hwd] at h1 h2
  have : (if wide = true then ok (e, e.m) else ok (e, 1#usize) : Result (small.Small × Usize)) ⦃ p => p.1 = e ∧ p.2.val = if wide then m else 1 ⦄ := by
    cases wide <;> simp [em]
  rw [uncurry_apply_pair, if_neg (by scalar_tac)]
  refine spec_bind this ?_
  rintro ⟨_, parts⟩ ⟨rfl, ep⟩
  dsimp only at ep
  have p1 : 1 ≤ parts.val ∧ parts.val ≤ m := by split at ep <;> omega
  refine spec_bind (Gr.columns_spec (root_zeta he.1 (n := 32) (by omega) (by omega)) he u4) fun cols ⟨_, hcols, _⟩ => ?_
  step as ⟨lanes, el⟩
  have : parts.val * lanes.val ≤ n.val := el ▸ Nat.mul_div_le ..
  have : lanes.val ≤ n.val := el ▸ Nat.div_le_self ..
  have : m * lanes.val ≤ 8 * lanes.val := Nat.mul_le_mul_right _ m8
  step as ⟨i2, e2⟩
  refine spec_bind (fromElem_spec _ _ rfl i2) fun out ho => ?_
  step as ⟨i3, e3⟩
  refine spec_bind (fromElem_spec _ _ rfl i3) fun v hv => ?_
  rw [z_new, bind_tc_ok]
  refine spec_bind (broad_parts he D.len a lanes parts p1.2 words ⟨v⟩ (hD ▸ h1) (by simp [hv, e3, em]) (by omega) cols hcols out (by rw [ho, e2, em]))
    fun out1 ⟨l1, g1⟩ => ?_
  obtain ⟨⟨s, back⟩, es, gs, gb⟩ := spec_imp_exists (Polys.lend_vec out1)
  rw [lift, ok.injEq] at es
  rw [es, uncurry_apply_pair]
  refine spec_bind (cut_points (m := m) s) fun s1 ⟨l2, u2, g2⟩ => ?_
  have pts : ∀ j < lanes.val, Gr.pt m lanes.val (zetaL m 32) (back s1).val j =
      ∑ r ∈ I, (w' r).l 32 * along (zetaL m 32) parts.val fun d => x r (a.val + (d * lanes.val + j)) := fun j hj => by
    rw [gb, g2, gs, g1 j hj, ← elZ_eq, hu.2.2.2.1.2 32 (by omega) (by omega), hD, sum_congr rfl fun d hd => by
      rw [h2 _ (by have := row_le (n := lanes.val) (mem_range.1 hd); omega)]]
    simp only [along, hw, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  have lb : (back s1).val.length = m * lanes.val := by rw [gb, l2, gs, l1]
  cases ring <;> simp only [unitClass, Nat.reduceEqDiff] at hc <;> simp only [rowUnits] at en
  · have lc : lanes.val = count.val := by rw [el, en, ep]; split <;> simp [show m ≠ 0 by omega]
    rw [widened, comb_z]
    refine (spec_ok _).2 ((isVec_z _ _).2 ⟨lc ▸ lb, gb _ ▸ u2, fun j hj => ?_⟩)
    rw [← lc] at hj ⊢
    rw [pts j hj, ep]
    cases wide <;> simp [along]
  · obtain rfl := hL _ rfl
    have lc : lanes.val = count.val * 256 := by rw [el, en, ep]; simp [mul_comm]
    rw [widened, comb_l]
    refine spec_mono (packed_spec W he count _ le_rfl (lc ▸ lb)) fun d hd => IsVec.other (m := m) (planes := 1) ?_ (by simp) m m
    rw [map_range_congr fun l hl' => ?_]
    · exact hd
    symm
    rw [sum_congr rfl fun c hc => by rw [pointsZ_eq, getD_range _ (by have := mem_range.1 hc; omega), ← lc, pts _ (by have := mem_range.1 hc; omega)]]
    simp only [along, ep, mul_sum, Bool.false_eq_true, if_false, sum_range_one]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun c _ => by simp; ring

theorem take_large (W : Words64) (he : IsSmall e m) (hu : IsUnits m u y) (hw : ∀ r, (w' r).g = y.g * (w r).g) (D : Drawn) {ring : Ring}
    (hc : unitClass ring = 4) (count a : Usize) (wide : Bool) (h : Cells m m 4 len (wordsAt D 0).val (valuesAt D 0).val I w x)
    (hl : len < 2 ^ 48) (ha : a.val + rowUnits m ring count.val wide ≤ len) :
    Drawn.take_broad D e (ring, count, wide) a (some u) ⦃ d => IsVec m m ring count.val d
      (combine ring count.val I w' fun r => rowOf m ring count.val wide fun t => x r (a.val + t)) ⦄ := by
  have hn : count.val < 2 ^ 48 := by
    cases ring <;> simp only [unitClass, Nat.reduceEqDiff] at hc <;> simp only [rowUnits] at ha <;> omega
  unfold Drawn.take_broad
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (words_at D _ (by rw [flag_val]; exact Nat.zero_lt_two)) fun words hwd => spec_bind (row_spec W he ring count wide hn) fun n en =>
    spec_bind (class_spec ring) fun ⟨c, _⟩ ⟨ec, _⟩ => ?_
  rw [flag_val] at hwd
  replace hwd : words.val = wordsAt D 0 := hwd
  rw [uncurry_apply_pair, if_pos (by scalar_tac), z_read, bind_tc_ok, hwd]
  refine cut_out _ (fun _ => rfl) _ a n (by rw [h.1]; omega) fun out lo go => spec_bind (scale_g hu n out lo fun j hj => go j hj ▸ h.2 _ (by omega))
    fun out1 ⟨l1, g1⟩ => typed_g hc out1 wide (l1.trans en) fun j hj => scaled_sum hw _ ▸ g1 j (l1 ▸ hj)

theorem units_narrow (ring : Ring) (count : ℕ) (wide : Bool) (h : unitClass ring = 1 ∨ unitClass ring = 2) :
    rowUnits m ring count false ≤ rowUnits m ring count wide ∧ count ≤ rowUnits m ring count false := by
  cases ring <;> cases wide <;> simp [unitClass, rowUnits] at h ⊢ <;> omega
theorem take_low (W : Words64) (he : IsSmall e m) (D : Drawn) {ring : Ring} (hs : Served ring) (hc : unitClass ring < 3) (count a : Usize) (wide : Bool)
    (o : Option Units) (hu : IsUnits m (o.getD Units.ONE) y) (hw : ∀ r, (w' r).k = y.k * (w r).k ∧ (w' r).q = y.q * (w r).q ∧ (w' r).s = y.s * (w r).s)
    {p : ℕ} (hp : p = if o.isNone then 1 else m) (hD : D.len.val = len)
    (h : Cells m p (unitClass ring) len (wordsAt D o.isNone.toNat).val (valuesAt D o.isNone.toNat).val I w x) (hl : len < 2 ^ 48) (h0 : 0 < count.val)
    (ha : a.val + rowUnits m ring count.val wide ≤ len) (hb : ring = .Bit → if wide then o.isNone = false else y.k = 1) :
    Drawn.take D e (ring, count, wide) a o ⦃ d => IsVec m p ring count.val d
      (combine ring count.val I w' fun r => rowOf m ring count.val wide fun t => x r (a.val + t)) ⦄ := by
  have := umax W
  obtain ⟨m2, m8, -⟩ := he.1.bounds
  have em := he.2.1
  have p1 : 1 ≤ p ∧ p ≤ m := by split at hp <;> omega
  unfold Drawn.take
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (class_spec ring) fun ⟨c, _⟩ ⟨ec, _⟩ => ?_
  rw [uncurry_apply_pair, if_neg (by scalar_tac)]
  have ep : (UScalar.cast_fromBool .Usize (core.option.Option.is_none o)).val = o.isNone.toNat := flag_val _
  have eu : core.option.Option.unwrap_or o Units.ONE = o.getD Units.ONE := by cases o <;> rfl
  rw [eu]
  generalize UScalar.cast_fromBool .Usize (core.option.Option.is_none o) = plain at *
  generalize o.getD Units.ONE = u at *
  have p2 : plain.val < 2 := by rw [ep]; cases o.isNone <;> simp
  refine spec_bind (class_spec ring) fun ⟨kind, _⟩ ⟨ek, _⟩ => spec_bind (words_at D _ p2) fun words hwd => ?_
  have : (if plain = 1#usize then ok (e, 1#usize) else ok (e, e.m) : Result (small.Small × Usize)) ⦃ z => z.1 = e ∧ z.2.val = p ⦄ := by
    cases g : o.isNone <;> rw [g] at ep hp
    · rw [if_neg (by scalar_tac)]; simp [hp, em]
    · rw [if_pos (by scalar_tac)]; simp [hp]
  refine spec_bind this ?_
  rintro ⟨_, k⟩ ⟨rfl, ek'⟩
  dsimp only at ek' ek
  step as ⟨wd, ew⟩
  replace ew : wd.val = (count.val + 63) / 64 := ew
  rw [← ep, ← hwd] at h
  by_cases c0 : 0 < unitClass ring
  · obtain ⟨n1, n2⟩ := units_narrow (m := m) ring count.val wide (by omega)
    rw [if_pos (by scalar_tac)]
    refine spec_bind (values_at D _ p2) fun z hz => ?_
    rw [z_read, bind_tc_ok]
    rw [← hz] at h
    refine spec_bind (row_spec W he ring count false (by omega)) fun n en => ?_
    by_cases c1 : unitClass ring = 1
    · rw [c1] at h
      exact cut_out _ (fun _ => rfl) _ a n (by rw [h.1]; omega) fun out lo go => spec_bind (scale_q hu kind (by scalar_tac) out
        fun j hj => go j (lo ▸ hj) ▸ h.2 (a.val + j) (by omega)) fun out1 ⟨l1, g1⟩ => typed_q c1 out1 wide (by omega) fun j hj => scaled_sum (hw · |>.2.1) _ ▸ g1 j (l1 ▸ hj)
    · have c2 : unitClass ring = 2 := by omega
      obtain rfl : kind = 2#usize := by scalar_tac
      rw [c2] at h
      exact cut_out _ (fun _ => rfl) _ a n (by rw [h.1]; omega) fun out lo go => spec_bind (scale_s hu out
        fun j hj => go j (lo ▸ hj) ▸ h.2 (a.val + j) (by omega)) fun out1 ⟨l1, g1⟩ => typed_s c2 out1 wide (by omega) fun j hj => scaled_sum (hw · |>.2.2) _ ▸ g1 j (l1 ▸ hj)
  rw [if_neg (by scalar_tac), ringEq_eq, bind_tc_ok]
  rw [show unitClass ring = 0 by omega] at h
  obtain ⟨h1, h2⟩ := h
  rw [← hD, ← ek'] at h1 h2
  by_cases cK : ring = .K
  · subst cK
    simp only [rowUnits] at ha
    rw [if_pos (by simp), comb_k]
    refine spec_bind (powers_spec _ he) fun z hz => spec_bind (take_k W he hu count D.len a k words (by omega) (by omega) h1 (by omega) (by omega) hz)
      fun out ho => (spec_ok _).2 ⟨rfl, by simpa [elsK] using congrArg List.length ho, ho.trans (map_range_congr fun l hl' => ?_)⟩
    rw [sum_congr rfl fun b hb => by rw [h2 _ (by have := mem_range.1 hb; omega)]]
    simp only [bitOf_shift, (hw _).1, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun b _ => by ring
  obtain rfl : ring = .Bit := by cases ring <;> simp_all [unitClass, Served]
  rw [if_neg (by simp), comb_bit]
  simp only [rowUnits] at ha
  have : k.val * wd.val ≤ 8 * wd.val := Nat.mul_le_mul_right _ (by omega)
  have : 2 * ((count.val + 7) / 8) ≤ m * ((count.val + 7) / 8) := Nat.mul_le_mul_right _ m2
  have : count.val < 2 ^ 56 := by split at ha <;> omega
  step as ⟨i1, e1⟩
  refine spec_bind (fromElem_spec _ _ rfl i1) fun out ho => ?_
  step as ⟨i2, e2⟩
  refine spec_bind (fromElem_spec _ _ rfl i2) fun v hv => ?_
  rw [z_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => r.val.length = p * wd.val ∧ ∀ l < count.val, pt m p wd.val r.val l = ∑ r ∈ I, (w' r).k *
    if wide then ∑ b ∈ range m, bitOf (fun t => x r (a.val + t)) (8 * b * ((count.val + 7) / 8) + l) * zeta m ^ b else bitOf (fun t => x r (a.val + t)) l)
    ?_ fun out1 ⟨l1, g1⟩ => ?_
  · have hb := hb rfl
    cases wide
    · refine spec_mono (take_narrow count D.len a k wd words h1 (by simp at ha; omega) out (by simp [ho, e1]) _) fun r ⟨l1, g1⟩ => ⟨ek' ▸ l1, fun l hl' => ?_⟩
      simp only [Bool.false_eq_true, if_false] at hb ha ⊢
      simp only [bitOf_shift, (hw _).1, hb, one_mul]
      rw [← h2 _ (by omega), ← ek']
      refine sum_congr rfl fun c hc => ?_
      rw [bit_at, g1 c (mem_range.1 hc) _ (by omega), ← add_assoc, ← mul_add, bit_at]
    · simp only [if_true] at hb ha ⊢
      obtain rfl : p = m := by simp [hp, hb]
      rw [ek'] at h1 h2
      refine spec_mono (take_wide W he hu count D.len a k wd ek' ew words h1 (by omega) (by omega) out (by rw [ho, e1, ek']) ⟨v⟩ (by simp [hv, e2, ek']))
        fun r ⟨l1, g1⟩ => ⟨l1, fun l hl' => ?_⟩
      rw [g1 l hl', sum_congr rfl fun b hb => by
        rw [h2 _ (by have := row_le (n := (count.val + 7) / 8) (mem_range.1 hb); rw [mul_assoc]; omega)]]
      simp only [bitOf_shift, (hw _).1, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_congr rfl fun b _ => by ring
  obtain ⟨⟨s, back⟩, es, gs, gb⟩ := spec_imp_exists (Polys.lend_vec out1)
  rw [lift, ok.injEq] at es
  rw [es, uncurry_apply_pair]
  refine spec_bind (clear_spec (p := p) count h0 s (by rw [gs, l1, ew])) fun s1 ⟨l2, g2⟩ => (spec_ok _).2 ⟨rfl, by rw [gb, l2, gs, l1, ew],
    fun c hc i hi hi' => by rw [gb, g2 c hc i hi', decide_eq_false (by omega), Bool.false_and], map_range_congr fun l hl' => ?_⟩
  rw [← g1 l hl', ew]
  exact sum_congr rfl fun c hc => by rw [gb, g2 c (mem_range.1 hc) l (by omega), decide_eq_true hl', Bool.true_and, gs]

theorem take_broad_eq (D : Drawn) {ring : Ring} (h : 2 < unitClass ring) (count a : Usize) (wide : Bool) (o : Option Units) :
    Drawn.take D e (ring, count, wide) a o = Drawn.take_broad D e (ring, count, wide) a o := by
  cases ring <;> simp [unitClass] at h <;> simp [Drawn.take, firm.sweep.class]
theorem takesRows : TakesRows := by
  intro W e m he ι I w x len own D ring count a wide hs h hl h0 ha hL
  refine ⟨fun u y hu hb => ?_, fun ho hc hw => ?_⟩
  · have h1 := (sum_iff D 0 fun _ => rfl).1 h.2.1
    by_cases c : unitClass ring < 3
    · rw [show widened ring = ring by cases ring <;> simp [unitClass, widened] at c ⊢]
      exact take_low W he D hs c count a wide (some u) hu (fun _ => ⟨rfl, rfl, rfl⟩) rfl h.1 h1 hl h0 ha fun e => by cases wide <;> simp [hb e]
    rw [take_broad_eq D (by omega)]
    by_cases c3 : unitClass ring = 3
    · exact take_numbers W he hu (fun _ => rfl) D c3 count a wide h.1 (c3 ▸ h1) hl ha hL
    · have c4 : unitClass ring = 4 := by cases ring <;> simp_all [unitClass]
      rw [show widened ring = ring by cases ring <;> simp [unitClass, widened] at c4 ⊢]
      exact take_large W he hu (fun _ => rfl) D c4 count a wide (c4 ▸ h1) hl ha
  · exact take_low W he D hs hc count a wide none (one_spec he.1) (fun _ => ⟨(one_mul _).symm, (one_mul _).symm, (one_mul _).symm⟩) rfl h.1
      ((sum_iff D 1 (by omega)).1 (h.2.2 ho)) hl h0 ha fun _ => by subst hw; rfl

end Refine.SeedEngineFirm.Proof.Pass
