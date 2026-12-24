import Refine.MoulinUnaided.Proof.Engine.Lane
import Refine.MoulinUnaided.Proof.Engine.Loops
import Refine.MoulinUnaided.Proof.Program.Cells
/-! # src/crs.rs: the expansion of a matrix of uniform elements -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii word)
open moulin_mpc.ring.prime (Modulus)
open moulin_core (Xof)
variable [X : Ext] {H : Calls} (hH : Serves H) {v : Str} {s : String} (hv : bytes v.val = ascii s)
/-- The stream of the element at row a and column b, for prime number g. -/
def source (H : Calls) (s : String) (seed : Option Bytes) (a b g : ℕ) : Stream :=
  H.g (purpose "crs") ([ascii s] ++ seed.toList ++ [Wire.le 2 a, Wire.le 2 b, Wire.le 2 g])
/-- The rows after the first t elements, prime by prime. -/
def expandedTo (m : Modulus) (c d : ℕ) (src : ℕ → Stream) (t g i : ℕ) : ℤ := if c * g + i / d < t then
  lane (first m + g) d (src (c * g + i / d)) (i % d) else 0
include hH hv
theorem crs_stream (seed) {a b g : Usize} (ha : a.val < 2 ^ 16) (hb : b.val < 2 ^ 16) (hg : g.val < 2 ^ 16) :
    crs.stream v seed a b g = ok (moulin_core.hash.opened 136#usize (source H s (seed.map (bytes ·.val)) a b g)) := by
  have one : (1#usize <<< 16#i32) ⦃ (x : Usize) => x.val = 2 ^ 16 ⦄ := by
    have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    refine spec_mono (Usize.ShiftLeft_IScalar_spec _ _ (by decide) (by show (16 : ℤ) < _; omega)) fun x hx => ?_
    rw [hx.1]; exact Nat.mod_eq_of_lt (by show 65536 < _; scalar_tac)
  obtain ⟨x, e, hx⟩ := spec_imp_exists one
  have lab : bytes labels.CRS.val = purpose "crs" := by unfold labels.CRS; rw [toStr_bytes _ (by decide)]; decide
  have num {y : Usize} (hy : y.val < 2 ^ 16) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 y)).val = Wire.le 2 y.val := by
    rw [u16_to_le, Wire.le_eq, show (UScalar.cast .U16 y).val = y.val by scalar_tac]
  unfold crs.stream
  cases seed <;>
  · simp only [e, massert, show a < x from ha.trans_eq hx.symm, show b < x from hb.trans_eq hx.symm, if_true, bind_tc_ok, Std.lift,
      core.str.Str.as_bytes]
    refine (bind_tc_ok _ _).trans ?_
    rw [Wire.answers.g_eq, lab, (show H = Wire.calls from hH)]
    refine congrArg (fun l => ok (moulin_core.hash.opened 136#usize (Wire.calls.g (purpose "crs") l))) ?_
    simp only [parts, Array.val_to_slice, Array.make_val, ← hv, ← num ha, ← num hb, ← num hg]
    simp only [Option.map, Option.toList, List.cons_append, List.nil_append, List.append_nil, ← Array.val_to_slice]
    exact List.map_cons.trans (congrArg _ (by simp))
omit hH hv in
/-- The prime of lane l of group γ, or 4. -/
def laneOf (m : Modulus) (c γ l : ℕ) : ℕ := if (4 * γ + l) / c < count m then first m + (4 * γ + l) / c else 4
theorem lanes_spec (m : Modulus) (seed) (a C c γ : Usize) {R : ℕ} (hR : a.val + R ≤ 2 ^ 16) (hC : 0 < C.val) (few : C.val ≤ 192) (hc : c.val = R * C.val)
    (cpos : 0 < c.val) (hγ' : 4 * γ.val + 3 < 4096) (ps : Std.Array Usize 4#usize) :
    crs.expand_loop0_loop0 ⟨0#usize, 4#usize⟩ m v seed a C c γ (alloc.vec.Vec.new _) ps ⦃ y =>
      y.1.val = (List.range 4).map (fun l => moulin_core.hash.opened 136#usize (source H s (seed.map (bytes ·.val))
        (a + (4 * γ + l) % c / C) ((4 * γ + l) % c % C) (first m + (4 * γ + l) / c))) ∧ ∀ l < 4, (y.2.val[l]!).val = laneOf m c γ l ⦄ := by
  have big := usize_big; have le := end_le m
  unfold crs.expand_loop0_loop0
  let I (k : ℕ) (y : alloc.vec.Vec moulin_core.hash.Stream × Std.Array Usize 4#usize) : Prop :=
    y.1.val = (List.range k).map (fun l => moulin_core.hash.opened 136#usize (source H s (seed.map (bytes ·.val))
      (a + (4 * γ + l) % c / C) ((4 * γ + l) % c % C) (first m + (4 * γ + l) / c))) ∧ ∀ l < k, (y.2.val[l]!).val = laneOf m c γ l
  refine index_loop _ I (I 4) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro l jt jt' ⟨ss, ps⟩ hl e' ⟨h1, h2⟩
    replace hl : l.val < 4 := hl
    dsimp only at h1 h2
    have q1 : (4 * γ.val + l.val) / c.val ≤ 4 * γ.val + l.val := Nat.div_le_self _ _
    have q2 : (4 * γ.val + l.val) % c.val < R * C.val := hc ▸ Nat.mod_lt _ cpos
    have q3 : (4 * γ.val + l.val) % c.val / C.val < R := Nat.div_lt_of_lt_mul (Nat.mul_comm R _ ▸ q2)
    have q4 : (4 * γ.val + l.val) % c.val % C.val < C.val := Nat.mod_lt _ hC
    simp only [crs.expand_loop0_loop0.body, e', bind_tc_ok]
    refine spec_bind (first_spec m) fun f0 e0 => spec_bind (Usize.mul_spec (by scalar_tac)) fun i1 e1 =>
      spec_bind (Usize.add_spec (by scalar_tac)) fun i2 e2 => spec_bind (Usize.div_spec _ cpos.ne') fun i3 e3 => ?_
    replace e2 : i2.val = 4 * γ.val + l.val := by scalar_tac
    replace e3 : i3.val = (4 * γ.val + l.val) / c.val := by rw [← e2]; simpa using e3
    refine spec_bind (Usize.add_spec (by omega)) fun p ep => spec_bind (Usize.mul_spec (by scalar_tac)) fun i4 e4 =>
      spec_bind (Usize.add_spec (by scalar_tac)) fun i5 e5 => spec_bind (Usize.rem_spec _ cpos.ne') fun t et => ?_
    replace e5 : i5.val = 4 * γ.val + l.val := by scalar_tac
    replace et : t.val = (4 * γ.val + l.val) % c.val := by rw [← e5]; simpa using et
    replace ep : p.val = first m + (4 * γ.val + l.val) / c.val := by rw [← e0, ← e3]; simpa using ep
    refine spec_bind (Usize.div_spec _ hC.ne') fun i6 e6 => ?_
    replace e6 : i6.val = (4 * γ.val + l.val) % c.val / C.val := by rw [← et]; simpa using e6
    refine spec_bind (Usize.add_spec (by omega)) fun i7 e7 => spec_bind (Usize.rem_spec _ hC.ne') fun i8 e8 => ?_
    replace e7 : i7.val = a.val + (4 * γ.val + l.val) % c.val / C.val := by rw [← e6]; simpa using e7
    replace e8 : i8.val = (4 * γ.val + l.val) % c.val % C.val := by rw [← et]; simpa using e8
    rw [crs_stream hH hv seed (by omega) (by omega) (by omega), bind_tc_ok, e7, e8, ep]
    refine spec_bind (push_val _ _ (by simp [h1]; omega)) fun ss' es => spec_bind (end_spec m) fun en een => ?_
    refine spec_bind (show _ ⦃ (x : Usize) => x.val = laneOf m c γ l ⦄ from ?_) fun x hx => ?_
    · by_cases z : p < en
      · rw [if_pos z]; exact spec.ret (by rw [laneOf]; rw [if_pos (by scalar_tac), ep])
      · rw [if_neg z]; exact spec.ret (by rw [laneOf]; rw [if_neg (by scalar_tac)]; rfl)
    step as ⟨ps', eps⟩
    refine ⟨_, rfl, by rw [es, h1, List.range_succ, List.map_append]; rfl, fun j hj => ?_⟩
    rw [eps, Array.set_val_eq, Prog.get_set]
    split_ifs with z
    · rw [← z.1, hx]
    · exact h2 j (by have := ps.property; simp at this z; omega)
  · rintro jt jt' ⟨ss, ps⟩ e' hy
    simp only [crs.expand_loop0_loop0.body, e', bind_tc_ok]
    exact spec.ret ⟨_, rfl, hy⟩
omit hH hv in
theorem copy_spec {m : Modulus} {d c γ : Usize} {N : ℕ} {src : ℕ → Stream} (hd : 0 < d.val ∧ d.val ≤ 16384) (cpos : 0 < c.val)
    (eN : N = d.val * c.val) (small : N ≤ 16384 * 192) (hγ' : 4 * γ.val + 3 < 4096) {ps : Std.Array Usize 4#usize}
    (h2 : ∀ l < 4, (ps.val[l]!).val = laneOf m c γ l) {o : alloc.vec.Vec U64} (lo : o.val.length = 4 * d.val)
    (ho : ∀ k < 4, (ps.val[k]!).val < 4 → ∀ j < d.val, ((o.val[d.val * k + j]!).val : ℤ) =
      lane ps.val[k]! d (src (4 * γ + k)) j) {r} (h : RowsAre r m N (expandedTo m c d src (4 * γ))) :
    crs.expand_loop0_loop1 ⟨0#usize, 4#usize⟩ d c r γ ps o ⦃ r => RowsAre r m N (expandedTo m c d src (4 * (γ + 1))) ⦄ := by
  have big := usize_big; have le := end_le m
  have low {i : ℕ} (h : i < N) : i / d.val < c.val := Nat.div_lt_of_lt_mul (eN ▸ h)
  unfold crs.expand_loop0_loop1
  refine index_loop _ (fun l r => RowsAre r m N (expandedTo m c d src (4 * γ + l))) _ _ _ _ (by simp) h ?_ ?_
  · intro l jt jt' r hl e' hr
    replace hl : l.val < 4 := hl
    have hp := h2 l hl
    generalize ht : 4 * γ.val + l.val = t at hr
    have dm := Nat.div_add_mod t c.val
    have lt : t % c.val < c.val := Nat.mod_lt _ cpos
    simp only [crs.expand_loop0_loop1.body, e', bind_tc_ok]
    step as ⟨p, ep⟩
    rw [← getElem!_pos ps.val _ (by simpa using hl)] at ep
    by_cases z : t / c.val < count m
    swap
    · rw [if_neg (by rw [laneOf, ht, if_neg z] at hp; scalar_tac)]
      refine spec.ret ⟨r, rfl, hr.1, hr.2, hr.3, fun g hg i hi => (hr.4 g hg i hi).trans (if_congr ?_ rfl rfl)⟩
      have := low hi
      have : c.val * (g + 1) ≤ c.val * (t / c.val) := Nat.mul_le_mul_left _ (by omega)
      have : c.val * (g + 1) = c.val * g + c.val := rfl
      omega
    rw [laneOf, ht, if_pos z] at hp
    rw [if_pos (by scalar_tac)]
    have b4 : d.val * (t % c.val) + d.val ≤ N := by rw [eN, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt
    refine spec_bind (Usize.mul_spec (by scalar_tac)) fun i1 e1 => spec_bind (Usize.add_spec (by scalar_tac)) fun i2 e2 =>
      spec_bind (Usize.rem_spec _ cpos.ne') fun i3 e3 => ?_
    replace e3 : i3.val = t % c.val := by rw [← ht, ← show i2.val = 4 * γ.val + l.val by scalar_tac]; simpa using e3
    refine spec_bind (Usize.mul_spec (by rw [e3]; scalar_tac)) fun at' eat => ?_
    replace eat : at'.val = d.val * (t % c.val) := by rw [← e3]; simpa using eat
    step as ⟨p', ep'⟩
    rw [← getElem!_pos ps.val _ (by simpa using hl)] at ep'
    replace ep' : p'.val = first m + t / c.val := ep' ▸ hp
    have eq : p'.val - first m = t / c.val := by rw [ep', Nat.add_sub_cancel_left]
    refine spec_bind (row_mut_spec hr p' (ep' ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left z _⟩)) ?_
    rintro ⟨row, back⟩ ⟨r1, r2⟩
    dsimp only at r1 r2
    rw [eq] at r1 r2
    have rl := r1.1
    have b5 : d.val * l.val + d.val ≤ 4 * d.val := by nlinarith
    step as ⟨i5, e5⟩
    step as ⟨w, wb, w1, w2, w3⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have b6 : d.val * i7.val = d.val * l.val + d.val := by rw [e7]; rfl
    step as ⟨i8, e8⟩
    step as ⟨u0, u1, u2⟩
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ w u0 (by scalar_tac)) ?_
    rintro u rfl
    have new := r2 (wb u) (expandedTo m c d src (t + 1) (t / c.val)) ⟨by rw [w3]; simp [rl], fun i hi => ?_⟩
    · refine spec.ret ⟨_, rfl, new.1, new.2, new.3, fun g hg i hi => (new.4 g hg i hi).trans ?_⟩
      show _ = expandedTo m c d src (4 * γ.val + (l.val + 1)) g i
      rw [← Nat.add_assoc, ht]
      by_cases zg : g = t / c.val
      · rw [zg, Function.update_self]
      · rw [Function.update_of_ne zg]
        refine if_congr ⟨fun x => by omega, fun x => ?_⟩ rfl rfl
        have := (at_row (n := c.val) (c := g) (low hi)).1
        by_contra y
        exact zg (by rw [← this, show c.val * g + i / d.val = t by omega])
    · rw [w3, Slice.setSlice!_val]
      by_cases inside : at'.val ≤ i ∧ i < at'.val + d.val
      · have e1 : i / d.val = t % c.val ∧ i % d.val = i - at'.val := by
          have := at_row (n := d.val) (c := t % c.val) (i := i - at'.val) (by omega)
          rwa [← eat, show at'.val + (i - at'.val) = i by omega] at this
        rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by scalar_tac, by omega⟩, u1, Prog.slice_get (by scalar_tac) (by omega), e6]
        refine (ho l hl (by rw [hp]; omega) _ (by omega)).trans ?_
        simp only [expandedTo, e1.1, e1.2, dm, Nat.lt_succ_self, if_true, hp, ht]
      · have e1 : i / d.val ≠ t % c.val := fun x => inside (by
          have := Nat.div_add_mod i d.val; have := Nat.mod_lt i hd.1; rw [x] at *; omega)
        have : ((row.val.setSlice! at'.val u.val)[i]!) = row.val[i]! := by
          by_cases x : i < at'.val
          · exact List.getElem!_setSlice!_prefix _ _ _ _ x
          · exact List.getElem!_setSlice!_suffix _ _ _ _ (by scalar_tac)
        rw [this, r1.2 i hi]
        exact if_congr (by omega) rfl rfl
  · intro jt jt' r e' hr
    simp only [crs.expand_loop0_loop1.body, e', bind_tc_ok]
    exact spec.ret ⟨r, rfl, hr⟩
theorem expand_spec (m : Modulus) (d : Usize) (seed) (a R C : Usize) (hd : 0 < d.val ∧ d.val ≤ 16384) (hR : 0 < R.val ∧ a.val + R.val ≤ 2 ^ 16)
    (hC : 0 < C.val ∧ R.val * C.val ≤ 192) : crs.expand m d v seed a R C ⦃ r => Residues r m (d * R * C) fun i =>
      filledIn m d (source H s (seed.map (bytes ·.val)) (a + i / d / C) (i / d % C)) (i % d) ⦄ := by
  have big := usize_big; have le := end_le m
  have hc' : C.val ≤ 192 := (Nat.le_mul_of_pos_left _ hR.1).trans hC.2
  have hr : R.val ≤ 192 := (Nat.le_mul_of_pos_right _ hC.1).trans hC.2
  have b1 : d.val * R.val ≤ 16384 * 192 := Nat.mul_le_mul hd.2 hr
  have b2 : d.val * R.val * C.val ≤ 16384 * 192 := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul hd.2 hC.2
  unfold crs.expand
  refine spec_bind (Usize.mul_spec (by omega)) fun c hc => spec_bind (Usize.mul_spec (by omega)) fun i hi =>
    spec_bind (Usize.mul_spec (by rw [hi]; omega)) fun N hN => spec_bind (residues_zero m N (by rw [hN, hi]; omega)) fun z hz =>
    spec_bind (count_spec m) fun k hk => ?_
  have cpos : 0 < c.val := hc ▸ Nat.mul_pos hR.1 hC.1
  have b3 : c.val * k.val ≤ 192 * 4 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (Usize.mul_spec (by omega)) fun j hj => spec_bind (Usize.add_spec (by simp; omega)) fun j' hj' =>
    spec_bind (Usize.div_spec _ (by simp)) fun Gs hG => ?_
  have hG : Gs.val = (c.val * count m + 3) / 4 := by simp at hj' hG; rw [hG, hj', hj, hk]
  have eN : N.val = d.val * c.val := by rw [hN, hi, hc, Nat.mul_assoc]
  rw [show d.val * R.val * C.val = N.val by rw [hN, hi]]
  let src (t : ℕ) : Stream := source H s (seed.map (bytes ·.val)) (a + t % c / C) (t % c % C) (first m + t / c)
  have low {i : ℕ} (h : i < N.val) : i / d.val < c.val := Nat.div_lt_of_lt_mul (eN ▸ h)
  unfold crs.expand_loop0
  refine index_loop _ (fun γ r => RowsAre r m N (expandedTo m c d src (4 * γ))) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨hz.1, hz.2, hz.3, fun g hg i hi => (hz.4 g hg i hi).trans (by simp [expandedTo])⟩
  · intro γ it it' r hγ e h
    have hγ' : 4 * γ.val + 3 < 4096 := by have : c.val * count m ≤ 192 * 4 := hk ▸ b3; omega
    unfold crs.expand_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by scalar_tac)) fun n4 h4 => spec_bind (alloc.vec.from_elem_spec _ _ n4 rfl) fun vals hvals => ?_
    refine spec_bind (lanes_spec hH hv m seed a C c γ hR.2 hC.1 hc' hc cpos hγ' _) ?_
    rintro ⟨ss, ps⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    refine spec_bind (show _ ⦃ (F : moulin_core.hash.Four) => ∀ l < 4, F.lanes l = src (4 * γ + l) ⦄ from ?_) fun F hF => ?_
    · simp only [moulin_core.hash.Four.of, massert, show alloc.vec.Vec.len ss ≤ 4#usize by simp [h1], if_true, bind_tc_ok,
        moulin_core.hash.Four.join, deref_val, h1]
      rw [if_pos ⟨by simp, fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl⟩]
      exact spec.ret fun l hl => by simp [hl, moulin_core.hash.opened, src]
    simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    refine spec_bind (fill_spec F ps _ (n := d) hd.2 (by show vals.val.length = _; simpa [h4] using congrArg List.length hvals.1))
      fun o ⟨lo, ho⟩ => ?_
    exact spec_bind (copy_spec (src := src) (o := ⟨o⟩) hd cpos eN (by rw [hN, hi]; exact b2) hγ' h2 lo (fun k hk a j hj => hF k hk ▸ ho k hk a j hj) h)
      fun r' hr' => spec.ret ⟨r', rfl, hr'⟩
  · intro it it' r e h
    unfold crs.expand_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.residues fun g hg i hi => ?_⟩
    have := low hi
    have : c.val * (g + 1) ≤ c.val * count m := Nat.mul_le_mul_left _ hg
    have : c.val * (g + 1) = c.val * g + c.val := rfl
    have e1 := at_row (n := c.val) (c := g) (low hi)
    simp only [expandedTo, src, if_pos (show c.val * g + i / d.val < 4 * Gs.val by omega), e1.1, e1.2]
    exact ((joined_spec m (r := fun g => lane g d (source H s (seed.map (bytes ·.val))
      (a + i / d / C) (i / d % C) g) (i % d)) fun g _ => pooled_lt (Nat.zero_lt_of_lt prime_range.1) _).2 g hg).symm
end Refine.MoulinUnaided.Engine
