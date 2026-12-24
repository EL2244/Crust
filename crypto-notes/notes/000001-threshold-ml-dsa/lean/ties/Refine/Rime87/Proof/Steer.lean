import Refine.Rime87.Proof.SteerCloser
import Refine.Rime87.Proof.SteerFlip
import Refine.Rime87.Proof.SteerHint
import Refine.Rime87.Proof.ArithTurns
import Refine.Rime87.Proof.Arith
import Refine.Rime87.Proof.Frame
/-! # steer.rs: the tables, Steer, the filter and the offset -/
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime Steer

theorem IsMat.columns [rime.Ext] {a : mldsa.ring.Matrix} {A : Mat} (h : IsMat a A) : Columns a A :=
  ⟨h.1, fun r s hr hs => entry_spec a h r s hr (by omega)⟩
namespace Steer
/-- Row l of the four tables. -/
def RowIs (A : Mat) (key : Vec 8 Fq) (l : ℕ) (a b : Array U16 768#usize) (c : Array U8 768#usize) (d : Array I16 768#usize) : Prop :=
  ∀ p : Fin (8 * 256), p.divNat.val = l → (∀ j < 3, (((a.val[256 * j + p.modNat.val]!).val : ℕ) : ZMod (2 ^ 16)) =
    if j = 1 then phase (fun p => A p.divNat 0 p.modNat) p else -phase (fun p => A p.divNat 0 p.modNat) p) ∧
  (∀ j < 3, (((b.val[256 * j + p.modNat.val]!).val : ℕ) : ZMod (2 ^ 16)) =
    if j = 1 then phase (fun p => A p.divNat 1 p.modNat) p else -phase (fun p => A p.divNat 1 p.modNat) p) ∧
  (∀ i < 768, (c.val[i]!).val = co ((a.val[i]!).val : ℕ)) ∧
  ∀ j < 3, (d.val[256 * j + p.modNat.val]!).val = if j = 1 then fine key p else -fine key p
theorem push_get {T : Type} [Inhabited T] {l : List T} {n : ℕ} (h : l.length = n) (x : T) (j : ℕ) (hj : j < n + 1) :
    (l ++ [x])[j]! = if j = n then x else l[j]! := by
  subst h
  split_ifs with c
  · subst c; simp
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
theorem sum_flat (f : Fin 256 → ℤ) (hf : ∀ k, |f k| ≤ 1) (g : Fin 256 → ℤ) (hg : ∀ k, |g k| ≤ 1) (k : Fin 256) : |times f g k| ≤ 256 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun e _ => ?_).trans (by simp))
  rw [abs_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) (hg e)
  split_ifs
  · exact hf _
  · rw [abs_neg]; exact hf _
theorem best_offset_spec (level : params.Level) (hl : Is87 level) (t : rime.steer.Table) {A : Mat} {key W : Vec 8 Fq}
    (ht : IsTable t A key) (hidden : U64) (hh : hidden.val < 2 ^ 16) (w : Slice (Array U16 256#usize)) (hw : Phased w.val (phase W)) :
    rime.steer.best_offset level t hidden w ⦃ r => r.val = ((phases A W).best hidden.val).val ⦄ := by
  have hq := steer_q
  have hs : hidden.val * hidden.val ≤ 65536 * 65536 := Nat.mul_le_mul hh.le hh.le
  have tau : (UScalar.cast .U64 level.tau).val = 60 := by rw [usize_cast_u64, hl.tau]
  unfold rime.steer.best_offset
  simp only [Std.lift, bind_tc_ok]
  generalize UScalar.cast .U64 level.tau = τ at tau ⊢
  have l2 := ht.second.1
  have l3 := ht.rows.1
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hb' : b.val = 2 ^ 26 := by rw [hb]; simp [U64.size, U64.numBits]
  clear hb
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  have e1 : e.val = hidden.val ^ 2 + 60 * 2 ^ 26 / 12 := by rw [he, hd, hc, hb', ha, sq, tau]
  refine spec_bind (isqrt_spec e (by rw [e1, sq]; omega)) fun s hs' => ?_
  have e2 : s.val < 68100 := by rw [hs', Nat.sqrt_lt, e1, sq]; omega
  step as ⟨f, hf⟩
  step as ⟨g, hg⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  have hr : (UScalar.cast .U8 m).val = m.val := by scalar_tac
  generalize UScalar.cast .U8 m = reach at hr ⊢
  have r1 : reach.val ≤ 127 := by rw [hq] at hm hj; omega
  refine spec_bind (bases_spec t l2 w hw.1) fun base ⟨b1, b2⟩ => ?_
  refine spec_bind (floors_spec _ _ (by simpa using b1) (by simpa using l3) reach r1) fun floor ⟨f1, f2⟩ => ?_
  refine spec_bind (lowest_spec _ (by simp [f1])) fun low hlow => ?_
  simp only [deref_val, f1] at hlow f2
  refine spec_bind (score_spec _ _ (by simpa using b1) (by simpa using l3) low hlow reach r1 _) fun s0 ⟨s1, s2⟩ => ?_
  simp only [deref_val] at s1 s2
  have top : scoreAt base.val t.coarse.val reach.val low.val ≤ 8 * 2 ^ 24 := rows_le _ _ _ _ 8 (by omega)
  have s3 := s2 (by show _ < 4294967295; omega)
  refine spec_bind (U32.add_spec (by clear * - s1 top; scalar_tac)) fun best eb => ?_
  refine spec_mono (scan_spec t.coarse base b1 l3 reach r1 floor f1 f2 best hlow (by rw [eb, s3]; exact Nat.lt_succ_self _)) fun r h => ?_
  have same (κ : ℕ) (hκ : κ < 4096) : scoreAt base.val t.coarse.val reach.val κ = offsetScore A W reach.val κ := by
    unfold scoreAt wholeScore rowScore offsetScore
    rw [sum_rows fun l i => inside reach.val (byteAt base.val t.coarse.val (8 * (κ / 512)) (startAt (κ % 512)) l i) ^ 2]
    refine sum_congr rfl fun p _ => ?_
    have := p.modNat.isLt
    have := p.divNat.isLt
    have := startAt_le (show κ % 512 < 512 by omega)
    rw [byteAt, b2 _ (by omega) _ p.modNat.isLt, ht.coarse _ p.divNat.isLt _ (by omega),
      show (8 * (κ / 512) + p.divNat.val) % 8 = p.divNat.val by omega, show (8 * (κ / 512) + p.divNat.val) / 8 = κ / 512 by omega,
      hw.2 p, ht.first.turn (by omega), ht.second.turn (by omega)]
  refine (best_of ?_).symm
  rw [show (Nat.sqrt (hidden.val ^ 2 + 60 * 2 ^ 26 / 12) * 24 / 10 * 4096 + q / 2) / q = reach.val by
    rw [hr, hm, hk, hj, hi, hg, hf, hs', e1, hq]]
  exact ⟨h.1, fun j hj => by rw [← same _ h.1, ← same _ hj]; exact h.2.1 j hj,
    fun j hj => by rw [← same _ h.1, ← same _ (hj.trans h.1)]; exact h.2.2 j hj⟩
end Steer

@[step] theorem table_spec (a : mldsa.ring.Matrix) (t0 : Slice Poly) {A : Mat} {key : Vec 8 Fq} (ha : Columns a A)
    (hl : t0.val.length = 8) (ht : vz 8 t0.val = low key) : rime.steer.table a t0 ⦃ t => IsTable t A key ⦄ := by
  have hk (p : Fin (8 * 256)) : co1 t0.val[p.divNat.val]! p.modNat = modpm (key p).val 8192 :=
    (congrFun ht p).trans (low_form key p)
  unfold rime.steer.table rime.steer.table_loop
  refine spec_bind (range_loop _ 8 (fun i (x : alloc.vec.Vec (Array U16 768#usize) × alloc.vec.Vec (Array U16 768#usize) ×
      alloc.vec.Vec (Array U8 768#usize) × alloc.vec.Vec (Array I16 768#usize)) => x.1.val.length = i ∧ x.2.1.val.length = i ∧
      x.2.2.1.val.length = i ∧ x.2.2.2.val.length = i ∧ ∀ l < i, RowIs A key l x.1.val[l]! x.2.1.val[l]! x.2.2.1.val[l]! x.2.2.2.val[l]!)
    (fun x => IsTable ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ A key) _ _ ha.1 (Nat.zero_le _) ⟨rfl, rfl, rfl, rfl, none_yet⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a1, a2, a3, a4⟩ hi e ⟨l1, l2, l3, l4, h3⟩
    have big := usize_big
    unfold rime.steer.table_loop.body
    dsimp only at l1 l2 l3 l4 h3 ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (ha.2 i 0#usize hi (by decide)) fun p hp => spec_bind (column_row_spec p hp.1) fun b1 hb1 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec a1 b1 (by omega)) fun c1 hc1 => ?_
    refine spec_bind (ha.2 i 1#usize hi (by decide)) fun p' hp' => spec_bind (column_row_spec p' hp'.1) fun b2 hb2 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec a2 b2 (by omega)) fun c2 hc2 => ?_
    refine spec_bind (vec_index c1 i (by rw [hc1]; simp; omega)) fun b hb => ?_
    rw [hc1, push_get l1 _ _ (by omega), if_pos rfl] at hb
    refine spec_bind (coarse_row_spec b) fun b3 hb3 => spec_bind (alloc.vec.Vec.push_spec a3 b3 (by omega)) fun c3 hc3 => ?_
    refine spec_bind (slice_index t0 i (by omega)) fun u hu => spec_bind (low_row_spec u fun k hk' => ?_) fun b4 hb4 => ?_
    · have := hk (finProdFinEquiv (⟨_, hi⟩, ⟨k, hk'⟩))
      rw [(pair_div _ _).1, (pair_div _ _).2] at this
      rw [hu, this, modpm]; split_ifs <;> omega
    refine spec_bind (alloc.vec.Vec.push_spec a4 b4 (by omega)) fun c4 hc4 => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_, fun l hl' => ?_⟩ <;>
      dsimp only
    · rw [hc1, List.length_append, l1]; rfl
    · rw [hc2, List.length_append, l2]; rfl
    · rw [hc3, List.length_append, l3]; rfl
    · rw [hc4, List.length_append, l4]; rfl
    rw [hc1, hc2, hc3, hc4, push_get l1 _ _ hl', push_get l2 _ _ hl', push_get l3 _ _ hl', push_get l4 _ _ hl']
    split_ifs with c
    · subst c
      intro z hz
      have hz' : (⟨_, hi⟩ : Fin 8) = z.divNat := Fin.ext hz.symm
      refine ⟨fun j hj => ?_, fun j hj => ?_, hb ▸ hb3, fun j hj => ?_⟩
      · rw [hb1 _ z.modNat.isLt j hj, ph_val (hp.1 _ z.modNat.isLt), hp.2 z.modNat, hz']; rfl
      · rw [hb2 _ z.modNat.isLt j hj, ph_val (hp'.1 _ z.modNat.isLt), hp'.2 z.modNat, hz']; rfl
      · rw [hb4 _ z.modNat.isLt j hj, hu, ← hz, hk z]; rfl
    · exact h3 l (by omega)
  · rintro it ⟨a1, a2, a3, a4⟩ e ⟨l1, l2, l3, l4, h⟩
    unfold rime.steer.table_loop.body
    dsimp only at h ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨l1, fun p => (h _ p.divNat.isLt p rfl).1⟩, ⟨l2, fun p => (h _ p.divNat.isLt p rfl).2.1⟩, ⟨l3, l4⟩,
      fun l hl => (h l hl (finProdFinEquiv (⟨l, hl⟩, 0)) (congrArg Fin.val (pair_div _ _).1)).2.2.1, fun p => (h _ p.divNat.isLt p rfl).2.2.2⟩
  · rintro ⟨a1, a2, a3, a4⟩ h
    exact (spec_ok _).2 h
@[step] theorem admissible_spec (level : params.Level) (filter : I64) (c : Poly) (hl : Is87 level) (hf : filter.val = 3042)
    (hc : In1 (-1) 2 c) : rime.steer.admissible level filter c ⦃ r => r = admissible (pz c) ⦄ := by
  have one (k : Fin 256) : |pz c k| ≤ 1 := by have := hc k k.isLt; rw [abs_le]; unfold pz; omega
  have one' (k : Fin 256) : |conj (pz c) k| ≤ 1 := by
    unfold conj; split_ifs
    · exact one _
    · rw [abs_neg]; exact one _
  unfold rime.steer.admissible
  refine spec_bind (turns_spec c) fun t ht => spec_bind (conj_spec c fun k hk => by have := hc k hk; omega) fun p hp => ?_
  have hs (k) : |times (pz c) (pz p) k| ≤ 256 := hp ▸ sum_flat _ one _ one' k
  refine spec_bind (mul_turns_spec t p ht one (fun k hk => ?_) fun k => (hs k).trans_lt (by norm_num)) fun a ha => ?_
  · have := abs_le.1 (one' ⟨k, hk⟩)
    rw [← hp] at this; unfold pz at this; dsimp only at this; omega
  rw [← ha] at hs
  have : rime.steer.admissible_loop { start := 1#usize, «end» := 128#usize } a 0#i64 ⦃ s =>
      s.val = ∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, pz a m ^ 2 ⦄ := by
    unfold rime.steer.admissible_loop
    refine range_loop _ 128 (fun i (x : I64) => 1 ≤ i ∧ x.val = ∑ k : Fin 256 with k.val < i, (if 1 ≤ k.val then pz a k ^ 2 else 0) ∧
      x.val.natAbs ≤ i * 65536) _ _ _ rfl (by decide) ⟨le_rfl, ?z, Nat.zero_le _⟩ ?_ ?_
    case z => exact (sum_eq_zero fun k hk => if_neg (by have : k.val < 1 := (mem_filter.1 hk).2; omega)).symm
    · rintro i it it' s hi e ⟨h2, h3, h4⟩
      have hi' : i.val < 256 := by omega
      unfold rime.steer.admissible_loop.body
      dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
      refine spec_bind (array_index a i hi') fun x hx => spec_bind (array_index a i hi') fun y hy => ?_
      have ex : x.val = pz a ⟨_, hi'⟩ := by rw [hx]; rfl
      have ey : y.val = pz a ⟨_, hi'⟩ := by rw [hy]; rfl
      have h49 := abs_le.1 (hs ⟨_, hi'⟩)
      have hm : 0 ≤ x.val * y.val ∧ x.val * y.val ≤ 65536 := by
        rw [ex, ey]; exact ⟨mul_self_nonneg _, by nlinarith [h49.1, h49.2]⟩
      have cx : (IScalar.cast .I64 x).val = x.val := by simp
      have cy : (IScalar.cast .I64 y).val = y.val := by simp
      refine spec_bind (times64 _ _ (by rw [cx, cy]; omega)) fun v hv => ?_
      rw [cx, cy] at hv
      refine spec_bind (add64 _ _ (by omega)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, by omega, ?_, by omega⟩
      rw [sum_below_succ _ _ hi', ← h3, if_pos h2, hs', hv, ex, ey, sq]
    · rintro it s e ⟨_, h3, _⟩
      unfold rime.steer.admissible_loop.body
      dsimp only; rw [e]; simp only [bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h3, ← sum_filter, filter_filter]
      exact sum_congr (filter_congr fun k _ => by omega) fun _ _ => rfl
  refine spec_bind this fun s hs' => ?_
  rw [ha, hp] at hs'
  unfold admissible
  rw [← hs', ← ht.count, decide_eq_true one, Bool.true_and]
  have := hl.tau
  split
  · rename_i w
    refine (spec_ok _).2 ?_
    rw [w, this, decide_eq_true rfl, Bool.true_and, ← hf]; rfl
  · rename_i w
    refine (spec_ok _).2 ?_
    rw [decide_eq_false fun h => w (UScalar.eq_of_val_eq (h.trans this.symm)), Bool.false_and]
@[step] theorem offset_spec (level : params.Level) (kappa : U32) {κ : Fin 4096} (hl : Is87 level) (h : kappa.val = κ.val) :
    rime.steer.offset level kappa ⦃ r => r.val.length = 7 ∧ In (-1) 2 r.val ∧ vq 7 r.val = shiftOf κ ⦄ := by
  have hκ := κ.isLt
  have hc : (UScalar.cast .Usize kappa).val = κ.val := by simp [h]
  have h0 (k : ℕ) (hk : k < 256) : co1 (Array.repeat 256#usize 0#i32) k = 0 := by rw [co1, repeat_get _ _ hk]; rfl
  unfold rime.steer.offset
  refine spec_bind (zeros_spec _) fun y hy => ?_
  rw [hl.l'] at hy
  have ly : y.val.length = 7 := by rw [hy, List.length_replicate]
  simp only [Std.lift, bind_tc_ok]
  generalize Array.repeat 256#usize 0#i32 = z at h0 hy
  step as ⟨i, hi⟩
  refine spec_bind (monomial_spec i (by omega)) fun a ha => spec_bind (vec_put' y 0#usize (by rw [ly]; decide)) ?_
  rintro ⟨_, back⟩ ⟨-, hb⟩
  step as ⟨j, hj⟩
  refine spec_bind (monomial_spec j (by omega)) fun b hb' => ?_
  refine spec_bind (vec_put' (back a) 1#usize (by rw [hb, List.length_set, ly]; decide)) ?_
  rintro ⟨_, back'⟩ ⟨-, hb2⟩
  have e : (back' b).val = [a, b, z, z, z, z, z] := by rw [hb2, hb, hy]; rfl
  rw [hc] at hi hj
  refine (spec_ok _).2 ⟨by rw [e]; rfl, fun x hx k hk => ?_, funext fun p => ?_⟩
  · rw [e] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ha k hk]; split_ifs <;> omega
    · rw [hb' k hk]; split_ifs <;> omega
    · rw [h0 k hk]; omega
  · have hv : coef (back' b).val p = if p.divNat = 0 then co1 a p.modNat else if p.divNat = 1 then co1 b p.modNat else 0 := by
      have := p.divNat.isLt
      rw [e, ← h0 _ p.modNat.isLt]
      show co1 [a, b, z, z, z, z, z][p.divNat.val]! p.modNat = _
      generalize p.divNat = l
      fin_cases l <;> rfl
    simp only [vq, shiftOf, hv, ha _ p.modNat.isLt, hb' _ p.modNat.isLt, hi, hj]; split_ifs <;> simp

namespace Steer
/-- The loop keeps the first admissible candidate of least score among those seen. -/
theorem steer_loop_spec [rime.Ext] (level : params.Level) (t : rime.steer.Table) (filter : I64) (mu : Array U8 64#usize) (kappa : U32)
    (w1 : alloc.vec.Vec Poly) (off : alloc.vec.Vec (Array I16 256#usize)) (near : Array Usize 4#usize) (reach : U16) (n : Usize)
    (hn : n.val = 8) (adm : Fin 8 → Bool) (f : Fin 8 → ℤ) (Good : Fin 8 → rime.steer.Pick → Prop)
    (h : ∀ (mask : Usize) (m : Fin 8), mask.val = m.val → rime.steer.flipped w1.deref off.deref near mask ⦃ w o =>
      rime.steer.candidate level mu kappa w ⦃ x => (adm m → Good m x) ∧ rime.steer.admissible level filter x.c ⦃ b => b = adm m ⦄ ∧
        arith.turns x.c ⦃ u => ∀ best, rime.steer.hint_score t.low.deref u o.deref reach best ⦃ s =>
          s.val ≤ f m ∧ (s.val < best.val → s.val = f m) ∧ f m < 2 ^ 40 ⦄ ⦄ ⦄ ⦄) :
    rime.steer.steer_loop ⟨0#usize, n⟩ level t filter mu kappa w1 off near reach core.num.I64.MAX none ⦃ r =>
      Option.Rel (fun x j => Good j x) r (least ((List.finRange 8).filter adm) f) ⦄ := by
  unfold rime.steer.steer_loop
  refine range_loop _ 8 (fun n (x : I64 × Option rime.steer.Pick) =>
    (least (((List.finRange 8).take n).filter adm) f).elim (x.2 = none ∧ x.1.val = 2 ^ 63 - 1) fun j =>
      x.1.val = f j ∧ ∃ y, x.2 = some y ∧ Good j y) _ _ _ hn (Nat.zero_le _) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨best, pick⟩ hi e hI
    unfold rime.steer.steer_loop.body
    dsimp only at hI ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (h i ⟨_, hi⟩ rfl) ?_
    rintro ⟨w', o'⟩ h1
    refine spec_bind h1 fun next ⟨h2, h3, h4⟩ => spec_bind h4 fun u hu => spec_bind (hu best) fun s ⟨s1, s2, s3⟩ => ?_
    rw [least_take adm f ⟨_, hi⟩]
    dsimp only
    generalize least (((List.finRange 8).take i.val).filter adm) f = L at hI
    split
    · rename_i c
      have c : s.val < best.val := c
      refine spec_bind h3 fun b hb => ?_
      subst hb
      split
      · rename_i a
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        cases L with
        | none => exact ⟨s2 c, _, rfl, h2 a⟩
        | some j =>
          simp only [Option.elim_some] at hI ⊢
          rw [if_pos (by rw [← hI.1, ← s2 c]; exact c)]
          exact ⟨s2 c, _, rfl, h2 a⟩
      · exact (spec_ok _).2 ⟨_, rfl, hI⟩
    · rename_i c
      have c : ¬ s.val < best.val := c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      cases L with
      | none => exact absurd (show s.val < best.val by rw [hI.2]; omega) c
      | some j =>
        simp only [Option.elim_some] at hI ⊢
        rw [if_neg (show ¬ f ⟨_, hi⟩ < f j by rw [← hI.1]; omega), ite_self]
        exact hI
  · rintro it ⟨best, pick⟩ e hI
    unfold rime.steer.steer_loop.body
    dsimp only at hI ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at hI
    generalize least ((List.finRange 8).filter adm) f = L at hI
    cases L with
    | none => exact hI.1 ▸ .none
    | some j => obtain ⟨-, y, rfl, g⟩ := hI; exact .some g
theorem take_cut (o : Encoding.Stream) : take 64 (o.cut 0 256) = first o 64 := by
  unfold take first B.bytes
  refine List.ext_getElem (by rw [List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i h1 h2 => ?_
  rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]; rfl
end Steer

variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
@[step] theorem steer_spec (hX : Computes φ O) (level : params.Level) (t : rime.steer.Table) (hidden : U64) (filter : I64)
    (choices : Usize) (mu : Array U8 64#usize) (w : Slice Poly) {A : Mat} {key W : Vec 8 Fq} (hl : Is87 level)
    (ht : IsTable t A key) (hh : hidden.val < 2 ^ 16) (hf : filter.val = 3042) (hc : choices.val = 8) (hw : IsVq 8 w.val W) :
    rime.steer.steer level t hidden filter choices mu w ⦃ r =>
      Option.Rel (fun x y => IsPick x (cells A hidden.val W) (bytes mu.val) y) r
        (steerAt (hashAt O) A key hidden.val (bytes mu.val) W) ⦄ := by
  unfold rime.steer.steer
  refine spec_bind (vec_phases_spec w hw) fun ph hph => ?_
  have hph' : Phased ph.deref.val (phase W) := by rwa [deref_val]
  refine spec_bind (best_offset_spec level hl t ht hidden hh _ hph') fun kappa hk => ?_
  have hκ := ((phases A W).best hidden.val).isLt
  refine spec_bind (UScalar.cast_inBounds_spec .Usize kappa (by clear * -; scalar_tac)) fun k ek => ?_
  refine spec_bind (cells_spec t ht _ hph' k _ (ek.trans hk)) ?_
  rintro ⟨w1, off⟩ ⟨⟨l1, l2⟩, h1, h2⟩
  refine spec_bind (nearest_spec off.deref (by rwa [deref_val])) fun near hn => ?_
  have hQ := steer_q
  refine spec_bind (U64.mul_spec (by clear * - hh; scalar_tac)) fun i1 e1 => ?_
  refine spec_bind (U64.div_spec _ (by decide)) fun i2 e2 => ?_
  refine spec_bind (Pₘ := fun x : U64 => x.val = 2 ^ 19) (by clear * -; step as ⟨x, e⟩; rw [e]; simp [U64.size, U64.numBits]) fun i3 e3 => ?_
  replace e1 : i1.val = hidden.val * 24 := e1
  replace e2 : i2.val = i1.val / 10 := e2
  refine spec_bind (U64.mul_spec (by clear * - hh e1 e2 e3; scalar_tac)) fun i4 e4 => ?_
  refine spec_bind (U64.div_spec _ (by rw [hQ]; decide)) fun i5 e5 => ?_
  rw [e4, e3, e2, e1, hQ] at e5
  refine spec_bind (UScalar.cast_inBounds_spec .U16 i5 (by clear * - hh e5; scalar_tac)) fun reach hr => ?_
  rw [e5] at hr
  have hC := cells_eq A hidden.val W _ _ h1 h2
  have hv (p) : cellV (phases A W) ((phases A W).best hidden.val) p < 65536 := ZMod.val_lt _
  rw [deref_val] at hn
  rw [steerAt_eq]
  generalize cells A hidden.val W = C at hC ⊢
  refine spec_mono (steer_loop_spec level t filter mu kappa w1 off near reach choices hc (fun m => admissible (pickOf (hashAt O) (bytes mu.val) (C.w1 m)).c)
    (fun m => hintScore hidden.val key (C.o m) (pickOf (hashAt O) (bytes mu.val) (C.w1 m)).c) (fun m x => IsPick x C (bytes mu.val) (pickOf (hashAt O) (bytes mu.val) (C.w1 m))) fun mask m hm => ?_) ?_
  · refine spec_mono (flipped_spec w1.deref off.deref near mask (by rwa [deref_val]) (by rwa [deref_val]) _ m hn hm
      (fun p => by have := hv p; rw [deref_val, h1]; omega) fun p => by rw [deref_val, h2]; omega) ?_
    rintro ⟨w', o'⟩ ⟨⟨g0, g0'⟩, g1, g2⟩
    simp only [deref_val] at g1 g2
    have ew (i : Fin (8 * 256)) : coef w'.val i = (C.w1 m i).val := by
      have r16 : 0 ≤ vz 8 w'.val i ∧ vz 8 w'.val i < 16 := by rw [g1]; omega
      have : ((vz 8 w'.val i : ℤ) : ZMod 16) = C.w1 m i := by
        rw [g1, hC]
        refine (ZMod.intCast_mod _ 16).trans ?_
        push_cast; exact add_eq_left.2 rfl
      rw [← this, ZMod.val_intCast]; exact (Int.emod_eq_of_lt r16.1 r16.2).symm
    have eo : off6 o'.val = C.o m := by rw [hC]; exact funext g2
    unfold rime.steer.candidate
    refine spec_bind (commitment_hash_spec hX hl mu w'.deref (x := C.w1 m) (by rw [deref_val]; exact ⟨g0, ew⟩)) fun d hd => ?_
    refine spec_bind (sample_in_ball_spec hX d.deref _ hl.tau) fun z ⟨hz, hb⟩ => (spec_ok _).2 ?_
    rw [← take_cut] at hd
    rw [deref_val, hd] at hz
    replace hz : pz z = (pickOf (hashAt O) (bytes mu.val) (C.w1 m)).c := by rw [hz]; simp only [pickOf, hashAt]
    have hd' : bytes d.val = (pickOf (hashAt O) (bytes mu.val) (C.w1 m)).ctilde := by rw [hd]; simp only [pickOf, hashAt]
    refine ⟨fun a => ⟨by rw [hC]; exact hk, ⟨g0, m, ew, rfl⟩, ⟨hd', ?_⟩, hz, a⟩,
      hz ▸ admissible_spec level filter z hl hf fun k hk => by have := abs_le.1 (hb.1 ⟨k, hk⟩); unfold pz at this; dsimp only at this; omega,
      spec_mono (turns_spec z) fun u hu best => ?_⟩
    · rw [← Rust.bytes_length, hd, take, List.length_take, List.length_ofFn]; rfl
    · have := hint_score_spec t.low.deref (key := key) (by rw [deref_val]; exact ht.rows.2) (by rw [deref_val]; exact ht.low) u hu hb.1
        o'.deref (by rwa [deref_val]) reach (hidden := hidden.val) hr (by omega) best
      rwa [deref_val, eo, hz] at this
  · intro r h
    generalize least ((List.finRange 8).filter _) _ = L at h ⊢
    cases h with
    | none => exact .none
    | some g => exact .some g
end Rime.Mldsa87.MaskedForm.Tie
