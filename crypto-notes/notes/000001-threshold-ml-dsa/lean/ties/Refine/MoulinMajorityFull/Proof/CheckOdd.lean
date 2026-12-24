import Refine.MoulinMajorityFull.Proof.CheckExtend
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import MoulinMajority.Proof.Packed.Base
open Moulin MoulinMajority moulin_majority_full.field
open moulin_majority_full.ring.integer
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable [X : MoulinMajority.Rust.Ext] {P : Plan}

theorem add_columns_spec (laws : ring.HeldLaws X) {sum : check.Row 8#usize} {x : check.Row 64#usize} {y : check.Row 8#usize}
    {s a b : ℕ → Moulin.Fp} (hs : RowIs 1 sum s) (hx : RowIs 17 x a) (hy : RowIs 17 y b) :
    check.add_columns sum x y ⦃ r => RowIs 1 r fun u => s u + ∑ i ∈ range 8, a (8 * i + u) * b i ⦄ := by
  have hc := columns_val
  unfold check.add_columns check.add_columns_loop0
  refine spec_bind (span_loop _ (fun i (w : check.Row 64#usize × Array ring.integer.Held 8#usize) => w.1 = x ∧
      Tab (Near (1 + i)) w.2.val 8 fun u => s u + ∑ n ∈ range i, a (8 * n + u) * b n)
    (fun w => Tab (Near 9) w.val 8 fun u => s u + ∑ n ∈ range 8, a (8 * n + u) * b n) _ _ _
    (by simp) ⟨rfl, Tab.congr hs (by simp)⟩ ?_ ?_) fun w hw => ?_
  · rintro i it it' ⟨x', w⟩ _ hi e ⟨ex, h⟩
    obtain rfl : x = x' := ex.symm
    have hi : i.val < 8 := hc ▸ hi
    simp only [check.add_columns_loop0.body, e, bind_tc_ok]
    refine spec_bind (tab_array _ _ hy hi) fun y0 hy0 => ?_
    refine spec_bind (held_least laws hy0 (by omega)) fun y1 hy1 => ?_
    refine spec_bind (Pₘ := fun w : check.Row 64#usize × Array ring.integer.Held 8#usize => w.1 = x ∧ Tab (Near (1 + (i.val + 1))) w.2.val 8
      fun u => s u + ∑ n ∈ range (i.val + 1), a (8 * n + u) * b n) ?_ fun ⟨_, r⟩ hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    unfold check.add_columns_loop0_loop0
    refine span_loop _ (fun c (w : Array ring.integer.Held 8#usize) => Midway (Near (1 + i.val)) (fun u => s u + ∑ n ∈ range i.val, a (8 * n + u) * b n)
      (Near (1 + (i.val + 1))) (fun u => s u + ∑ n ∈ range (i.val + 1), a (8 * n + u) * b n) w.val 8 c) _ _ _ _ (by simp) (.zero h) ?_ ?_
    · intro c jt jt' w _ hc' e h
      have hc' : c.val < 8 := hc'
      simp only [check.add_columns_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (mid_array _ _ h hc') fun w0 hw0 => ?_
      step as ⟨j1, d1⟩; step as ⟨i1, e1⟩
      refine spec_bind (tab_array _ _ hx (by scalar_tac)) fun x0 hx0 => ?_
      refine spec_bind (held_times laws hx0 hy1 (by omega)) fun t0 ht0 => ?_
      refine spec_bind (held_add hw0 ht0 (by omega)) fun z0 hz0 => ?_
      step as ⟨v, hv⟩
      refine ⟨_, rfl, ?_⟩
      simp only [hv, Array.set_val_eq]
      refine h.set rfl ?_
      rw [e1, d1] at hz0
      simpa only [sum_range_succ, ← add_assoc] using hz0
    · intro jt jt' w e h
      simp only [check.add_columns_loop0_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, h.tab⟩
  · rintro it it' ⟨_, w⟩ e ⟨-, h⟩
    simp only [check.add_columns_loop0.body, e, bind_tc_ok]
    rw [hc] at h
    exact ⟨_, rfl, h⟩
  · unfold check.add_columns_loop1
    refine spec_bind (span_loop _ (fun c (r : Array ring.integer.Held 8#usize) => Upto (Near 1) r.val 8 c
      fun u => s u + ∑ n ∈ range 8, a (8 * n + u) * b n) (fun r : Array ring.integer.Held 8#usize => Tab (Near 1) r.val 8
      fun u => s u + ∑ n ∈ range 8, a (8 * n + u) * b n) _ _ _ (by simp) (.zero (by simp)) ?_ ?_) fun r hr => (spec_ok _).2 hr
    · intro c jt jt' r _ hc' e h
      have hc' : c.val < 8 := hc'
      simp only [check.add_columns_loop1.body, e, bind_tc_ok]
      refine spec_bind (tab_array _ _ hw hc') fun w0 hw0 => spec_bind (held_least laws hw0 (by omega)) fun z0 hz0 => ?_
      step as ⟨v, hv⟩
      exact ⟨_, rfl, by simpa [hv] using h.set rfl hz0⟩
    · intro jt jt' r e h
      simp only [check.add_columns_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, h.tab⟩

theorem add_rows_spec (laws : ring.HeldLaws X) {sums : Slice (check.Row 8#usize)} {xs : Slice (check.Row 64#usize)}
    {ys : Slice (check.Row 8#usize)} {k : ℕ} {s a b : ℕ → ℕ → Moulin.Fp} (hs : Tab (RowIs 1) sums.val k s)
    (hx : Tab (RowIs 17) xs.val k a) (hy : Tab (RowIs 17) ys.val k b) : check.add_rows sums xs ys
      ⦃ r => Tab (RowIs 1) r.val k fun j u => s j u + ∑ i ∈ range 8, a j (8 * i + u) * b j i ⦄ := by
  have := hs.1
  unfold check.add_rows check.add_rows_loop
  refine span_loop _ (fun i (r : Slice (check.Row 8#usize)) => Tab (RowIs 1) r.val k
    fun j => if j < i then fun u => s j u + ∑ i ∈ range 8, a j (8 * i + u) * b j i else s j) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · intro i it it' w _ hi e h
    have hi : i.val < k := by scalar_tac
    simp only [check.add_rows_loop.body, e, bind_tc_ok]
    refine spec_bind (tab_slice_mut _ _ h hi) ?_
    rintro ⟨r, back⟩ ⟨hr, hback⟩
    rw [if_neg (lt_irrefl _)] at hr
    refine spec_bind (tab_slice _ _ hx hi) fun r1 h1 => ?_
    refine spec_bind (tab_slice _ _ hy hi) fun r2 h2 => ?_
    refine spec_bind (add_columns_spec laws hr h1 h2) fun r3 h3 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback]
    exact h.set (by rwa [if_pos (Nat.lt_succ_self _)]) fun j _ hj => if_congr (by omega) rfl rfl
  · intro it it' w e h
    simp only [check.add_rows_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.congr fun j hj => if_pos (by scalar_tac)⟩

def oddAt (P : Plan) (j l : ℕ) : Moulin.Fp := weightAt (range P.k1) P.second.at l (root P.k1 ^ (2 * j + 1))
def column (P : Plan) (xs : ℕ → E4) (ys : ℕ → Moulin.Fp) (j u n : ℕ) : Moulin.Fp :=
  (∑ l ∈ range P.k1, oddAt P j l * part (entry P.k2 xs l n) u) * ∑ l ∈ range P.k1, oddAt P j l * entry P.k2 ys l n
omit X in
theorem sum_column (xs : ℕ → E4) (ys : ℕ → Moulin.Fp) (j u : ℕ) {m : ℕ} (hm : P.k2 ≤ m) :
    ∑ n ∈ range m, column P xs ys j u n = ∑ n ∈ range P.k2,
      (∑ l ∈ range P.k1, oddAt P j l * part (xs (l * P.k2 + n)) u) * ∑ l ∈ range P.k1, oddAt P j l * ys (l * P.k2 + n) := by
  rw [← sum_subset (range_mono hm) fun n _ hn => by simp [column, entry, mem_range.not.1 hn]]
  exact sum_congr rfl fun n hn => by simp [column, entry, mem_range.1 hn]

theorem passes_spec (laws : ring.HeldLaws X) (hP : Sized P) {e : check.Extension} (he : ExtIs e P.k1)
    {sums : Slice (check.Row 8#usize)} {rx : Slice (check.Row 64#usize)} {ry : Slice (check.Row 8#usize)} {x : Slice Kp}
    {y : Slice field.Fp} {xs : ℕ → E4} {ys : ℕ → Moulin.Fp} (k2 : Usize) (hk : k2.val = P.k2) (hs : Tab (RowIs 1) sums.val P.k1 fun _ _ => 0)
    (hrx : rx.val.length = P.k1) (hry : ry.val.length = P.k1) (hx : Tab Is4 x.val (P.k1 * P.k2) xs)
    (hy : Tab IsP y.val (P.k1 * P.k2) ys) : check.passes e sums rx ry x y k2 ⦃ r => Tab (RowIs 1) r.1.val P.k1 fun j u =>
      ∑ n ∈ range P.k2, (∑ l ∈ range P.k1, oddAt P j l * part (xs (l * P.k2 + n)) u) *
        ∑ l ∈ range P.k1, oddAt P j l * ys (l * P.k2 + n) ⦄ := by
  have hc := columns_val
  obtain ⟨b1, -, -, b2, -⟩ := hP.bounds
  obtain ⟨h, hh, eh⟩ := P.k1_pow
  have hat : ∀ i < 2 ^ h, P.second.at i = root (2 ^ h) ^ (2 * i) := fun i hi => by
    rw [← eh] at hi ⊢; exact if_pos hi
  unfold check.passes check.passes_loop
  step as ⟨q, hq⟩
  rw [hc, hk, Check.ceilDiv] at hq
  refine span_loop _ (fun p (s : Slice (check.Row 8#usize) × Slice (check.Row 64#usize) × Slice (check.Row 8#usize)) =>
    Tab (RowIs 1) s.1.val P.k1 (fun j u => ∑ n ∈ range (8 * p), column P xs ys j u n) ∧ s.2.1.val.length = P.k1 ∧
      s.2.2.val.length = P.k1) _ _ _ _ (by simp) ⟨by simpa using hs, hrx, hry⟩ ?_ ?_
  · rintro i it it' ⟨s, a, b⟩ _ hi en ⟨h1, h2, h3⟩
    simp only [check.passes_loop.body, en, bind_tc_ok]
    step as ⟨c, ec⟩
    rw [hc] at ec
    refine spec_bind (gather_x_spec a c b1 h2 hx (by omega)) fun a1 ha1 => ?_
    step as ⟨d, ed⟩
    rw [hc] at ed
    refine spec_bind (gather_y_spec b d b1 h3 hy (by omega)) fun b1 hb1 => ?_
    refine spec_bind (extend_spec_top laws hh (eh ▸ he) (eh ▸ ha1) hat) fun a2 ha2 => ?_
    refine spec_bind (extend_spec_top laws hh (eh ▸ he) (eh ▸ hb1) hat) fun b2 hb2 => ?_
    rw [← eh] at ha2 hb2
    refine spec_bind (add_rows_spec laws h1 ha2 hb2) fun s1 hs1 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ⟨hs1.1, fun j hj => Tab.congr (hs1.2 j hj) fun u hu => ?_⟩, ha2.1, hb2.1⟩
    have hu : u < 8 := hu
    beta_reduce
    rw [mul_add, mul_one, sum_range_add, ec, ed]
    refine congrArg (_ + ·) (sum_congr rfl fun n _ => ?_)
    rw [show (8 * n + u) / 8 = n by omega, show (8 * n + u) % 8 = u by omega, column]
    simp only [oddAt]
  · rintro it it' ⟨s, a, b⟩ en ⟨h1, -, -⟩
    simp only [check.passes_loop.body, en, bind_tc_ok]
    exact ⟨_, rfl, h1.congr fun j _ => funext fun u => sum_column xs ys j u (by omega)⟩

omit X in
theorem row_default (L : Usize) : check.Row.Insts.CoreDefaultDefault.default L ⦃ r => RowIs 1 r fun _ => 0 ⦄ := by
  unfold check.Row.Insts.CoreDefaultDefault.default
  step as ⟨z, hz⟩
  unfold RowIs
  simpa using Tab.replicate (n := L.val) (f := fun _ => 0) fun _ _ => hz.mono (show 0 ≤ 1 by omega)
theorem odd_products_spec (laws : ring.HeldLaws X) (hP : Sized P) (k1 : Usize) (hk : k1.val = P.k1) {x : Slice Kp}
    {y : Slice field.Fp} {xs : ℕ → E4} {ys : ℕ → Moulin.Fp} (hx : Tab Is4 x.val (P.k1 * P.k2) xs) (hy : Tab IsP y.val (P.k1 * P.k2) ys) :
    check.odd_products k1 x y ⦃ r => Tab (RowIs 1) r.val P.k1 fun j u => ∑ n ∈ range P.k2,
      (∑ l ∈ range P.k1, oddAt P j l * part (xs (l * P.k2 + n)) u) * ∑ l ∈ range P.k1, oddAt P j l * ys (l * P.k2 + n) ⦄ := by
  have b1 := P.k1_pos
  obtain ⟨h, hh, eh⟩ := P.k1_pow
  unfold check.odd_products
  step as ⟨q, hq⟩
  have hq : q.val = P.k2 := by rw [hq, hk]; simp only [Slice.len_val, Slice.length, hy.1]; exact Nat.mul_div_cancel_left _ b1
  refine spec_bind (extension_new_spec k1 hh (hk.trans eh)) fun e he => ?_
  refine spec_bind (row_default _) fun r0 h0 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ r0 k1 rfl) fun v0 ⟨e0, _⟩ => ?_
  simp only [secret.Secret.new, bind_tc_ok]
  refine spec_bind (row_default _) fun r1 _ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ r1 k1 rfl) fun v1 ⟨e1, _⟩ => ?_
  refine spec_bind (row_default _) fun r2 _ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ r2 k1 rfl) fun v2 ⟨e2, _⟩ => ?_
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (passes_spec laws hP (hk ▸ he) q hq ?_ ?_ ?_ hx hy) ?_
  · show Tab _ v0.val _ _
    rw [e0, hk]; exact Tab.replicate fun _ _ => h0
  · show v1.val.length = _
    simp [e1, hk]
  · show v2.val.length = _
    simp [e2, hk]
  · rintro ⟨s, a, b⟩ hs
    exact (spec_ok _).2 hs
omit X in
theorem residue_spec {g : ring.integer.Held} {u : Moulin.Fp} (hg : Near 1 g u) : check.residue g ⦃ r => IsP r u ⦄ := by
  unfold check.residue
  step as ⟨i, hi, hu⟩
  step as ⟨p, hp⟩
  have hp : p.val = 16476570255361 := hp
  have := abs_le.1 hi
  simp only [lift, bind_tc_ok]
  refine spec_mono (fp_reduce _) fun r hr => ?_
  have e1 : (UScalar.hcast .I64 p).val = 16476570255361 := by rw [UScalar.hcast_val_eq, hp]; decide
  have e2 : (core.num.I64.wrapping_add i (UScalar.hcast .I64 p)).val = i.val + 16476570255361 := by
    rw [core.num.I64.wrapping_add_val_eq, e1, Int.bmod_eq_of_le] <;> simp <;> omega
  have e3 : ((IScalar.hcast .U64 (core.num.I64.wrapping_add i (UScalar.hcast .I64 p))).val : ℤ) = i.val + 16476570255361 := by
    rw [IScalar.hcast_val_eq, e2]; simp; omega
  rwa [← Int.cast_natCast, e3, Int.cast_add, hu, show ((16476570255361 : ℤ) : Moulin.Fp) = 0 from ZMod.natCast_self Moulin.P, add_zero] at hr
omit X in
theorem residues_spec {row : check.Row 8#usize} {v : E4} (hr : RowIs 1 row (part v)) : check.residues row ⦃ r => Is4 r v ⦄ := by
  unfold check.residues check.residues_loop
  refine spec_bind (span_loop _ (fun n (r : Array U64 8#usize) => Upto IsP r.val 8 n (part v)) (fun r => Tab IsP r.val 8 (part v))
    _ _ _ (by simp) (.zero (by simp)) ?_ ?_) fun r hr => (spec_ok _).2 (is4_iff.2 hr)
  · intro i it it' r _ hi e h
    have hi : i.val < 8 := hi
    simp only [check.residues_loop.body, e, bind_tc_ok]
    refine spec_bind (tab_array _ _ hr hi) fun _ a => spec_bind (residue_spec a) fun _ d => ?_
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by simpa [hv] using h.set rfl d⟩
  · intro it it' r e h
    simp only [check.residues_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.tab⟩
end Refine.MoulinMajorityFull.Check
