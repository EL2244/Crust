import Refine.MoulinMajorityFull.Proof.CheckLong
import Refine.MoulinMajorityFull.Proof.CheckOdd
open Moulin MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt orderOf_second)
open MoulinMajority.Check.Chk (through_at through_map)

structure Dim where
  k1 : ℕ
  k2 : ℕ
  pow : ∃ j ≤ 16, k1 = 2 ^ j
  pos2 : 0 < k2
  big2 : k2 ≤ 2 ^ 24
  room : k1 * k2 ≤ 2 ^ 25

def Dim.second (D : Dim) : Fold := let w : Moulin.Fp := 7 ^ ((Moulin.P - 1) / (2 * D.k1))
  { len := D.k1, size := D.k2, first := 0, «at» := fun n => if n < D.k1 then w ^ (2 * n) else w ^ (2 * (n - D.k1) + 1) }

theorem Dim.k1_pos (D : Dim) : 0 < D.k1 := by obtain ⟨j, -, e⟩ := D.pow; rw [e]; exact Nat.two_pow_pos j
theorem Dim.bounds (D : Dim) : 0 < D.k1 ∧ D.k1 ≤ 2 ^ 16 ∧ 0 < D.k2 ∧ D.k2 ≤ 2 ^ 24 ∧ D.k1 * D.k2 ≤ 2 ^ 25 := by
  obtain ⟨j, hj, e⟩ := D.pow
  refine ⟨D.k1_pos, ?_, D.pos2, D.big2, D.room⟩
  rw [e]; exact Nat.pow_le_pow_right (by norm_num) hj

theorem Dim.second_injOn (D : Dim) : Set.InjOn D.second.at (range (2 * D.second.len - 1) : Set ℕ) := by
  obtain ⟨j, hj, e⟩ := D.pow
  have ho := orderOf_second hj
  rw [← e] at ho
  have hi := pow_injOn_Iio_orderOf (x := (7 : Moulin.Fp) ^ ((Moulin.P - 1) / (2 * D.k1)))
  rw [ho] at hi
  intro a ha b hb hab
  have ha : a < 2 * D.k1 - 1 := mem_range.1 (mem_coe.1 ha)
  have hb : b < 2 * D.k1 - 1 := mem_range.1 (mem_coe.1 hb)
  let x (n : ℕ) : ℕ := if n < D.k1 then 2 * n else 2 * (n - D.k1) + 1
  have hx (n : ℕ) : D.second.at n = ((7 : Moulin.Fp) ^ ((Moulin.P - 1) / (2 * D.k1))) ^ x n := (apply_ite _ _ _ _).symm
  have lt (n : ℕ) (hn : n < 2 * D.k1 - 1) : x n < 2 * D.k1 := by
    simp only [x]; split_ifs <;> omega
  rw [hx, hx] at hab
  have := hi (lt a ha) (lt b hb) hab
  simp only [x] at this
  split_ifs at this <;> omega

section
variable (D : Dim) (c : Pairs)
theorem Dim.second_inj : Set.InjOn D.second.at (range D.k1) := D.second_injOn.mono fun x hx => by
  have := mem_range.1 (mem_coe.1 hx); exact mem_coe.2 (mem_range.2 (by show x < 2 * D.k1 - 1; omega))
variable {c} {y : ℕ → Moulin.Fp} (hy : ∀ n < D.k1 * D.k2, c.y n = algebraMap Moulin.Fp MoulinMajority.Check.Kp (y n))
theorem piece_ltD {j n : ℕ} (hj : j < D.k1) (hn : n < D.k2) : j * D.k2 + n < D.k1 * D.k2 := by nlinarith
include hy
theorem second_lowD {j : ℕ} (hj : j < D.k1) :
    D.second.H c (algebraMap Moulin.Fp MoulinMajority.Check.Kp (D.second.at j)) = ∑ n ∈ range D.k2, y (j * D.k2 + n) • c.x (j * D.k2 + n) := by
  refine sum_congr rfl fun n hn => ?_
  have (v : ℕ → MoulinMajority.Check.Kp) : D.second.ext v (algebraMap Moulin.Fp MoulinMajority.Check.Kp (D.second.at j)) n = v (j * D.k2 + n) :=
    through_at (K := MoulinMajority.Check.Kp) (D.second_inj) _ (mem_range.2 hj)
  rw [this, this, Algebra.smul_def, mul_comm]
  exact congrArg (· * _) (hy _ (piece_ltD D hj (mem_range.1 hn)))
theorem second_highD (e : Moulin.Fp) (u : Fin 8) : MoulinMajority.Check.coords (D.second.H c (algebraMap Moulin.Fp MoulinMajority.Check.Kp e)) u = ∑ n ∈ range D.k2,
    (∑ l ∈ range D.k1, weightAt (range D.k1) D.second.at l e * MoulinMajority.Check.coords (c.x (l * D.k2 + n)) u) *
      ∑ l ∈ range D.k1, weightAt (range D.k1) D.second.at l e * y (l * D.k2 + n) := by
  rw [Fold.H, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun n hn => ?_
  have e2 : D.second.ext c.y (algebraMap Moulin.Fp MoulinMajority.Check.Kp e) n =
      algebraMap Moulin.Fp MoulinMajority.Check.Kp (∑ l ∈ range D.k1, weightAt (range D.k1) D.second.at l e * y (l * D.k2 + n)) := by
    rw [Fold.ext, ← through_map, map_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [map_mul, Algebra.smul_def]
    exact congrArg (_ * ·) (hy _ (piece_ltD D (mem_range.1 hl) (mem_range.1 hn)))
  rw [e2, mul_comm, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, Fold.ext, ← through_map]
  unfold through
  rw [map_sum, Finset.sum_apply]
  congr 1
  exact sum_congr rfl fun l _ => by rw [map_smul]; rfl
end

variable [X : MoulinMajority.Rust.Ext] {D : Dim}
def oddAtD (D : Dim) (j l : ℕ) : Moulin.Fp := weightAt (range D.k1) D.second.at l (root D.k1 ^ (2 * j + 1))
def columnD (D : Dim) (xs : ℕ → E4) (ys : ℕ → Moulin.Fp) (j u n : ℕ) : Moulin.Fp :=
  (∑ l ∈ range D.k1, oddAtD D j l * part (entry D.k2 xs l n) u) * ∑ l ∈ range D.k1, oddAtD D j l * entry D.k2 ys l n
omit X in
theorem sum_columnD (xs : ℕ → E4) (ys : ℕ → Moulin.Fp) (j u : ℕ) {m : ℕ} (hm : D.k2 ≤ m) :
    ∑ n ∈ range m, columnD D xs ys j u n = ∑ n ∈ range D.k2,
      (∑ l ∈ range D.k1, oddAtD D j l * part (xs (l * D.k2 + n)) u) * ∑ l ∈ range D.k1, oddAtD D j l * ys (l * D.k2 + n) := by
  rw [← sum_subset (range_mono hm) fun n _ hn => by simp [columnD, entry, mem_range.not.1 hn]]
  exact sum_congr rfl fun n hn => by simp [columnD, entry, mem_range.1 hn]

theorem passes_specD (laws : ring.HeldLaws X) {e : check.Extension} (he : ExtIs e D.k1)
    {sums : Slice (check.Row 8#usize)} {rx : Slice (check.Row 64#usize)} {ry : Slice (check.Row 8#usize)} {x : Slice field.Kp}
    {y : Slice field.Fp} {xs : ℕ → E4} {ys : ℕ → Moulin.Fp} (k2 : Usize) (hk : k2.val = D.k2) (hs : Tab (RowIs 1) sums.val D.k1 fun _ _ => 0)
    (hrx : rx.val.length = D.k1) (hry : ry.val.length = D.k1) (hx : Tab Is4 x.val (D.k1 * D.k2) xs)
    (hy : Tab IsP y.val (D.k1 * D.k2) ys) : check.passes e sums rx ry x y k2 ⦃ r => Tab (RowIs 1) r.1.val D.k1 fun j u =>
      ∑ n ∈ range D.k2, (∑ l ∈ range D.k1, oddAtD D j l * part (xs (l * D.k2 + n)) u) *
        ∑ l ∈ range D.k1, oddAtD D j l * ys (l * D.k2 + n) ⦄ := by
  have hc := columns_val
  obtain ⟨b1, -, -, b2, -⟩ := D.bounds
  obtain ⟨h, hh, eh⟩ := D.pow
  have hat : ∀ i < 2 ^ h, D.second.at i = root (2 ^ h) ^ (2 * i) := fun i hi => by
    rw [← eh] at hi ⊢; exact if_pos hi
  unfold check.passes check.passes_loop
  step as ⟨q, hq⟩
  rw [hc, hk, ceilDiv] at hq
  refine span_loop _ (fun p (s : Slice (check.Row 8#usize) × Slice (check.Row 64#usize) × Slice (check.Row 8#usize)) =>
    Tab (RowIs 1) s.1.val D.k1 (fun j u => ∑ n ∈ range (8 * p), columnD D xs ys j u n) ∧ s.2.1.val.length = D.k1 ∧
      s.2.2.val.length = D.k1) _ _ _ _ (by simp) ⟨by simpa using hs, hrx, hry⟩ ?_ ?_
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
    rw [show (8 * n + u) / 8 = n by omega, show (8 * n + u) % 8 = u by omega, columnD]
    simp only [oddAtD]
  · rintro it it' ⟨s, a, b⟩ en ⟨h1, -, -⟩
    simp only [check.passes_loop.body, en, bind_tc_ok]
    exact ⟨_, rfl, h1.congr fun j _ => funext fun u => sum_columnD xs ys j u (by omega)⟩

theorem odd_products_specD (laws : ring.HeldLaws X) (k1 : Usize) (hk : k1.val = D.k1) {x : Slice field.Kp}
    {y : Slice field.Fp} {xs : ℕ → E4} {ys : ℕ → Moulin.Fp} (hx : Tab Is4 x.val (D.k1 * D.k2) xs) (hy : Tab IsP y.val (D.k1 * D.k2) ys) :
    check.odd_products k1 x y ⦃ r => Tab (RowIs 1) r.val D.k1 fun j u => ∑ n ∈ range D.k2,
      (∑ l ∈ range D.k1, oddAtD D j l * part (xs (l * D.k2 + n)) u) * ∑ l ∈ range D.k1, oddAtD D j l * ys (l * D.k2 + n) ⦄ := by
  have b1 := D.k1_pos
  obtain ⟨h, hh, eh⟩ := D.pow
  unfold check.odd_products
  step as ⟨q, hq⟩
  have hq : q.val = D.k2 := by rw [hq, hk]; simp only [Slice.len_val, Slice.length, hy.1]; exact Nat.mul_div_cancel_left _ b1
  refine spec_bind (extension_new_spec k1 hh (hk.trans eh)) fun e he => ?_
  refine spec_bind (row_default _) fun r0 h0 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ r0 k1 rfl) fun v0 ⟨e0, _⟩ => ?_
  simp only [secret.Secret.new, bind_tc_ok]
  refine spec_bind (row_default _) fun r1 _ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ r1 k1 rfl) fun v1 ⟨e1, _⟩ => ?_
  refine spec_bind (row_default _) fun r2 _ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ r2 k1 rfl) fun v2 ⟨e2, _⟩ => ?_
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (passes_specD laws (hk ▸ he) q hq ?_ ?_ ?_ hx hy) ?_
  · show Tab _ v0.val _ _
    rw [e0, hk]; exact Tab.replicate fun _ _ => h0
  · show v1.val.length = _
    simp [e1, hk]
  · show v2.val.length = _
    simp [e2, hk]
  · rintro ⟨s, a, b⟩ hs
    exact (spec_ok _).2 hs
theorem first_products_specD (laws : ring.HeldLaws X) (k1 : Usize) (hk : k1.val = D.k1) {c : Pairs}
    {x : Slice field.Kp} {y : Slice field.Fp} {ys : ℕ → Moulin.Fp} (hx : Tab Is4 x.val (D.k1 * D.k2) c.x)
    (hy : Tab IsP y.val (D.k1 * D.k2) ys) (hc : ∀ n < D.k1 * D.k2, c.y n = algebraMap Moulin.Fp E4 (ys n)) :
    check.first_products k1 x y ⦃ r => Tab Is4 r.val (2 * D.k1 - 2) fun m =>
      D.second.H c (algebraMap Moulin.Fp E4 (D.second.at (if m < D.second.first then m else m + 1))) ⦄ := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := D.bounds
  have := hx.len; have := hy.len
  have big : 2 ^ 32 - 1 ≤ Usize.max := by have := Usize.bounds_eq; scalar_tac
  let H (m : ℕ) : E4 := D.second.H c (algebraMap Moulin.Fp E4 (D.second.at (m + 1)))
  suffices check.first_products k1 x y ⦃ r => Tab Is4 r.val (2 * D.k1 - 2) H ⦄ from this
  unfold check.first_products
  step as ⟨k2, e2⟩
  have e2 : k2.val = D.k2 := by simp [*]
  refine spec_bind (odd_products_specD laws k1 hk hx hy) fun odd ho => ?_
  step as ⟨i1, e1⟩
  step as ⟨i2, _⟩
  step as ⟨v0, e0⟩
  refine spec_bind (Pₘ := fun r => Tab Is4 r.val (D.k1 - 1) H) ?_ fun v1 h1 => ?_
  · unfold check.first_products_loop0
    refine span_loop _ (fun j (s : alloc.vec.Vec field.Kp) => Tab Is4 s.val (j - 1) H) _ _ _ _ (by simp; omega)
      (e0 ▸ Tab.nil _) ?_ ?_
    · intro i it it' s h1 hi e h
      have h1 : 1 ≤ i.val := h1
      have := h.len
      have hb : D.k2 * i.val + D.k2 ≤ D.k1 * D.k2 := by nlinarith
      simp only [check.first_products_loop0.body, e, bind_tc_ok]
      step as ⟨a, ea⟩
      step as ⟨a', ea'⟩
      step as ⟨b, eb⟩
      step as ⟨x1, ex, _⟩
      step as ⟨d, ed⟩
      step as ⟨y1, ey, _⟩
      rw [e2] at ea ea' eb ed
      refine spec_bind (weighted_spec (ex ▸ hx.slice (a := a.val) (b := b.val) (by omega)) (ey ▸ hy.drop d.val) (by omega) (by omega))
        fun f hf => ?_
      step as ⟨r, er⟩
      refine ⟨r, rfl, ?_⟩
      rw [er, show i.val + 1 - 1 = i.val - 1 + 1 by omega]
      refine h.push ?_
      simp only [H]
      rw [show i.val - 1 + 1 = i.val by omega, second_lowD D hc (by omega), mul_comm i.val]
      rwa [show b.val - a.val = D.k2 by omega, ea, ed] at hf
    · intro it it' s e h
      simp only [check.first_products_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
  step as ⟨i3, e3⟩
  unfold check.first_products_loop1
  refine span_loop _ (fun j (s : alloc.vec.Vec field.Kp) => Tab Is4 s.val (D.k1 - 1 + j) H) _ _ _ _ (by simp) h1 ?_ ?_
  · intro i it it' s _ hi e h
    have := h.len
    simp only [check.first_products_loop1.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (tab_vec _ _ ho (by omega)) fun row hr => ?_
    have hr : RowIs 1 row (part (H (D.k1 - 1 + i.val))) := Tab.congr hr fun u hu => by
      have : D.second.at (D.k1 - 1 + i.val + 1) = root D.k1 ^ (2 * i.val + 1) := by
        simp only [Dim.second, root]
        rw [if_neg (by omega), show D.k1 - 1 + i.val + 1 - D.k1 = i.val by omega]
      simp only [H]
      rw [this, part_fin _ ⟨u, hu⟩, second_highD D hc]
      simp only [oddAtD, ← part_fin]
    refine spec_bind (residues_spec hr) fun _ b => ?_
    step as ⟨r, er⟩
    exact ⟨r, rfl, er ▸ h.push b⟩
  · intro it it' s e h
    simp only [check.first_products_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show D.k1 - 1 + i3.val = 2 * D.k1 - 2 by omega] at h⟩
end Refine.MoulinMajorityFull.Check
