import Refine.Nilas.Statement.Coordinator
import Refine.Nilas.Proof.Vector
import Refine.Nilas.Proof.Ledger
import Refine.Mldsa.Proof.Ring
import Refine.Mldsa.Proof.Ntt
/-! # The public test of a response -/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nilas Refine.Flurry Finset

/-- The values of one signed polynomial. -/
def vals (p : Ints) : Fin 256 → ℤ := fun k => (p.val[k.val]!).val
theorem part_intVec {n : ℕ} (v : List Ints) (i : Fin n) : _root_.Nilas.part (intVec n v) i = vals v[i.val]! := by
  funext k
  have hk := k.isLt
  simp only [_root_.Nilas.part, intVec, int, vals, finProdFinEquiv_apply_val]
  rw [show (k.val + 256 * i.val) / 256 = i.val by omega, show (k.val + 256 * i.val) % 256 = k.val by omega]
theorem above_range (p : Ints) (m : ℕ) :
    Nilas.above (vals p) m = ∑ k ∈ range 256, if m < (p.val[k]!).val.natAbs then 1 else 0 := by
  rw [Nilas.above, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun k => if m < (p.val[k]!).val.natAbs then 1 else 0) 256
theorem energy_range (p : Ints) : Nilas.energy (vals p) = ∑ k ∈ range 256, (p.val[k]!).val.natAbs ^ 2 :=
  Fin.sum_univ_eq_sum_range (fun k => (p.val[k]!).val.natAbs ^ 2) 256

@[step] theorem above_spec (p : Ints) (m : U32) :
    blame.above p m ⦃ r => r.val = Nilas.above (vals p) m.val ∧ r.val ≤ 256 ⦄ := by
  unfold blame.above blame.above_loop
  refine index_loop _ (fun i (n : U32) => n.val ≤ i ∧
    n.val = ∑ k ∈ range i, if m.val < (p.val[k]!).val.natAbs then 1 else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' n hi e ⟨h1, h2⟩
    have hi' : i.val < 256 := by simpa using hi
    simp only [blame.above_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨x, ex⟩
    step as ⟨y, ey⟩
    split
    · have : n.val + 1 ≤ U32.max := by rw [U32.max_eq]; omega
      step as ⟨n1, e1⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [sum_range_succ, ← h2, if_pos (by rw [← ex, ← ey]; scalar_tac), e1]
    · refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [sum_range_succ, ← h2, if_neg (by rw [← ex, ← ey]; scalar_tac)]; rfl
  · rintro it it' n e ⟨h1, h2⟩
    simp only [blame.above_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [above_range]; exact h2, h1⟩

@[step] theorem energy_spec (p : Ints) (h : Small (2 ^ 23) 1 [p]) :
    blame.energy p ⦃ r => r.val = Nilas.energy (vals p) ∧ r.val ≤ 2 ^ 54 ⦄ := by
  rw [small_one] at h
  unfold blame.energy blame.energy_loop
  refine index_loop _ (fun i (n : U64) => n.val ≤ i * 2 ^ 46 ∧ n.val = ∑ k ∈ range i, (p.val[k]!).val.natAbs ^ 2)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' n hi e ⟨h1, h2⟩
    have hi' : i.val < 256 := by simpa using hi
    simp only [blame.energy_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨u, eu⟩
    have vu : u.val = (p.val[i.val]!).val.natAbs := by rw [eu, ← ex, ← ey]; simp
    have sq' : u.val * u.val ≤ 2 ^ 46 := by
      have := (h _ hi').le
      rw [← vu] at this
      exact (Nat.mul_le_mul this this).trans (by norm_num)
    have : u.val * u.val ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨v, ev⟩
    have : n.val + v.val ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨s, es⟩
    exact ⟨_, rfl, by omega, by rw [sum_range_succ, ← h2, es, ev, vu, sq]⟩
  · rintro it it' n e ⟨h1, h2⟩
    simp only [blame.energy_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [energy_range]; exact h2, h1⟩

@[step] theorem square_spec (x : U32) : blame.square x ⦃ r => r.val = x.val ^ 2 ⦄ := by
  unfold blame.square
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  have va : a.val = x.val := by rw [ea]; simp
  have vb : b.val = x.val := by rw [eb]; simp
  have hx : x.val ≤ 2 ^ 32 - 1 := by scalar_tac
  have : a.val * b.val ≤ U64.max := by
    rw [U64.max_eq, va, vb]; exact (Nat.mul_le_mul hx hx).trans (by norm_num)
  step as ⟨r, er⟩
  rw [er, va, vb, sq]

@[step] theorem short_first_spec (w : params.Row) (z : IntsL) (h : Small (2 ^ 23) 5 z.val) :
    blame.short_first w z ⦃ b => b = true ↔ ∀ i, Nilas.above (_root_.Nilas.part (intVec 5 z.val) i) w.z_sup.val = 0 ∧
      Nilas.energy (_root_.Nilas.part (intVec 5 z.val) i) ≤ w.z_poly.val ^ 2 ⦄ := by
  rw [Flurry.small_iff] at h
  unfold blame.short_first blame.short_first_loop
  rw [L_val]
  refine spec_mono (all_loop _ (fun i => Nilas.above (vals z.val[i]!) w.z_sup.val = 0 ∧
    Nilas.energy (vals z.val[i]!) ≤ w.z_poly.val ^ 2) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro i it it' x _ hi e
    have hi' : i.val < 5 := by simpa using hi
    simp only [blame.short_first_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨p, ep⟩
    step as ⟨n, en, _⟩
    split
    · refine (spec_ok _).2 ⟨_, rfl, iff_of_false (by simp) fun c => ?_⟩
      have := c.2.1; rw [← ep, ← en] at this; scalar_tac
    · have n0 : n.val = 0 := by scalar_tac
      step with read_spec as ⟨p', ep'⟩
      step with energy_spec p' (ep' ▸ h _ hi') as ⟨s, es, _⟩
      step as ⟨t, et⟩
      rw [ep'] at es; rw [ep] at en
      split
      · refine (spec_ok _).2 ⟨_, rfl, iff_of_false (by simp) fun c => ?_⟩
        have := c.2.2; rw [← es, ← et] at this; scalar_tac
      · refine (spec_ok _).2 ⟨_, rfl, (and_iff_left ⟨en ▸ n0, ?_⟩).symm⟩
        rw [← es, ← et]; scalar_tac
  · intro it it' x e
    simp [blame.short_first_loop.body, e]
  · rw [hb]
    simp only [part_intVec, true_and]
    exact ⟨fun c i => c i (by simp) i.isLt, fun c j _ hj => c ⟨j, hj⟩⟩

@[step] theorem short_second_spec (w : params.Row) (e : IntsK) (h : Small (2 ^ 23) 6 e.val) :
    blame.short_second w e ⦃ b => b = true ↔ ∑ i, Nilas.above (_root_.Nilas.part (intVec 6 e.val) i) w.e_sup.val = 0 ∧
      ∑ i, Nilas.energy (_root_.Nilas.part (intVec 6 e.val) i) ≤ w.e_norm.val ^ 2 ⦄ := by
  rw [Flurry.small_iff] at h
  unfold blame.short_second blame.short_second_loop
  rw [K_val]
  refine spec_bind (index_loop _ (fun i (x : U32 × U64) => x.1.val ≤ 256 * i ∧ x.2.val ≤ 2 ^ 54 * i ∧
      x.1.val = ∑ k ∈ range i, Nilas.above (vals e.val[k]!) w.e_sup.val ∧
      x.2.val = ∑ k ∈ range i, Nilas.energy (vals e.val[k]!))
    (fun r => r.1 = w ∧ r.2.1.val = ∑ k ∈ range 6, Nilas.above (vals e.val[k]!) w.e_sup.val ∧
      r.2.2.val = ∑ k ∈ range 6, Nilas.energy (vals e.val[k]!)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨l, t⟩ hi e' ⟨h1, h2, h3, h4⟩
    have hi' : i.val < 6 := by simpa using hi
    dsimp only at h1 h2 h3 h4
    simp only [blame.short_second_loop.body, e', bind_tc_ok]
    step with read_spec as ⟨p, ep⟩
    step as ⟨n, en, bn⟩
    have : l.val + n.val ≤ U32.max := by rw [U32.max_eq]; omega
    step as ⟨l1, el⟩
    step with read_spec as ⟨p', ep'⟩
    step with energy_spec p' (ep' ▸ h _ hi') as ⟨s, es, bs⟩
    have : t.val + s.val ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨t1, et⟩
    refine ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · rw [sum_range_succ, ← h3, ← ep, ← en]; exact el
    · rw [sum_range_succ, ← h4, ← ep', ← es]; exact et
  · rintro it it' ⟨l, t⟩ e' ⟨-, -, h3, h4⟩
    simp only [blame.short_second_loop.body, e', bind_tc_ok]
    exact ⟨_, rfl, rfl, h3, h4⟩
  rintro ⟨w', l, t⟩ ⟨rfl, h3, h4⟩
  dsimp only at h3 h4 ⊢
  simp only [part_intVec]
  rw [Fin.sum_univ_eq_sum_range (fun k => Nilas.above (vals e.val[k]!) w'.e_sup.val) 6,
    Fin.sum_univ_eq_sum_range (fun k => Nilas.energy (vals e.val[k]!)) 6, ← h3, ← h4]
  show (if l = 0#u32 then (do let i ← blame.square w'.e_norm; ok (decide (t ≤ i))) else ok false) ⦃ _ ⦄
  split
  · step as ⟨s, es⟩
    rw [← es]; scalar_tac
  · exact (spec_ok _).2 (iff_of_false (by simp) fun c => by scalar_tac)

@[step] theorem unsigned_abs64_spec (x : I64) : core.num.I64.unsigned_abs x ⦃ r => r.val = x.val.natAbs ⦄ := by
  unfold core.num.I64.unsigned_abs
  simp only [spec_ok]
  have : x.val.natAbs < 2 ^ 64 := by scalar_tac
  simp only [UScalar.val]
  exact Nat.mod_eq_of_lt this

theorem term_le {x c : ℤ} (hx : x.natAbs < 2 ^ 22) (hc : c.natAbs ≤ 65536) : -2 ^ 38 ≤ x * c ∧ x * c ≤ 2 ^ 38 := by
  have : (x * c).natAbs ≤ 2 ^ 22 * 65536 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx.le hc
  omega

/-- One part of a value at a root, over the first n places. -/
def atPart (p : Ints) (j d n : ℕ) : ℤ := 32768 + ∑ k ∈ range n, (p.val[k]!).val * cosTab (k * (2 * j + 1) + d)

theorem sizeAtRoot_eq (p : Ints) (j : Fin 128) : Nilas.sizeAtRoot (vals p) j =
    (atPart p j.val 0 256 / 65536).natAbs ^ 2 + (atPart p j.val 384 256 / 65536).natAbs ^ 2 := by
  rw [Nilas.sizeAtRoot, Int.fdiv_eq_ediv_of_nonneg _ (by norm_num), Int.fdiv_eq_ediv_of_nonneg _ (by norm_num), ← cosTab_eq,
    atPart, atPart, ← Fin.sum_univ_eq_sum_range (fun k => (p.val[k]!).val * cosTab (k * (2 * j.val + 1) + 0)) 256,
    ← Fin.sum_univ_eq_sum_range (fun k => (p.val[k]!).val * cosTab (k * (2 * j.val + 1) + 384)) 256]
  rfl

theorem at_root_loop_spec (p : Ints) (j : Usize) (h : Small (2 ^ 22) 1 [p]) (hj : j.val < 128) :
    blame.at_root_loop ⟨0#usize, 256#usize⟩ p j 32768#i64 32768#i64 ⦃ r =>
      r.1.val = atPart p j.val 0 256 ∧ r.2.val = atPart p j.val 384 256 ∧
      r.1.val.natAbs ≤ 32768 + 2 ^ 46 ∧ r.2.val.natAbs ≤ 32768 + 2 ^ 46 ⦄ := by
  rw [small_one] at h
  unfold blame.at_root_loop
  refine index_loop _ (fun i (x : I64 × I64) => x.1.val = atPart p j.val 0 i ∧ x.2.val = atPart p j.val 384 i ∧
    x.1.val.natAbs ≤ 32768 + 2 ^ 38 * i ∧ x.2.val.natAbs ≤ 32768 + 2 ^ 38 * i) _ _ _ _ (by simp) (by simp [atPart]) ?_ ?_
  · rintro k it it' ⟨a, b⟩ hk e ⟨h1, h2, h3, h4⟩
    have hk' : k.val < 256 := by simpa using hk
    dsimp only at h1 h2 h3 h4
    have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    have m : k.val * (2 * j.val + 1) ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
    have hx := h _ hk'
    simp only [blame.at_root_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨x, ex⟩
    step as ⟨x1, ex1⟩
    have vx1 : x1.val = (p.val[k.val]!).val := by rw [ex1, ← ex]; simp
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have : k.val * i3.val ≤ Usize.max := by rw [e3, e2]; omega
    step as ⟨i4, e4⟩
    step as ⟨c, ec⟩
    step as ⟨c1, ec1⟩
    have vc1 : c1.val = cosTab (k.val * (2 * j.val + 1) + 0) := by rw [ec1, Nat.add_zero, ← e2, ← e3, ← e4, ← ec]; simp
    have t1 := term_le hx (cosTab_bound (k.val * (2 * j.val + 1) + 0))
    rw [← vx1, ← vc1] at t1
    have : I64.min ≤ x1.val * c1.val ∧ x1.val * c1.val ≤ I64.max := by rw [I64.min_eq, I64.max_eq]; omega
    step as ⟨u, eu⟩
    have : I64.min ≤ a.val + u.val ∧ a.val + u.val ≤ I64.max := by rw [I64.min_eq, I64.max_eq]; omega
    step as ⟨a1, ea1⟩
    step with read_spec as ⟨y, ey⟩
    step as ⟨y1, ey1⟩
    have vy1 : y1.val = (p.val[k.val]!).val := by rw [ey1, ← ey]; simp
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    have : k.val * i11.val ≤ Usize.max := by rw [e11, e10]; omega
    step as ⟨i12, e12⟩
    have : i12.val + 384 ≤ Usize.max := by rw [e12, e11, e10]; omega
    step as ⟨i13, e13⟩
    step as ⟨d, ed⟩
    step as ⟨d1, ed1⟩
    have vd1 : d1.val = cosTab (k.val * (2 * j.val + 1) + 384) := by rw [ed1, ← e10, ← e11, ← e12, ← e13, ← ed]; simp
    have t2 := term_le hx (cosTab_bound (k.val * (2 * j.val + 1) + 384))
    rw [← vy1, ← vd1] at t2
    have : I64.min ≤ y1.val * d1.val ∧ y1.val * d1.val ≤ I64.max := by rw [I64.min_eq, I64.max_eq]; omega
    step as ⟨v, ev⟩
    have : I64.min ≤ b.val + v.val ∧ b.val + v.val ≤ I64.max := by rw [I64.min_eq, I64.max_eq]; omega
    step as ⟨b1, eb1⟩
    refine ⟨_, rfl, ?_, ?_, by dsimp only; omega, by dsimp only; omega⟩
    · rw [atPart, sum_range_succ, ← add_assoc, ← atPart, ← h1, ← vx1, ← vc1, ← eu]; exact ea1
    · rw [atPart, sum_range_succ, ← add_assoc, ← atPart, ← h2, ← vy1, ← vd1, ← ev]; exact eb1
  · rintro it it' ⟨a, b⟩ e hI
    simp only [blame.at_root_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hI⟩

@[step] theorem at_root_spec (p : Ints) (j : Usize) (h : Small (2 ^ 22) 1 [p]) (hj : j.val < 128) :
    blame.at_root p j ⦃ r => r.val = Nilas.sizeAtRoot (vals p) ⟨j.val, hj⟩ ∧ r.val ≤ 2 ^ 61 + 2 ^ 33 ⦄ := by
  unfold blame.at_root
  refine spec_bind (at_root_loop_spec p j h hj) ?_
  rintro ⟨a, b⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  step as ⟨i, ei⟩
  have vi : i.val = a.val / 65536 := by rw [ei, Int.shiftRight_eq_div_pow]; rfl
  step as ⟨x, ex⟩
  step as ⟨i1, ei1⟩
  have vi1 : i1.val = b.val / 65536 := by rw [ei1, Int.shiftRight_eq_div_pow]; rfl
  step as ⟨y, ey⟩
  have bx : x.val ≤ 2 ^ 30 + 1 := by omega
  have by' : y.val ≤ 2 ^ 30 + 1 := by omega
  have sx : x.val * x.val ≤ 2 ^ 60 + 2 ^ 32 := (Nat.mul_le_mul bx bx).trans (by norm_num)
  have sy : y.val * y.val ≤ 2 ^ 60 + 2 ^ 32 := (Nat.mul_le_mul by' by').trans (by norm_num)
  have : x.val * x.val ≤ U64.max := by rw [U64.max_eq]; omega
  step as ⟨u, eu⟩
  have : y.val * y.val ≤ U64.max := by rw [U64.max_eq]; omega
  step as ⟨v, ev⟩
  have : u.val + v.val ≤ U64.max := by rw [U64.max_eq]; omega
  step as ⟨r, er⟩
  exact ⟨by rw [sizeAtRoot_eq, er, eu, ev, ex, ey, vi, vi1, h1, h2, sq, sq], by omega⟩

@[step] theorem energy_at_root_spec (e : IntsK) (j : Usize) (h : Small (2 ^ 22) 6 e.val) (hj : j.val < 128) :
    blame.energy_at_root e j ⦃ r => r.val = ∑ i, Nilas.sizeAtRoot (_root_.Nilas.part (intVec 6 e.val) i) ⟨j.val, hj⟩ ⦄ := by
  rw [Flurry.small_iff] at h
  unfold blame.energy_at_root blame.energy_at_root_loop
  rw [K_val]
  simp only [part_intVec]
  rw [Fin.sum_univ_eq_sum_range (fun k => Nilas.sizeAtRoot (vals e.val[k]!) ⟨j.val, hj⟩) 6]
  refine index_loop _ (fun i (n : U64) => n.val ≤ (2 ^ 61 + 2 ^ 33) * i ∧
    n.val = ∑ k ∈ range i, Nilas.sizeAtRoot (vals e.val[k]!) ⟨j.val, hj⟩) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' n hi e' ⟨h1, h2⟩
    have hi' : i.val < 6 := by simpa using hi
    simp only [blame.energy_at_root_loop.body, e', bind_tc_ok]
    step with read_spec as ⟨p, ep⟩
    step with at_root_spec p j (ep ▸ h _ hi') hj as ⟨s, es, bs⟩
    have : n.val + s.val ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨t, et⟩
    exact ⟨_, rfl, by omega, by rw [sum_range_succ, ← h2, ← ep, ← es]; exact et⟩
  · rintro it it' n e' ⟨-, h2⟩
    simp only [blame.energy_at_root_loop.body, e', bind_tc_ok]
    exact ⟨_, rfl, h2⟩

/-- The charge of a challenge of at most 49 signs. -/
theorem charge_light {s : Fin 256 → ℤ} (h : ∑ k, (s k).natAbs ≤ 49) (j : Fin 128) : charge s j ≤ 2 ^ 45 := by
  have part : ∀ f : Fin 256 → ℕ, (∑ k, s k * cosTab (f k)).natAbs ≤ 49 * 65536 := fun f =>
    calc (∑ k, s k * cosTab (f k)).natAbs ≤ ∑ k, (s k * cosTab (f k)).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ k, (s k).natAbs * 65536 := sum_le_sum fun k _ => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (cosTab_bound _)
      _ ≤ 49 * 65536 := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ h
  have a : ((re s j).natAbs + 25) ^ 2 ≤ (49 * 65536 + 25) ^ 2 := Nat.pow_le_pow_left (Nat.add_le_add_right (part _) _) 2
  have b : ((im s j).natAbs + 25) ^ 2 ≤ (49 * 65536 + 25) ^ 2 := Nat.pow_le_pow_left (Nat.add_le_add_right (part _) _) 2
  exact (Nat.add_le_add a b).trans (by norm_num)

theorem root_factor_spec : suite.ROOT_FACTOR ⦃ r => r.val = 147 * 128 ⦄ := by
  unfold suite.ROOT_FACTOR
  have : (147#u64).val * (128#u64).val ≤ U64.max := by rw [U64.max_eq]; decide
  step as ⟨r, er⟩
  exact er

@[step] theorem flat_spec (w : params.Row) (c : Words) (e : IntsK) (hc : ∑ k, (signs c k).natAbs ≤ 49)
    (h : Small (2 ^ 22) 6 e.val) : blame.flat w c e ⦃ b => b = true ↔
      ∀ j, ∑ i, Nilas.sizeAtRoot (_root_.Nilas.part (intVec 6 e.val) i) j ≤
        147 * 128 * (w.v0.val + w.vs.val * ((ShortLived.charge (signs c) j + (2 ^ 32 - 1)) / 2 ^ 32)) ⦄ := by
  unfold blame.flat blame.flat_loop
  step as ⟨cost, hcost⟩
  refine spec_mono (all_loop _ (fun j => ∀ hj : j < 128, ∑ i, Nilas.sizeAtRoot (_root_.Nilas.part (intVec 6 e.val) i) ⟨j, hj⟩ ≤
    147 * 128 * (w.v0.val + w.vs.val * ((ShortLived.charge (signs c) ⟨j, hj⟩ + (2 ^ 32 - 1)) / 2 ^ 32)))
    _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro j it it' x _ hj e'
    have hj' : j.val < 128 := by simpa using hj
    simp only [blame.flat_loop.body, e', bind_tc_ok]
    step with read_spec as ⟨i, ei⟩
    have vi : i.val = charge (signs c) ⟨j.val, hj'⟩ := by rw [ei]; exact hcost ⟨j.val, hj'⟩
    have bi := charge_light hc ⟨j.val, hj'⟩
    have : i.val + 4294967295 ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨i1, e1⟩
    step as ⟨wt, ewt, _⟩
    have vw : wt.val = (i.val + (2 ^ 32 - 1)) / 2 ^ 32 := by rw [ewt, Nat.shiftRight_eq_div_pow, e1]; rfl
    step with energy_at_root_spec e j h hj' as ⟨s, es⟩
    step as ⟨v0, ev0⟩
    step as ⟨vs, evs⟩
    have vv0 : v0.val = w.v0.val := by rw [ev0]; simp
    have vvs : vs.val = w.vs.val := by rw [evs]; simp
    have b0 : v0.val ≤ 2 ^ 32 := by rw [vv0]; scalar_tac
    have bs : vs.val * wt.val ≤ 2 ^ 32 * (2 ^ 13 + 1) := Nat.mul_le_mul (by rw [vvs]; scalar_tac) (by omega)
    have : vs.val * wt.val ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨i5, e5⟩
    have : v0.val + i5.val ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨i6, e6⟩
    step with root_factor_spec as ⟨i7, e7⟩
    have : i7.val * i6.val ≤ U64.max := by rw [U64.max_eq, e7]; omega
    step as ⟨i8, e8⟩
    have v8 : i8.val = 147 * 128 * (w.v0.val + w.vs.val * ((ShortLived.charge (signs c) ⟨j.val, hj'⟩ + (2 ^ 32 - 1)) / 2 ^ 32)) := by
      rw [e8, e7, e6, e5, vv0, vvs, vw, vi, charge_eq]
    split
    · refine (spec_ok _).2 ⟨_, rfl, iff_of_false (by simp) fun k => ?_⟩
      have := k.2 hj'; rw [← es, ← v8] at this; scalar_tac
    · refine (spec_ok _).2 ⟨_, rfl, (and_iff_left fun _ => ?_).symm⟩
      rw [← es, ← v8]; scalar_tac
  · intro it it' x e'
    simp [blame.flat_loop.body, e']
  · rw [hb]
    exact ⟨fun k j => k.2 j.val (by simp) j.isLt j.isLt, fun k => ⟨rfl, fun j _ _ hj => k ⟨j, hj⟩⟩⟩

theorem Small.wider {m m' n : ℕ} {v : List Ints} (h : Small m n v) (l : m ≤ m') : Small m' n v := fun i hi => (h i hi).trans_le l

@[step] theorem plausible_spec (w : params.Row) (c : Words) (z : IntsL) (e : IntsK) (hc : ∑ k, (signs c k).natAbs ≤ 49)
    (hz : Small (2 ^ 23) 5 z.val) (he : Small (2 ^ 22) 6 e.val) : blame.plausible w c z e ⦃ b =>
      b = true ↔ Nilas.Plausible (boundsOf w) (signs c) (intVec 5 z.val) (intVec 6 e.val) ⦄ := by
  unfold blame.plausible Nilas.Plausible boundsOf
  dsimp only
  step as ⟨b, hb⟩
  split
  · next t =>
    step with short_second_spec w e (he.wider (by norm_num)) as ⟨b1, hb1⟩
    split
    · next t1 =>
      refine spec_mono (flat_spec w c e hc he) fun r hr => ?_
      rw [hr]
      exact ⟨fun k => ⟨hb.1 t, (hb1.1 t1).1, (hb1.1 t1).2, k⟩, fun k => k.2.2.2⟩
    · next t1 => exact (spec_ok _).2 (iff_of_false (by simp) fun k => t1 (hb1.2 ⟨k.2.1, k.2.2.1⟩))
  · next t => exact (spec_ok _).2 (iff_of_false (by simp) fun k => t (hb.2 k.1))

/-! ## The gap -/

theorem red_of_within {p : Words} (h : Within q 1 [p]) : Refine.Mldsa.Red p := within_one.1 h
theorem modpm_q (x : Fq) : modpm x.val q = x.valMinAbs := by
  have := congrFun (Fips204.flat_centre (n := 1) (Vector.replicate 1 (Vector.replicate 256 x))) 0
  simpa [Fips204.flat, Fips204.centre, centred] using this

theorem centred_words (p : Words) (h : Within q 1 [p]) :
    mldsa.ring.centred p ⦃ r => intVec 1 [r] = centred (modQ 1 [p]) ⦄ := by
  refine spec_mono (Refine.Mldsa.centred_spec p (red_of_within h)) fun r hr => funext fun k => ?_
  have hk : k.val < 256 := k.isLt
  have := congrArg (·[k.val]) hr
  simp only [Refine.Mldsa.si, Refine.Mldsa.centre1, Refine.Mldsa.rq, Vector.getElem_ofFn, Vector.getElem_map] at this
  rw [intVec_one, this, centred, modQ_one, modpm_q]

theorem multiply_words (c p : Words) (s : Fin 256 → ℤ) (hc : Within q 1 [c]) (hs : ∀ k, (coeffs c k : Fq) = s k)
    (h : Within q 1 [p]) : mldsa.ring.multiply c p ⦃ r => Within q 1 [r] ∧ modQ 1 [r] = scale s (modQ 1 [p]) ⦄ := by
  refine spec_mono (Refine.Mldsa.multiply_spec c p (red_of_within hc) (red_of_within h)) fun r hr =>
    ⟨within_one.2 hr.1, funext fun k => ?_⟩
  have hk : k.val < 256 := k.isLt
  have := congrArg (·[k.val]) hr.2
  simp only [Refine.Mldsa.rq, Fips204.ringProduct, Fin.getElem_fin, Vector.getElem_ofFn] at this
  rw [modQ_one, this, scale, ringMul]
  have e : k.modNat = ⟨k.val, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  refine sum_congr rfl fun x _ => ?_
  rw [e, modQ_one, ← hs]
  have d : k.divNat.val = 0 := by have := k.divNat.isLt; omega
  simp only [finProdFinEquiv_apply_val, d, Nat.mul_zero, Nat.add_zero, coeffs]

@[step] theorem gap_spec (m : mldsa.ring.Matrix) (A : Mat) (w t : WordsK) (g : U16) (c : Words) (s : Fin 256 → ℤ) (z : IntsL)
    (hm : IsMat m A) (hw : Within q 6 w.val) (ht : Within q 6 t.val) (hg : g.val < 512) (hc : Within q 1 [c])
    (hs : ∀ k, (coeffs c k : Fq) = s k) (hz : Small q 5 z.val) : blame.gap m w g c t z ⦃ e =>
      intVec 6 e.val = Nilas.gap A (modQ 6 w.val) (g.val : ZMod 512) s (modQ 6 t.val) (intVec 5 z.val) ⦄ := by
  obtain ⟨B, hB, hA⟩ := hm
  rw [Flurry.small_iff] at hz
  rw [within_iff] at hw ht
  unfold blame.gap blame.gap_loop0 blame.gap_loop1
  rw [K_val, L_val]
  refine spec_bind (fill_loop _ (fun i w => Within q 1 [w] ∧ modQ 1 [w] = modq (intVec 1 [z.val[i]!])) _ _ _
    (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro i it it' y _ hi e _ _
    have hi' : i.val < 5 := by simpa using hi
    simp only [blame.gap_loop0.body, e, bind_tc_ok]
    step with read_spec as ⟨p, ep⟩
    step with Flurry.lifted_spec p (ep ▸ hz _ hi') as ⟨x, x1, x2⟩
    step as ⟨u, eu⟩
    exact ⟨x, x1, by rw [x2, ep], by rw [eu]⟩
  · intro it it' y e
    simp [blame.gap_loop0.body, e]
  have ev : modQ 5 v.val = modq (intVec 5 z.val) := polyOf_ext fun k => by
    rw [polyOf_modQ, polyOf_modq, polyOf_intVec]; exact (hv.1 k (by simp) k.isLt).2
  step as ⟨y, es⟩
  have es' : y.val = v.val := by rw [es]; simp
  step as ⟨s1, back, es1, eb⟩
  have l1 : s1.val.length = 6 := by rw [es1]; simp
  step with Refine.Mldsa.times_spec m B y s1 hB
    ⟨by rw [es']; simp, fun i hi => by rw [es']; exact within_one.1 (hv.1 i (by simp) hi).1⟩ (by rw [l1]) as ⟨s2, r1, r2, r3⟩
  have eo : (back s2).val = s2.val := by rw [eb]; exact Array.from_slice_val _ _ (by rw [r3.1, l1]; rfl)
  have ea : modQ 6 s2.val = A.app (modq (intVec 5 z.val)) := by
    rw [← flat_vq, r2, Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector, flat_vq, es', ev]
    funext c
    refine Finset.sum_congr rfl fun j _ => congrArg (fun a => ringMul a _ j c.modNat) (funext fun k => ?_)
    rw [hA]
    simp only [Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
  refine spec_mono (fill_loop _ (fun i x => intVec 1 [x] =
    centred (rot (g.val : ZMod 512) (modQ 1 [w.val[i]!]) + scale s (modQ 1 [t.val[i]!]) - modQ 1 [s2.val[i]!])) _ _ _
    (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' x _ hi e _ _
    have hi' : i.val < 6 := by simpa using hi
    simp only [blame.gap_loop1.body, e, bind_tc_ok]
    step with read_spec as ⟨a, ea'⟩
    step with rotate_spec a g (ea' ▸ hw _ hi') hg as ⟨x0, x01, x02⟩
    step with read_spec as ⟨a1, ea1⟩
    step with multiply_words c a1 s hc hs (ea1 ▸ ht _ hi') as ⟨a2, a21, a22⟩
    step with Flurry.add_assign_spec x0 a2 x01 a21 as ⟨x1, x11, x12⟩
    step with read_spec as ⟨a3, ea3⟩
    rw [eo] at ea3
    step with Flurry.sub_assign_spec x1 a3 x11 (ea3 ▸ within_one.2 (r1.2 _ hi')) as ⟨x2, x21, x22⟩
    step with centred_words x2 x21 as ⟨a4, ea4⟩
    step as ⟨u, eu⟩
    exact ⟨a4, by rw [ea4, x22, x12, x02, a22, ea', ea1, ea3], by rw [eu]⟩
  · intro it it' x e
    simp [blame.gap_loop1.body, e]
  refine polyOf_ext fun k => ?_
  rw [polyOf_intVec, hr.1 k (by simp) k.isLt, Nilas.gap, ← ea, ← polyOf_modQ, ← polyOf_modQ, ← polyOf_modQ, ← polyOf_rot,
    ← polyOf_scale]
  rfl

theorem blames : Blames := ⟨gap_spec, plausible_spec⟩

end Refine.Nilas
