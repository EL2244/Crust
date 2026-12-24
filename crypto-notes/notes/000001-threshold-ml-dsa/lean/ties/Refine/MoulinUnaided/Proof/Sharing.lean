import Refine.MoulinUnaided.Statement.Keying
import Refine.MoulinUnaided.Proof.Scalar
import Refine.MoulinUnaided.Proof.Differences
/-! # src/convert.rs: the steps that serve both fields -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset fwdDiff
variable {ty : UScalarTy} {I : moulin_core.field.Scalar (UScalar ty)} {m : ℕ}

theorem base_val : convert.BASE.val = 1280 := by unfold convert.BASE; rfl
theorem checks_val : convert.CHECKS.val = 21 := by unfold convert.CHECKS; rfl
theorem wide_spec : convert.WIDE ⦃ r => r.val = 1301 ⦄ := by
  unfold convert.WIDE
  have := usize_big
  exact spec_mono (Usize.add_spec (by rw [base_val, checks_val]; omega)) fun r h => by rw [h, base_val, checks_val]

theorem of_wide_spec (L : ScalarLaws I m) (h0 : 0 < m) (hm : m ≤ 2 ^ 61) {w : I128} (hw : |w.val| ≤ 2 ^ 61) :
    convert.of_wide I w ⦃ r => Word r (w.val : ZMod m) ⦄ := by
  unfold convert.of_wide
  step as ⟨i, hi⟩
  replace hi : i.val = 2 ^ 62 := by rw [hi]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  refine spec_bind L.modulus fun a ha => ?_
  refine spec_bind (U64.div_spec i (by omega)) fun d hd => ?_
  refine spec_bind L.modulus fun b hb => ?_
  have le : d.val * m ≤ 2 ^ 62 := by rw [hd, ha, hi]; exact Nat.div_mul_le_self _ _
  have ge : 2 ^ 62 < d.val * m + m := by rw [hd, ha, hi]; exact Nat.lt_div_mul_add h0
  refine spec_bind (U64.mul_spec (by rw [hb]; scalar_tac)) fun o ho => ?_
  rw [hb] at ho
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (L.reduce _) fun r hr => hr.congr ?_
  have e : ((core.num.U64.wrapping_add o (IScalar.hcast .U64 w)).val : ℤ) = o.val + w.val := by
    rw [core.num.U64.wrapping_add_val_eq, IScalar.hcast_val_eq]
    have := abs_le.1 hw
    simp only [UScalar.size, UScalarTy.numBits]
    omega
  rw [← Int.cast_natCast, e, ho]
  simp

theorem dot_spec (L : ScalarLaws I m) {a : Array I16 1280#usize} {c : Fin 1280 → ℤ} (ha : IntsAre a.val c)
    {s : Slice (UScalar ty)} {x : Fin 1280 → ZMod m} (hs : Below m s.val x) :
    convert.dot I a s ⦃ r => Word r (∑ k, (c k : ZMod m) * x k) ⦄ := by
  unfold convert.dot
  refine spec_bind L.zero fun z hz => ?_
  unfold convert.dot_loop
  refine spec_mono (sum_loop Word (fun k => (c k : ZMod m) * x k) _ (o := 0) rfl (by rw [base_val]) hz
    (fun i k it it' s y hi e hy => ?_) fun it it' s e => ?_) fun r h => h.congr (zero_add _)
  · simp only [convert.dot_loop.body, e, bind_tc_ok]
    have lt : i.val < 1280 := by omega
    have ek : (⟨i, lt⟩ : Fin 1280) = k := Fin.ext (by simpa using hi)
    refine spec_bind (ha.upto.array_index lt) fun u hu => ?_
    refine spec_bind (IScalar.cast_inBounds_spec .I64 u (by scalar_tac)) fun v hv => ?_
    refine spec_bind (L.small v) fun t ht => ?_
    refine spec_bind (hs.upto.slice_index lt) fun t1 h1 => ?_
    refine spec_bind (L.mul ht h1) fun t2 h2 => ?_
    refine spec_bind (L.add hy h2) fun t3 h3 => (spec_ok _).2 ⟨t3, rfl, h3.congr ?_⟩
    rw [hv, hu, ek]
  · simp only [convert.dot_loop.body, e, bind_tc_ok]; rfl

/-- One round of differences. -/
theorem differences_spec (L : ScalarLaws I m) {p : alloc.vec.Vec (UScalar ty)} {N w : ℕ} {g : ℕ → ZMod m}
    (hp : Upto Word (N + w) p.val fun i : Fin (N + w) => g i) {lists b : Usize} (hl : lists.val = w) (hb : b.val = N)
    {s : alloc.vec.Vec (UScalar ty)} (hs : s.val = []) :
    convert.low_degree_loop0_loop0 I ⟨0#usize, b⟩ p lists s ⦃ r => Upto Word N r.val fun i : Fin N => g (i + w) - g i ⦄ := by
  have le : N + w ≤ Usize.max := hp.1 ▸ p.property
  unfold convert.low_degree_loop0_loop0
  refine push_loop Word (fun p : alloc.vec.Vec _ => p.val) _ _ hb hs (fun i it it' s lt e hs => ?_) fun it it' s e => ?_
  · simp only [convert.low_degree_loop0_loop0.body, e, bind_tc_ok]
    by_cases w0 : w = 0
    · subst w0
      refine spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
      refine spec_bind (hp.vec_index (i := j) (by omega)) fun t ht => ?_
      refine spec_bind (hp.vec_index (i := i) (by omega)) fun t1 h1 => ?_
      refine spec_bind (L.sub ht h1) fun t2 h2 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec s t2 (by have := i.hBounds; have := b.hBounds; scalar_tac)) fun s' hs' =>
        (spec_ok _).2 ⟨s', t2, rfl, hs', h2.congr ?_⟩
      dsimp only; rw [hj, hl]
    refine spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
    refine spec_bind (hp.vec_index (i := j) (by omega)) fun t ht => ?_
    refine spec_bind (hp.vec_index (i := i) (by omega)) fun t1 h1 => ?_
    refine spec_bind (L.sub ht h1) fun t2 h2 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec s t2 (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', t2, rfl, hs', h2.congr ?_⟩
    dsimp only; rw [hj, hl]
  · simp only [convert.low_degree_loop0_loop0.body, e, bind_tc_ok]; rfl

theorem rounds_spec (L : ScalarLaws I m) {n w : ℕ} {Y : ℕ → ℕ → ZMod m} {p : alloc.vec.Vec (UScalar ty)}
    (hp : Upto Word (n * w) p.val fun i : Fin (n * w) => Y (i / w) (i % w)) {lists t : Usize} (hl : lists.val = w)
    (ht : t.val ≤ n) : convert.low_degree_loop0 I ⟨0#usize, t⟩ p lists ⦃ r => Upto Word ((n - t.val) * w) r.val
      fun i : Fin ((n - t.val) * w) => (Δ_[1])^[t.val] (Y · (i % w)) (i / w) ⦄ := by
  unfold convert.low_degree_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec _) => Upto Word ((n - k) * w) r.val
    fun i : Fin ((n - k) * w) => (Δ_[1])^[k] (Y · (i % w)) (i / w)) _ _ _ _ (by simp) hp
    (fun k it it' r lt e hr => ?_) fun it it' r e hr => ?_
  · simp only [convert.low_degree_loop0.body, e, bind_tc_ok]
    have split : (n - k.val) * w = (n - (k.val + 1)) * w + w := by
      rw [show n - k.val = n - (k.val + 1) + 1 by omega]; ring
    have len : (alloc.vec.Vec.len r).val = (n - (k.val + 1)) * w + w := by rw [vec_len_val, hr.1, split]
    refine spec_bind (Usize.sub_spec (by omega)) fun a ha => ?_
    refine spec_bind (Usize.sub_spec (by omega)) fun b hb => ?_
    have hr' : Upto Word ((n - (k.val + 1)) * w + w) r.val
        fun i : Fin ((n - (k.val + 1)) * w + w) => (Δ_[1])^[k.val] (Y · (i % w)) (i / w) :=
      ⟨hr.1.trans split, fun j hj => hr.2 ⟨j, by omega⟩ (by dsimp only; omega)⟩
    refine spec_bind (differences_spec L (g := fun i => (Δ_[1])^[k.val] (Y · (i % w)) (i / w)) hr' hl (by omega) rfl)
      fun s hs => (spec_ok _).2 ⟨s, rfl, hs.1, fun j hj => (hs.2 j hj).congr ?_⟩
    have w0 : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hj
    dsimp only
    rw [Nat.add_mod_right, Nat.add_div_right _ w0, Function.iterate_succ_apply']
    rfl
  · simp only [convert.low_degree_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, hr⟩

theorem zeros_spec (L : ScalarLaws I m) [NeZero m] {N : ℕ} {g : Fin N → ZMod m} {p : alloc.vec.Vec (UScalar ty)}
    (hp : Upto Word N p.val g) : convert.low_degree_loop1 I ⟨0#usize, alloc.vec.Vec.len p⟩ p true ⦃ b => b = true ↔ ∀ j, g j = 0 ⦄ := by
  have len : (alloc.vec.Vec.len p).val = N := by rw [vec_len_val, hp.1]
  unfold convert.low_degree_loop1
  refine spec_mono (all_loop _ (fun j => ∀ h : j < N, g ⟨j, h⟩ = 0) _ _ _ (by simp) (fun i it it' x _ lt e => ?_)
    fun it it' x e => ?_) fun b hb => ?_
  · simp only [convert.low_degree_loop1.body, e, bind_tc_ok]
    rw [len] at lt
    cases x
    · exact (spec_ok _).2 ⟨false, rfl, by simp⟩
    simp only [if_true]
    refine spec_bind (hp.vec_index lt) fun t ht => ?_
    refine spec_bind L.zero fun z hz => ?_
    rw [L.eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [decide_eq_true_eq, true_and]
    constructor
    · rintro rfl _
      rw [← ht.cast, hz.cast]
    · intro h
      exact UScalar.eq_of_val_eq (by rw [ht, hz, h lt])
  · simp only [convert.low_degree_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hb, len]
    exact ⟨fun h j => h.2 j (by simp) j.isLt j.isLt, fun h => ⟨rfl, fun j _ _ _ => h _⟩⟩

theorem low_degree_spec (L : ScalarLaws I m) [Fact m.Prime] {n w : ℕ} {p : alloc.vec.Vec (UScalar ty)} {y : Fin n → Fin w → ZMod m}
    (hp : Below m p.val (flat y)) {lists t : Usize} (hl : lists.val = w) (ht : t.val ≤ n) (hn : n ≤ m) :
    convert.low_degree I p lists t ⦃ b => b = true ↔
      ∀ l, ∃ f : Polynomial (ZMod m), f.degree < t.val ∧ ∀ i : Fin n, f.eval (i.val : ZMod m) = y i l ⦄ := by
  let Y (i l : ℕ) : ZMod m := if h : i < n ∧ l < w then y ⟨i, h.1⟩ ⟨l, h.2⟩ else 0
  have hY : flat y = fun i : Fin (n * w) => Y (i / w) (i % w) := funext fun i => by
    simp only [Y]
    rw [dif_pos ⟨i.divNat.isLt, i.modNat.isLt⟩]; rfl
  unfold convert.low_degree
  refine spec_bind (rounds_spec L (Y := Y) (hY ▸ hp.upto) hl ht) fun r hr => ?_
  refine spec_mono (zeros_spec L hr) fun b hb => hb.trans ?_
  have key (l : Fin w) := diff_iff (n := n) (cast_injOn (m := m) (ht.trans hn)) (Y · l)
  constructor
  · intro h l
    obtain ⟨f, h1, h2⟩ := (key l).1 fun i hi => by
      have := h ⟨i * w + l, flat_lt (by omega) l.isLt⟩
      have w0 : 0 < w := l.pos
      dsimp only at this
      rwa [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ w0, Nat.mod_eq_of_lt l.isLt,
        Nat.div_eq_of_lt l.isLt, Nat.zero_add] at this
    exact ⟨f, h1, fun i => (h2 i i.isLt).trans (dif_pos ⟨i.isLt, l.isLt⟩)⟩
  · intro h j
    obtain ⟨f, h1, h2⟩ := h j.modNat
    refine (key j.modNat).2 ⟨f, h1, fun i hi => (h2 ⟨i, hi⟩).trans (by simp only [Y]; rw [dif_pos ⟨hi, j.modNat.isLt⟩])⟩ _ ?_
    have := j.divNat.isLt
    simp only [Fin.divNat] at this
    omega

variable [X : Ext]
theorem shifted_spec (L : ScalarLaws I m) {n : ℕ} {dealt d : Slice (UScalar ty)} {x y : Fin n → ZMod m}
    (hx : Below m (dealt.val.take n) x) (hy : Below m d.val y) : convert.shifted I dealt d ⦃ r => Below m r.val (x + y) ⦄ := by
  have len := hx.length
  have le : n ≤ Usize.max := hy.length ▸ d.property
  unfold convert.shifted convert.shifted_loop
  simp only [secret_new, bind_tc_ok]
  refine spec_mono (push_loop Word (fun p : alloc.vec.Vec _ => p.val) (x + y) _ (by simpa using hy.length) rfl
    (fun i it it' s lt e hs => ?_) fun it it' s e => ?_) fun _ h => h.below
  · simp only [convert.shifted_loop.body, e, bind_tc_ok]
    have lt' : i.val < dealt.val.length := by simp at len; omega
    step as ⟨t, ht⟩
    have h0 : Word t (x ⟨i, lt⟩) := by
      have := hx.upto.at lt
      rwa [List.getElem_take, ← ht] at this
    refine spec_bind (hy.upto.slice_index lt) fun t1 h1 => ?_
    refine spec_bind (L.add h0 h1) fun t2 h2 => ?_
    exact spec_bind (secret_push _ s t2 (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', t2, rfl, hs', h2⟩
  · simp only [convert.shifted_loop.body, e, bind_tc_ok]; rfl

theorem sharing (L : ScalarLaws I m) [Fact m.Prime] (hm : 129 ≤ m) : Sharing I m :=
  ⟨fun _ _ _ _ _ hx hy => shifted_spec L hx hy, fun _ _ _ _ _ _ hp hl ht hn => low_degree_spec L hp hl ht (hn.trans hm)⟩
end Refine.MoulinUnaided
