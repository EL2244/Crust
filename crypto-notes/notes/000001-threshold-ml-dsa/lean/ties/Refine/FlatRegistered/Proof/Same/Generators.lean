-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Abs
import Refine.FlatRegistered.Proof.Own.Sizes
import Refine.Flat.Proof.Math.Leaves
import Refine.Flat.Proof.Loops
import Rust.FlatVerifyRegistered.Funs.LinkPlain
/-! # Tables of powers, roots and bases -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Rust (range_loop index_loop)

/-- The windows of the base g. -/
abbrev Windows (v : List e.E) (g : L) : Prop := Pt IsL v (256 * 11) fun i => g ^ (i % 256 * 256 ^ (i / 256))

theorem array_get {T : Type} [Inhabited T] {n : Usize} (a : Array T n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by rw [index_eq a i h, WP.spec_ok]

theorem window_spec (t : alloc.vec.Vec e.E) (g : e.E) {n : ℕ} {p : ℕ → L} (ht : Pt IsL t.val n p) (hn : n ≤ 2 ^ 20) :
    link.plain.window t g ⦃ x t' => toL x = toL g ^ 256 ∧
      Pt IsL t'.val (n + 256) fun i => if i < n then p i else toL g ^ (i - n) ⦄ := by
  unfold link.plain.window link.plain.window_loop
  step as ⟨one, h1⟩
  refine range_loop _ 256 (fun i (s : alloc.vec.Vec e.E × e.E) => toL s.2 = toL g ^ i ∧
    Pt IsL s.1.val (n + i) fun j => if j < n then p j else toL g ^ (j - n)) _ _ _ rfl (by simp)
    ⟨by simp [h1], ht.congr fun j hj => (if_pos hj).symm⟩ ?_ ?_
  · rintro i it it' ⟨v, x⟩ hi h ⟨hx, hv⟩
    simp only [link.plain.window_loop.body, h, bind_tc_ok]
    have : v.val.length < Usize.max := by have := hv.1; scalar_tac
    step as ⟨w, hw⟩
    step as ⟨z, hz⟩
    refine ⟨(w, z), rfl, by rw [hz, hx, pow_succ], ?_⟩
    rw [hw]
    refine (hv.push hx).congr fun j _ => ?_
    rw [Function.update_apply]
    split
    · subst j; simp
    · rfl
  · rintro it ⟨v, x⟩ h hx
    simp only [link.plain.window_loop.body, h, bind_tc_ok]
    exact ⟨(x, v), rfl, hx⟩

theorem WINDOWS_val : link.plain.WINDOWS.val = 11 := by simp [link.plain.WINDOWS]

theorem windows_spec (η : e.E) : link.plain.table η ⦃ t => Windows t.val (toL η) ⦄ := by
  unfold link.plain.table link.plain.table_loop
  have := WINDOWS_val
  step as ⟨c, hc⟩
  refine range_loop _ 11 (fun w (s : alloc.vec.Vec e.E × e.E) => toL s.2 = toL η ^ 256 ^ w ∧
    Pt IsL s.1.val (256 * w) fun i => toL η ^ (i % 256 * 256 ^ (i / 256))) _ _ _ WINDOWS_val (by simp)
    ⟨by simp, Pt.nil⟩ ?_ ?_
  · rintro i it it' ⟨v, x⟩ hi h ⟨hx, hv⟩
    simp only [link.plain.table_loop.body, h, bind_tc_ok]
    step with window_spec v x hv (by omega) as ⟨y, w, hy, hw⟩
    refine ⟨(w, y), rfl, by rw [hy, hx, ← pow_mul, pow_succ], hw.congr fun j hj => ?_⟩
    split
    · rfl
    · rw [hx, ← pow_mul, show j / 256 = i.val by omega, show j % 256 = j - 256 * i.val by omega, Nat.mul_comm]
  · rintro it ⟨v, x⟩ h hx
    simp only [link.plain.table_loop.body, h, bind_tc_ok]
    exact ⟨v, rfl, hx.2⟩

theorem row_words_spec : link.ROW_WORDS ⦃ r => r.val = dq + dp ⦄ := by
  unfold link.ROW_WORDS
  have := fq_DEGREE; have := fp_DEGREE; have := dq_range; have := dp_range
  step as ⟨r, hr⟩
  omega

theorem generators_of_spec {R : Type} (rn : run.Runner R) (eta : Array e.E nRow) (dig : Bool) (r : R) {η : ℕ → L}
    (h : ∀ t < dq + if dig then dp else 0, toL eta.val[t]! = η t) :
    link.plain.Generators.of rn eta dig r ⦃ g => GenIs g (dq + if dig then dp else 0) η ∧ g.eta = eta ⦄ := by
  unfold link.plain.Generators.of link.plain.Generators.of_loop
  have hc : (if dig then link.ROW_WORDS else ok fq.DEGREE) ⦃ c => c.val = dq + if dig then dp else 0 ⦄ := by
    cases dig
    · simpa using fq_DEGREE
    · simpa using row_words_spec
  have hd : (dq + if dig then dp else 0) ≤ nRow.val := by rw [nRow_val]; split <;> omega
  generalize (dq + if dig then dp else 0) = d at *
  have hs : d ≤ 14 := by have := nRow_val; have := dq_range; have := dp_range; omega
  refine WP.spec_bind hc fun c hc => ?_
  refine WP.spec_bind (range_loop _ d (fun i (s : alloc.vec.Vec (alloc.vec.Vec e.E)) =>
    Pt (fun v g => Windows v.val g) s.val i η) (fun s => Pt (fun v g => Windows v.val g) s.val d η) _ _ hc (by simp) Pt.nil ?_ ?_) ?_
  · intro i it it' v hi e hv
    simp only [link.plain.Generators.of_loop.body, e, bind_tc_ok]
    step with array_get eta i (by omega) as ⟨x, hx⟩
    step with windows_spec as ⟨t, ht⟩
    rw [hx] at ht
    have : v.val.length < Usize.max := by have := hv.1; scalar_tac
    step as ⟨w, hw⟩
    refine ⟨w, rfl, ?_⟩
    rw [hw]
    exact (hv.push (h i hi ▸ ht)).congr fun j _ => by rw [Function.update_eq_self]
  · intro it v e hv
    simp only [link.plain.Generators.of_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv⟩
  · intro v hv
    exact (WP.spec_ok _).2 ⟨hv, rfl⟩

theorem times_power_spec (x : e.E) (t : Slice e.E) (first : Usize) (k : U64) (n : Usize) {g : L} (ht : Windows t.val g)
    (h1 : first.val + n.val ≤ 11) (h2 : n.val ≤ 8) :
    link.plain.times_power x t first k n ⦃ r => toL r = toL x * g ^ (k.val % 256 ^ n.val * 256 ^ first.val) ⦄ := by
  unfold link.plain.times_power link.plain.times_power_loop
  refine range_loop _ n.val (fun w y => toL y = toL x * g ^ (k.val % 256 ^ w * 256 ^ first.val)) _ _ _ rfl (by simp)
    (by simp [Nat.mod_one]) ?_ ?_
  · intro w it it' y hw e hy
    simp only [link.plain.times_power_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have b4 : i4.val = k.val / 256 ^ w.val % 256 := by
      rw [hi4, UScalar.val_and, hi3, hi2, Nat.shiftRight_eq_div_pow, pow_mul]
      exact Nat.and_two_pow_sub_one_eq_mod _ 8
    have b5 : i4.val < 256 := b4 ▸ Nat.mod_lt _ (by norm_num)
    step as ⟨i5, hi5⟩
    have b6 : i5.val = i4.val := by
      rw [hi5, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (b5.trans_le (by cases System.Platform.numBits_eq <;> simp [*]))
    step as ⟨i6, hi6⟩
    step with slice_get ht i6 (by omega) as ⟨u, hu⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [hz, hy, hu, mul_assoc, ← pow_add, show i6.val % 256 = i4.val by omega, show i6.val / 256 = first.val + w.val by omega,
      b4, Nat.mod_pow_succ, pow_add]
    congr 2
    ring
  · intro it y e hy
    simp only [link.plain.times_power_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy⟩

variable {g : link.plain.Generators} {d : ℕ} {η : ℕ → L}

theorem table_get (hg : GenIs g d η) (t : Usize) (ht : t.val < d) :
    g.tables.index_usize t ⦃ v =>
      Windows (alloc.vec.Vec.deref v).val (η t.val) ⦄ := by
  have hl : t.val < g.tables.val.length := by have := hg.1; scalar_tac
  step as ⟨v, hv⟩
  have := hg.2 t ht
  rw [getElem!_pos g.tables.val t.val hl] at this
  simpa [hv] using this

theorem gen_low_spec (hg : GenIs g d η) (hd : d ≤ dq + dp) (row : Array U64 nRow) :
    g.low row ⦃ r => toL r = ∏ t ∈ range d, η t ^ row.val[t]!.val ⦄ := by
  unfold link.plain.Generators.low link.plain.Generators.low_loop
  step as ⟨one, h1⟩
  refine range_loop _ d (fun i y => toL y = ∏ t ∈ range i, η t ^ row.val[t]!.val) _ _ _ (by simpa using hg.1) (by simp)
    (by simp [h1]) ?_ ?_
  · intro t it it' y ht e hy
    simp only [link.plain.Generators.low_loop.body, e, bind_tc_ok]
    step with table_get hg t ht as ⟨v, hv⟩
    step with array_get row t (by rw [nRow_val]; omega) as ⟨k, hk⟩
    step with times_power_spec y _ 0#usize k 8#usize hv (by simp) (by simp) as ⟨z, hz⟩
    subst hk
    refine ⟨z, rfl, ?_⟩
    rw [hz, hy, prod_range_succ, Nat.mod_eq_of_lt (show _ < 256 ^ 8 from (row.val[t.val]!).hBounds)]
    simp
  · intro it y e hy
    simp only [link.plain.Generators.low_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy⟩

theorem gen_high_spec (hg : GenIs g d η) (h0 : dq ≤ d) (hd : d ≤ dq + dp) (x : e.E) (above : Array U64 nP) :
    g.high x above ⦃ r => toL r = toL x *
      ∏ t ∈ range d, η t ^ if dq ≤ t then 2 ^ 64 * (above.val[t - dq]!.val % 2 ^ 24) else 0 ⦄ := by
  unfold link.plain.Generators.high link.plain.Generators.high_loop
  have hq := fq_DEGREE
  have hw := WINDOWS_val
  refine range_loop _ d (fun i y => dq ≤ i ∧ toL y = toL x *
    ∏ t ∈ range i, η t ^ if dq ≤ t then 2 ^ 64 * (above.val[t - dq]!.val % 2 ^ 24) else 0) _ _ _ (by simpa using hg.1)
    (by simpa [hq] using h0) ⟨hq.ge, ?_⟩ ?_ ?_
  · rw [prod_eq_one fun t ht => by rw [if_neg (by have := mem_range.1 ht; dsimp only at this; omega), pow_zero], mul_one]
  · intro t it it' y ht e ⟨hq', hy⟩
    simp only [link.plain.Generators.high_loop.body, e, bind_tc_ok]
    step with table_get hg t ht as ⟨v, hv⟩
    step as ⟨i, hi⟩
    step with array_get above i (by rw [nP_val]; omega) as ⟨k, hk⟩
    step as ⟨n, hn⟩
    step with times_power_spec y _ 8#usize k n hv (by simp; omega) (by omega) as ⟨z, hz⟩
    subst hk
    refine ⟨z, rfl, by omega, ?_⟩
    rw [hz, hy, prod_range_succ, if_pos hq', mul_assoc, show n.val = 3 by omega, show i.val = t.val - dq by omega, Nat.mul_comm]
    rfl
  · intro it y e hy
    simp only [link.plain.Generators.high_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, hy.2⟩

/-- The exponent of base t in the root of row y: its word, and the high bits if the row has them. -/
def exponent (rows : List (Array U64 nRow)) (above : List (Array U64 nP)) (y t : ℕ) : ℕ :=
  rows[y]!.val[t]!.val + if y < above.length ∧ dq ≤ t then 2 ^ 64 * (above[y]!.val[t - dq]!.val % 2 ^ 24) else 0

theorem generators_root_spec (hg : GenIs g d η) (h0 : dq ≤ d) (hd : d ≤ dq + dp) (rows : Slice (Array U64 nRow))
    (above : Slice (Array U64 nP)) (y : Usize) (hy : y.val < rows.length) :
    g.root rows above y ⦃ r => toL r = ∏ t ∈ range d, η t ^ exponent rows.val above.val y.val t ⦄ := by
  unfold link.plain.Generators.root
  step as ⟨a, ha⟩
  step with gen_low_spec hg hd as ⟨low, hl⟩
  have ea : a = rows.val[y.val]! := by rw [ha, getElem!_pos]
  split
  · have hb : y.val < above.val.length := by scalar_tac
    step as ⟨b, hb'⟩
    have eb : b = above.val[y.val]! := by rw [hb', getElem!_pos]
    refine WP.spec_mono (gen_high_spec hg h0 hd low b) fun r hr => ?_
    rw [hr, hl, ← prod_mul_distrib]
    exact prod_congr rfl fun t _ => by simp only [exponent, hb, true_and, pow_add, ea, eb]
  · have hb : ¬ y.val < above.val.length := by scalar_tac
    rw [WP.spec_ok, hl]
    exact prod_congr rfl fun t _ => by simp only [exponent, hb, false_and, if_false, Nat.add_zero, ea]

theorem roots_spec {R : Type} (rn : run.Runner R) (hg : GenIs g d η) (h0 : dq ≤ d) (hd : d ≤ dq + dp)
    (rows : Slice (Array U64 nRow)) (above : Slice (Array U64 nP)) (r : R) :
    link.plain.Generators.roots rn g rows above r ⦃ v =>
      Pt IsL v.val rows.length fun y => ∏ t ∈ range d, η t ^ exponent rows.val above.val y t ⦄ := by
  unfold link.plain.Generators.roots link.plain.Generators.roots_loop
  refine range_loop _ rows.length (fun i (v : alloc.vec.Vec e.E) =>
    Pt IsL v.val i fun y => ∏ t ∈ range d, η t ^ exponent rows.val above.val y t) _ _ _ (by simp) (by simp) Pt.nil ?_ ?_
  · intro y it it' v hy e hv
    simp only [link.plain.Generators.roots_loop.body, e, bind_tc_ok]
    step with generators_root_spec hg h0 hd rows above y hy as ⟨z, hz⟩
    have : v.val.length < Usize.max := by have := hv.1; scalar_tac
    step as ⟨w, hw⟩
    refine ⟨w, rfl, ?_⟩
    rw [hw]
    exact (hv.push hz).congr fun j _ => by rw [Function.update_eq_self]
  · intro it v e hv
    simp only [link.plain.Generators.roots_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv⟩
theorem exponent_nil (rows : List (Array U64 nRow)) (y t : ℕ) : exponent rows [] y t = rows[y]!.val[t]!.val := by
  simp [exponent]
theorem roots_rows_spec {R : Type} (rn : run.Runner R) (hg : GenIs g d η) (h0 : dq ≤ d) (hd : d ≤ dq + dp)
    (rows : Slice (Array U64 nRow)) (above : Slice (Array U64 nP)) (ha : above.val = []) (r : R) {count : ℕ} {V : ℕ → ℕ → ℕ}
    (hr : RowsIs rows.val count V) :
    link.plain.Generators.roots rn g rows above r ⦃ v => Pt IsL v.val count fun y => ∏ t ∈ range d, η t ^ V y t ⦄ := by
  refine WP.spec_mono (roots_spec rn hg h0 hd rows above r) fun v hv => ?_
  rw [← hr.1]
  refine hv.congr fun y hy => prod_congr rfl fun t ht => ?_
  rw [ha, exponent_nil, hr.2 y (hr.1 ▸ hy) t ((mem_range.1 ht).trans_le hd)]

theorem ring_base_spec (hg : GenIs g d η) (h0 : dq ≤ d) {f : fq.F} {y : Fq} (hf : IsF f y) :
    g.ring_base f ⦃ r => toL r = baseOf A η 0 y ⦄ := by
  unfold link.plain.Generators.ring_base link.plain.Generators.ring_base_loop
  step as ⟨one, h1⟩
  refine range_loop _ dq (fun i (s : fq.F × e.E) => s.1 = f ∧ toL s.2 = ∏ t ∈ range i, η (0 + t) ^ A.coord y t) _ _ _
    fq_DEGREE (by simp) ⟨rfl, by simp [h1]⟩ ?_ ?_
  · rintro t it it' ⟨_, x⟩ ht e ⟨rfl, hx⟩
    simp only [link.plain.Generators.ring_base_loop.body, e, bind_tc_ok]
    step with table_get hg t (by omega) as ⟨v, hv⟩
    step with F_index _ t ht as ⟨u, hu⟩
    simp only [lift, bind_tc_ok]
    generalize hk : core.convert.num.FromU64U32.from u = k
    step with times_power_spec x _ 0#usize k 3#usize hv (by simp) (by simp) as ⟨z, hz⟩
    refine ⟨(_, z), rfl, rfl, ?_⟩
    have ek : k.val = A.coord y t.val := by rw [hf.coord ht, ← hu, ← hk]; simp
    have := hf.2 t ht
    rw [hz, hx, prod_range_succ, Nat.zero_add, ← ek, Nat.mod_eq_of_lt (by rw [ek, hf.coord ht]; exact this.trans (by decide))]
    simp
  · rintro it ⟨_, x⟩ e ⟨rfl, hx⟩
    simp only [link.plain.Generators.ring_base_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, hx⟩

theorem digest_base_spec (hg : GenIs g d η) (h0 : dq + dp ≤ d) {f : fp.Fp} {y : Fp} (hf : IsG f y) :
    g.digest_base f ⦃ r => toL r = baseOf B η dq y ⦄ := by
  unfold link.plain.Generators.digest_base link.plain.Generators.digest_base_loop
  step as ⟨one, h1⟩
  have hq := fq_DEGREE
  have := dq_range
  have := dp_range
  refine range_loop _ dp (fun i (s : fp.Fp × e.E) => s.1 = f ∧ toL s.2 = ∏ t ∈ range i, η (dq + t) ^ B.coord y t) _ _ _
    fp_DEGREE (by simp) ⟨rfl, by simp [h1]⟩ ?_ ?_
  · rintro t it it' ⟨_, x⟩ ht e ⟨rfl, hx⟩
    simp only [link.plain.Generators.digest_base_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step with table_get hg i (by omega) as ⟨v, hv⟩
    step with Fp_index _ t ht as ⟨k, hk⟩
    step with times_power_spec x _ 0#usize k 6#usize hv (by simp) (by simp) as ⟨z, hz⟩
    refine ⟨(_, z), rfl, rfl, ?_⟩
    have ek : k.val = B.coord y t.val := by rw [hf.coord ht, hk]
    have := hf.2 t ht
    rw [hz, hx, prod_range_succ, hi, hq, ← ek, Nat.mod_eq_of_lt (by rw [ek, hf.coord ht]; exact this.trans (by decide))]
    simp
  · rintro it ⟨_, x⟩ e ⟨rfl, hx⟩
    simp only [link.plain.Generators.digest_base_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, hx⟩

theorem pt_index {α β : Type} [Inhabited α] {R : α → β → Prop} {v : Slice α} {n : ℕ} {p : ℕ → β} (h : Pt R v.val n p)
    (i : Usize) (hi : i.val < n) : v.index_usize i ⦃ x => R x (p i.val) ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl

theorem ring_bases_spec (hg : GenIs g d η) (h0 : dq ≤ d) {w : fq.F} {y : Fq} (hw : IsF w y) (en : Slice fq.F) {n : ℕ}
    {p : ℕ → Fq} (he : Pt IsF en.val n p) (c : Usize) (hc : c.val ≤ n) :
    g.ring_bases w en c ⦃ v => Pt IsL v.val c.val fun x => baseOf A η 0 (y * p x) ⦄ := by
  unfold link.plain.Generators.ring_bases link.plain.Generators.ring_bases_loop
  refine range_loop _ c.val (fun i (v : alloc.vec.Vec e.E) => Pt IsL v.val i fun x => baseOf A η 0 (y * p x)) _ _ _ rfl
    (by simp) Pt.nil ?_ ?_
  · intro x it it' v hx e hv
    simp only [link.plain.Generators.ring_bases_loop.body, e, bind_tc_ok]
    step with pt_index he x (by omega) as ⟨f, hf⟩
    step with fq_mul_spec hw hf as ⟨f1, hf1⟩
    step with ring_base_spec hg h0 hf1 as ⟨z, hz⟩
    have : v.val.length < Usize.max := by have := hv.1; scalar_tac
    step as ⟨u, hu⟩
    refine ⟨u, rfl, ?_⟩
    rw [hu]
    exact (hv.push hz).congr fun j _ => by rw [Function.update_eq_self]
  · intro it v e hv
    simp only [link.plain.Generators.ring_bases_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv⟩

theorem digest_bases_spec (hg : GenIs g d η) (h0 : dq + dp ≤ d) {w : fp.Fp} {y : Fp} (hw : IsG w y) (en : Slice fp.Fp) {n : ℕ}
    {p : ℕ → Fp} (he : Pt IsG en.val n p) (c : Usize) (hc : c.val ≤ n) :
    g.digest_bases w en c ⦃ v => Pt IsL v.val c.val fun x => baseOf B η dq (y * p x) ⦄ := by
  unfold link.plain.Generators.digest_bases link.plain.Generators.digest_bases_loop
  refine range_loop _ c.val (fun i (v : alloc.vec.Vec e.E) => Pt IsL v.val i fun x => baseOf B η dq (y * p x)) _ _ _ rfl
    (by simp) Pt.nil ?_ ?_
  · intro x it it' v hx e hv
    simp only [link.plain.Generators.digest_bases_loop.body, e, bind_tc_ok]
    step with pt_index he x (by omega) as ⟨f, hf⟩
    step with fp_mul_spec hw hf as ⟨f1, hf1⟩
    step with digest_base_spec hg h0 hf1 as ⟨z, hz⟩
    have : v.val.length < Usize.max := by have := hv.1; scalar_tac
    step as ⟨u, hu⟩
    refine ⟨u, rfl, ?_⟩
    rw [hu]
    exact (hv.push hz).congr fun j _ => by rw [Function.update_eq_self]
  · intro it v e hv
    simp only [link.plain.Generators.digest_bases_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv⟩

end Refine.FlatRegistered.Code
