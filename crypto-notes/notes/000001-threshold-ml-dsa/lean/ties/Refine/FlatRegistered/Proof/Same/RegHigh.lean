-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegTree
import Refine.FlatRegistered.Proof.Same.Generators
import Refine.FlatRegistered.Proof.Same.PrimeSums
import Refine.Flat203.Proof.Math.Fields
import Refine.Flat.Proof.Steps
/-! # The high bits of the long sums -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid)
open Aggregate.Flat (cat eqR)
open Aggregate.Registered (field)
variable {P : Pub}

/-- The words as numbers, with zero past their end. -/
abbrev numbers (l : List Word) : ℕ → ℕ := fun i => (l.getD i 0).val
theorem numbers_get (w : List U64) {i : ℕ} (h : i < w.length) : numbers (wds w) i = w[i].val := by simp [numbers, wds, h]
theorem numbers_past (w : List U64) {i : ℕ} (h : w.length ≤ i) : numbers (wds w) i = 0 := by simp [numbers, wds, h]

theorem field_at_spec (w : Slice U64) (bits i : Usize) (hb : bits.val ≤ 32) (hi : bits.val * i.val / 64 < w.length)
    (hs : bits.val * i.val ≤ 2 ^ 30) :
    registered.link.field_at w bits i ⦃ r => r.val = field (numbers (wds w.val)) (bits.val * i.val) bits.val ⦄ := by
  unfold registered.link.field_at
  step as ⟨at1, h1⟩
  step as ⟨word, hw⟩
  step as ⟨at2, h2⟩
  step as ⟨sh, hsh⟩
  step as ⟨i3, h3⟩
  have hn : (if i3 < w.len then (do let i5 ← word + 1#usize; w.index_usize i5) else ok 0#u64 : Result U64) ⦃ x =>
      x.val = numbers (wds w.val) (word.val + 1) ⦄ := by
    split
    · step as ⟨j, hj⟩
      step as ⟨x, hx⟩
      rw [hx, ← hj, numbers_get]
    · rw [WP.spec_ok, numbers_past _ (by scalar_tac)]; rfl
  refine WP.spec_bind hn fun next hnext => ?_
  step as ⟨low, hlow⟩
  have hl : low.val = numbers (wds w.val) word.val := by rw [hlow, numbers_get]
  have b1 : low.val < 2 ^ 64 := low.hBounds
  have b2 : next.val < 2 ^ 64 := next.hBounds
  simp only [lift, bind_tc_ok]
  step as ⟨up, hup, _⟩
  have hup' : up.val = next.val * 2 ^ 64 := by
    rw [hup, cast128_val, Nat.shiftLeft_eq, size128]; exact Nat.mod_eq_of_lt (by omega)
  have hor := Scalar.or_high (x := UScalar.cast .U128 low) (y := up) (k := 64) (by rw [cast128_val]; exact b1) hup'
  step as ⟨dn, hdn, _⟩
  step as ⟨one, hone, _⟩
  have hp : 2 ^ bits.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hb
  have hone' : one.val = 2 ^ bits.val := by
    rw [hone, Nat.one_shiftLeft, size64]; exact Nat.mod_eq_of_lt (by omega)
  have := Nat.two_pow_pos bits.val
  step as ⟨mask, hmask⟩
  rw [Scalar.and_low (k := bits.val) (by rw [hmask, hone']), cast64_val, hdn, hor, cast128_val, Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), Flat203.Reg.field_two _ _ _ (Fin.is_lt _) (by omega), hl, hnext, hw, hsh, h1, h2]
  congr 2
  omega

theorem five_val : fp.DEGREE.val = 5 := by simp [fp.DEGREE]
/-- Row y of the high bits, which have b bits each. -/
def HighRow (l : List Word) (b y : ℕ) (r : Array U64 5#usize) : Prop := ∀ t < 5, r.val[t]!.val = field (numbers l) (b * (5 * y + t)) b
theorem high_row_spec (w : Slice U64) (bits y : Usize) (hb : 1 ≤ bits.val ∧ bits.val ≤ 32) (hy : y.val < 2 ^ 16)
    (hw : bits.val * (5 * y.val + 5) ≤ 64 * w.length) : registered.link.high_row w bits y ⦃ r => HighRow (wds w.val) bits.val y.val r ⦄ := by
  have h5 := five_val
  unfold registered.link.high_row registered.link.high_row_loop
  refine WP.spec_mono (fill_packed id _ (fun t v => v.val = field (numbers (wds w.val)) (bits.val * (5 * y.val + t)) bits.val) _ _
    (by simp [h5]) ?_ ?_) fun r h t ht => h t (by omega)
  · intro t it it' x ht e
    simp only [registered.link.high_row_loop.body, e, bind_tc_ok, id]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have e1 : j.val = 5 * y.val + t.val := by rw [hj, hi, h5]
    have e2 : bits.val * j.val < bits.val * (5 * y.val + 5) := Nat.mul_lt_mul_of_pos_left (by omega) hb.1
    have e3 : bits.val * j.val ≤ 32 * 2 ^ 20 := Nat.mul_le_mul hb.2 (by omega)
    step with field_at_spec w bits j hb.2 (by omega) (by omega) as ⟨v, hv⟩
    step as ⟨a, ha⟩
    exact ⟨v, by rw [hv, e1], by rw [ha]⟩
  · intro it it' x e
    simp [registered.link.high_row_loop.body, e]

variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}
theorem read_high_bits_spec (h : Rep c a k tr s m) {t} (ht : TreeIs t P) : registered.link.read_high_bits tr t ⦃ o =>
    Agrees (Rep c a cap) m (fun v l => Pt (fun r y => HighRow l (P.top - 64) y r) v.val (2 ^ P.r) id) o.1 o.2
      ((tape c).words ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) s) ⦄ := by
  have hz := sizes_of ht.2.2.2.2
  have h2 := ht.2.1
  have hp : 2 ^ P.r ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0 := Nat.two_pow_pos P.r
  have h1 : 20 * 1 ≤ 5 * (P.top - 64) * 2 ^ P.r := Nat.mul_le_mul (by omega) h0
  unfold registered.link.read_high_bits
  step with high_words_spec ht as ⟨n, hn⟩
  rw [← hn, ← bind_pure ((tape c).words n.val)]
  refine Agrees.seq (res := Prod.fst) (rd := Prod.snd) (words_spec h n (by omega)) ?_ ?_
  · rintro ⟨r, tr1⟩ w l s' m' (rfl : r = _) ⟨rfl, hl⟩ h'
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step with high_bits_spec ht as ⟨b, hb⟩
    step with one_shl t.r (by omega) as ⟨cnt, hc⟩
    rw [h2] at hc
    unfold registered.link.read_high_bits_loop
    refine WP.spec_bind (range_loop _ (2 ^ P.r) (fun i (v : alloc.vec.Vec (Array U64 5#usize)) =>
      Pt (fun r y => HighRow (wds w.val) (P.top - 64) y r) v.val i id)
      (fun o => o.1 = tr1.chain ∧ o.2.1 = tr1.rest ∧ Pt (fun r y => HighRow (wds w.val) (P.top - 64) y r) o.2.2.val (2 ^ P.r) id)
      _ _ hc (by simp) Pt.nil ?_ ?_) ?_
    · intro y it it' v hy e hv
      simp only [registered.link.read_high_bits_loop.body, e, bind_tc_ok]
      have : (P.top - 64) * (5 * y.val + 5) ≤ (P.top - 64) * (5 * 2 ^ P.r) := Nat.mul_le_mul_left _ (by omega)
      have e5 : (P.top - 64) * (5 * 2 ^ P.r) = 5 * (P.top - 64) * 2 ^ P.r := by ring
      step with high_row_spec w b y (by omega) (by omega) (by rw [hb]; omega) as ⟨row, hrow⟩
      have := hv.1
      step as ⟨v', hv'⟩
      refine ⟨v', rfl, ?_⟩
      rw [hv']
      exact (hv.push (y := y.val) (hb ▸ hrow)).congr fun i _ => by rw [Function.update_apply]; split <;> simp [*]
    · intro it v e hv
      simp only [registered.link.read_high_bits_loop.body, e, bind_tc_ok, WP.spec_ok]
      exact ⟨_, rfl, rfl, rfl, hv⟩
    · rintro ⟨ch, rest, v⟩ ⟨rfl, rfl, hv⟩
      exact (WP.spec_ok _).2 (Agrees.pure hv h')
  · rintro ⟨r, tr1⟩ e (rfl : r = _)
    simp [branch_err, residual_err]

omit X in
theorem high_sum_spec (high : Slice (Array U64 5#usize)) (v : Slice fp.Fp) {n : ℕ} {p : ℕ → Fp} {H : ℕ → ℕ → ℕ}
    (hh : Pt (fun r y => ∀ t < 5, r.val[t]!.val = H y t) high.val (2 ^ n) id) (hv : Pt IsG v.val n p) (hn : n ≤ 31) :
    registered.link.high_sum high v ⦃ x => IsG x (∑ y ∈ range (2 ^ n), eqR n p y * B.of (H y)) ⦄ := by
  unfold registered.link.high_sum registered.link.high_sum_loop
  step with fp_eq_table_spec v hv hn as ⟨w, hw⟩
  refine range_loop _ (2 ^ n) (fun i x => IsG x (∑ y ∈ range i, eqR n p y * B.of (H y))) _ _ _ (by simpa using hh.1) (by simp)
    (by simpa using IsG.zero) ?_ ?_
  · intro y it it' x hy e hx
    simp only [registered.link.high_sum_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with hw.vec_at y hy as ⟨f, hf⟩
    step with pt_index hh y hy as ⟨row, hrow⟩
    step with fp_from_words_spec row as ⟨g, _, _, hg⟩
    rw [of_congr (A := B) (w := H y.val) fun t ht => by rw [hrow t ht]; rfl] at hg
    step with fp_mul_spec hf hg as ⟨z, hz⟩
    step with fp_add_spec hx hz as ⟨x', hx'⟩
    exact ⟨x', rfl, by rwa [sum_range_succ]⟩
  · intro it x e hx
    simp only [registered.link.high_sum_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨x, rfl, hx⟩

end Refine.FlatRegistered.Code
