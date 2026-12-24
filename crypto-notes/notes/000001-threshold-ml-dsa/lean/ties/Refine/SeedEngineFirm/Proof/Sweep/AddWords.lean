import Refine.SeedEngineFirm.Proof.Sweep.Rows
import Refine.SeedEngineFirm.Proof.Sweep.TakeBits
import Refine.SeedEngine.Proof.Draw.TensSinkBits
/-! # Adding rows of words -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums)
variable {m : ℕ} {L : Logs} {J : Job}

/-- The count of planes of a sum of words, their weights, and the point in lane p. -/
def planesOf (m : ℕ) (by1 : Bool) : ℕ := if by1 then 2 ^ m - 1 else m
def weightOf (m : ℕ) (by1 : Bool) (a : ℕ) : K := if by1 then generator m ^ a else zeta m ^ a
def bitSum (m : ℕ) (by1 : Bool) (len : ℕ) (l : List U64) (p : ℕ) : K := ∑ a ∈ range (planesOf m by1), bitK (bit l (64 * (a * len) + p)) * weightOf m by1 a
theorem bytes_spec (into : Slice U64) (src : Slice (Array U8 8#usize)) (h : into.val.length ≤ src.val.length) : firm.sweep.add_bytes into src
    ⦃ r => r.val.length = into.val.length ∧ ∀ j < into.val.length, (r.val[j]!).val = (into.val[j]!).val ^^^ number (bytes (src.val[j]!).val) ⦄ := by
  unfold firm.sweep.add_bytes firm.sweep.add_bytes_loop
  refine spec_mono (each_loop _ (fun j (v : U64) => v.val = (into.val[j]!).val ^^^ number (bytes (src.val[j]!).val)) _ into le_rfl ?_ ?_) fun r h => ⟨h.1, h.2.1⟩
  · intro i it it' y hi nx l g
    have hi : i.val < into.val.length := hi
    simp only [firm.sweep.add_bytes_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (at_slice src i (by omega)) fun a ha => spec_bind (at_slice y i (by omega)) fun b hb => ?_
    step as ⟨s, hs⟩
    exact ⟨_, by rw [hs], by rw [UScalar.val_xor, u64_from_le, ha, hb, g]⟩
  · intro it it' y nx
    simp only [firm.sweep.add_bytes_loop.body, nx, bind_tc_ok]; rfl
/-- The first n values of y, and zeros after them. -/
def upTo (n : ℕ) (y : ℕ → ℕ) (j : ℕ) : ℕ := if j < n then y j else 0
theorem xor_plane {l l' : List U64} {c len n : ℕ} {y : ℕ → ℕ} (hn : n ≤ len)
    (h : ∀ j, (l'[j]!).val = if c * len ≤ j ∧ j < c * len + n then (l[j]!).val ^^^ y (j - c * len) else (l[j]!).val) (a : ℕ) {p : ℕ} (hp : p < 64 * len) :
    bitK (bit l' (64 * (a * len) + p)) = bitK (bit l (64 * (a * len) + p)) + if a = c then bitOf (upTo n y) p else 0 := by
  have := Gr.in_plane (c := c) (c' := a) (a := 0) (len := n) (show p / 64 < len by omega) (by omega)
  rw [bit_at, bit_at, h, bitOf, upTo]
  simp only [add_zero, zero_add, zero_le, true_and] at this
  by_cases e : a = c ∧ p / 64 < n
  · rw [if_pos (this.2 e), if_pos e.1, if_pos e.2, Nat.testBit_xor, Proof.bitK_xor, e.1, Nat.add_sub_cancel_left]
  · rw [if_neg (mt this.1 e)]
    split
    · rw [if_neg (by tauto)]; simp
    · simp
theorem inE_low (hm : Degree m) {x u : ℕ} (h1 : x.testBit u = true) (h2 : ∀ v, (x &&& (x - 1)).testBit v = (x.testBit v && decide (v ≠ u))) :
    inE m x = inE m (x &&& (x - 1)) + zeta m ^ u := by
  have : x = (x &&& (x - 1)) ^^^ 2 ^ u := Nat.eq_of_testBit_eq fun v => by
    rw [Nat.testBit_xor, h2, Nat.testBit_two_pow]
    by_cases c : v = u
    · simp [c, h1]
    · simp [c, Ne.symm c]
  conv_lhs => rw [this, Rings.inE_xor]
  rw [inE, inE, ← one_mul (2 ^ u), digits_shift, digits_one, one_mul]
theorem under_loop (hm : Degree m) (len log : Usize) (z : zeroize.Zeroizing (alloc.vec.Vec U64)) (src : Slice (Array U8 8#usize)) (by1 : Bool) (left : U32)
    (hz : z.val.val.length = planesOf m by1 * len.val) (hs : src.val.length ≤ len.val) (hl : log.val < 2 ^ m - 1) {w : K}
    (h : if by1 then left.val = 1 ∧ w = generator m ^ log.val else left.val < 2 ^ m ∧ w = inE m left.val) :
    firm.sweep.add_under_loop len z src log by1 left ⦃ r => r.val.val.length = z.val.val.length ∧ ∀ p < 64 * len.val, bitSum m by1 len.val r.val.val p =
      bitSum m by1 len.val z.val.val p + w * bitOf (upTo src.val.length fun j => number (bytes (src.val[j]!).val)) p ⦄ := by
  have := z.val.property
  unfold firm.sweep.add_under_loop
  refine loop.spec_decr_nat (fun s => s.2.val) (fun s => s.1.val.val.length = z.val.val.length ∧ (if by1 then s.2.val ≤ 1 else s.2.val < 2 ^ m) ∧
    ∀ p < 64 * len.val, bitSum m by1 len.val s.1.val.val p = bitSum m by1 len.val z.val.val p + (w - if by1 then s.2.val * generator m ^ log.val else
      inE m s.2.val) * bitOf (upTo src.val.length fun j => number (bytes (src.val[j]!).val)) p) _ _ _ ?_
    ⟨rfl, by cases by1 <;> simp_all, fun p _ => by cases by1 <;> simp_all⟩
  rintro ⟨y, x⟩ ⟨ly, hx, g⟩
  dsimp only at *
  unfold firm.sweep.add_under_loop.body
  split <;> rename_i c
  · have c : x.val ≠ 0 := fun e => by simp [show x = 0#u32 from UScalar.eq_of_val_eq e] at c
    refine spec_bind (Pₘ := fun a : Usize => a.val < planesOf m by1 ∧ (if by1 then x.val * generator m ^ log.val else inE m x.val) =
      (if by1 then (x.val &&& (x.val - 1) : ℕ) * generator m ^ log.val else inE m (x.val &&& (x.val - 1))) + weightOf m by1 a.val) ?_ fun a ⟨h1, h2⟩ => ?_
    · cases by1 <;> simp only [planesOf, weightOf, Bool.false_eq_true, if_false, if_true] at hx ⊢
      · refine spec_bind (Draw.Tens.low_bit32 x c) fun u ⟨u1, u2, u3⟩ => (spec_ok _).2 ?_
        rw [show (UScalar.cast .Usize u).val = u.val by scalar_tac]
        exact ⟨lt_of_not_ge fun d => by simp [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by omega) d))] at u2, inE_low hm u2 u3⟩
      · exact (spec_ok _).2 ⟨hl, by simp [show x.val = 1 by omega]⟩
    have := row_le (n := len.val) h1
    simp only [z_lend, bind_tc_ok, uncurry_apply_pair]
    have : len.val * a.val = a.val * len.val := mul_comm ..
    step as ⟨i1, e1⟩
    refine part_mut y.val i1 src.len (by simp; omega) fun s b1 b0 ls gs hb => spec_bind (bytes_spec s src ls.le) fun s2 ⟨l2, g2⟩ => ?_
    step as ⟨i3, e3⟩
    step as ⟨x', ex⟩
    rw [UScalar.val_and, e3] at ex
    obtain ⟨l3, g3⟩ := hb s2 (l2.trans ls)
    have lt : x'.val < x.val := ex ▸ Nat.and_le_right.trans_lt (by omega)
    refine ⟨l3.trans ly, by split at hx <;> simp [*] <;> omega, fun p hp => ?_, lt⟩
    have := xor_plane (l := y.val.val) (l' := (b0 (b1 s2)).val) (c := a.val) (y := fun j => number (bytes (src.val[j]!).val)) hs (fun j => by
      rw [g3, e1, mul_comm len.val, show src.len.val = src.val.length from rfl]
      split
      · rw [g2 _ (by rw [ls]; simp; omega), gs _ (by simp; omega), e1]; congr 3; omega
      · rfl)
    rw [bitSum, sum_congr rfl fun b _ => by rw [this b hp, add_mul], sum_add_distrib, ← bitSum, g p hp, h2, ex]
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_range, h1, if_true]
    ring
  · have c : x.val = 0 := by simpa using c
    exact (spec_ok _).2 ⟨ly, fun p hp => by rw [g p hp, c]; cases by1 <;> simp [inE]⟩

/-- The lengths of the sums of words. -/
def WordsFit (m : ℕ) (own : Bool) (S : Sums) : Prop :=
  S.words.val.val.length = planesOf m (decide (S.by_weight = 1#usize)) * S.len.val ∧ S.plain.val.val.length = own.toNat * S.len.val
/-- S' holds the sums S of words, plus a and b. -/
structure WordsAdd (m : ℕ) (own : Bool) (S S' : Sums) (a b : ℕ → K) : Prop where
  same : S'.len = S.len ∧ S'.by_weight = S.by_weight ∧ S'.short = S.short ∧ S'.big = S.big
  fit : WordsFit m own S'
  words : ∀ p < 64 * S.len.val, bitSum m (decide (S.by_weight = 1#usize)) S.len.val S'.words.val.val p =
    bitSum m (decide (S.by_weight = 1#usize)) S.len.val S.words.val.val p + a p
  plain : own = true → ∀ p < 64 * S.len.val, bitK (bit S'.plain.val.val p) = bitK (bit S.plain.val.val p) + b p
theorem under_spec (hm : Degree m) (hL : IsLogs m L) {own : Bool} (S : Sums) (h : WordsFit m own S) (src : Slice (Array U8 8#usize)) (log : Usize)
    (hs : src.val.length ≤ S.len.val) (ho : own = true → src.val.length = S.len.val) (hl : log.val < 2 ^ m - 1) : firm.sweep.add_under L S src log ⦃ S' =>
      let y := bitOf (upTo src.val.length fun j => number (bytes (src.val[j]!).val)); WordsAdd m own S S' (generator m ^ log.val * y ·) y ⦄ := by
  have := order_bounds hm
  unfold firm.sweep.add_under
  refine spec_bind (Pₘ := fun z : Bool × U32 => z.1 = decide (S.by_weight = 1#usize) ∧ if z.1 then z.2.val = 1 ∧ generator m ^ log.val = generator m ^ log.val
    else z.2.val < 2 ^ m ∧ generator m ^ log.val = inE m z.2.val) ?_ ?_
  · split <;> rename_i c
    · simp [c]
    · refine spec_bind (Residue.at_spec _ log (by simp; omega)) fun a ha => ?_
      have := hL.exp _ hl
      simp only [lift, bind_tc_ok, spec_ok, show (UScalar.cast .U32 a).val = a.val by scalar_tac]
      exact ⟨by simp [c], by rw [if_neg (by simp), ha]; exact ⟨this.1, this.2.symm⟩⟩
  rintro ⟨_, x⟩ ⟨rfl, hx⟩
  refine spec_bind (under_loop hm S.len log S.words src _ x h.1 hs hl hx) fun z ⟨lz, gz⟩ => ?_
  rw [z_lend, bind_tc_ok, uncurry_apply_pair]
  have lp := h.2
  refine spec_bind (Polys.lend_vec _) fun ⟨s, back⟩ ⟨gs, gb⟩ => spec_bind (bytes_spec s src (by cases own <;> simp_all)) fun s1 ⟨l1, g1⟩ =>
    (spec_ok _).2 ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨lz.trans h.1, by simp [gb, l1, gs, lp]⟩, gz, fun o p hp => ?_⟩
  simp only [o, Bool.toNat_true, one_mul] at lp
  dsimp only
  rw [gb, bit_eq, bit_eq, g1 _ (by rw [gs]; omega), gs, Nat.testBit_xor, Proof.bitK_xor, bitOf, upTo, if_pos (by rw [ho o]; omega)]

theorem words_spec (W : Words64) (hm : Degree m) (hL : IsLogs m L) (hJ : Sized J) {s w : K} (hs : IsE m J.step.1 s) (s0 : s ≠ 0) (S : Sums)
    (h : WordsFit m J.own S) (hl : S.len.val = len0 J) (b : Slice U8) (t log : Usize) (ht : t.val < rows J) (hw : generator m ^ log.val = w) {z}
    (hb : HasUnits 8 b.val z J.«at».val (units J t.val)) : firm.sweep.add_words L J S b t log ⦃ S' => WordsAdd m J.own S S'
      (fun p => ∑ d ∈ range (rows J), w * s ^ d * bitOf (seedRow J t.val z d) p) fun p => ∑ d ∈ range (rows J), bitOf (seedRow J t.val z d) p ⦄ := by
  have := umax W
  obtain ⟨o1, o2⟩ := order_bounds hm
  have ho := hL.order
  have hu := hJ.units_lt t.val
  unfold firm.sweep.add_words
  generalize J.step = u at hs
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  have := hs.1
  dsimp only at this hs
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  have e1 : (UScalar.cast .Usize u1).val = u1.val := by scalar_tac
  refine spec_bind (Residue.at_spec _ _ (by simp; omega)) fun i2 e2 => ?_
  obtain ⟨g1, g2⟩ := hL.log _ hs.1
  rw [← e1, ← e2] at g1 g2
  have e3 : (UScalar.cast .Usize i2).val = i2.val := by scalar_tac
  replace g2 : generator m ^ i2.val = s := by rw [g2 fun c => s0 (by rw [← hs.2, ← e1, c]; exact digits_zero _), e1, hs.2]
  step as ⟨lg, elg⟩
  generalize UScalar.cast .Usize i2 = step at *
  unfold firm.sweep.add_words_loop
  refine index_loop _ (fun i (y : Sums × Usize × Usize) => t.val ≤ i ∧ y.2.1.val < 2 ^ m - 1 ∧ generator m ^ y.2.1.val = w * s ^ (i - t.val) ∧
    y.2.2.val = 8 * pre (lensFrom J t.val) (i - t.val) ∧ WordsAdd m J.own S y.1 (fun p => ∑ d ∈ range (i - t.val), w * s ^ d * bitOf (seedRow J t.val z d) p)
      fun p => ∑ d ∈ range (i - t.val), bitOf (seedRow J t.val z d) p) _ _ _ _ ht.le
    ⟨le_rfl, by rw [elg, ho]; exact Nat.mod_lt _ (by omega), by simp [elg, ho, generator_mod hm, hw], by simp [pre_zero],
      ⟨rfl, rfl, rfl, rfl⟩, h, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨y, lg, a⟩ hi nx ⟨h1, h2, h3, h4, h5⟩
    dsimp only at *
    simp only [firm.sweep.add_words_loop.body, nx, bind_tc_ok]
    refine spec_bind (cell_spec J.lens i hi) fun n en => ?_
    have en : n.val = (lensFrom J t.val)[i.val - t.val]! := by rw [lens_get, en]; congr 3; omega
    have p1 := pre_succ (lensFrom J t.val) (i.val - t.val)
    have p2 : _ ≤ units J t.val := pre_le (lensFrom J t.val) (i.val - t.val + 1)
    have p3 := hJ.le t.val (i.val - t.val)
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine row_chunks 8#usize (by simp) b hb a i2 (k := n.val) h4 (by simp; omega) (by omega) fun c lc gc => ?_
    have ey : y.len.val = len0 J := h5.same.1 ▸ hl
    refine spec_bind (under_spec hm (L := ⟨L.order, L.log, L.exp⟩) hL y h5.fit c lg (by omega) (fun o => ?_) h2) fun y' hy => ?_
    · have r := (hJ.single.resolve_right (by simp [o]))
      have : t.val = 0 := by omega
      rw [lc, en, ey, this, show i.val - 0 = 0 by unfold rows at r; simp at hi; omega, (single_units r).2]
    have row : upTo c.val.length (fun j => number (bytes (c.val[j]!).val)) = seedRow J t.val z (i.val - t.val) := funext fun j => by
      rw [upTo, seedRow, lc, en]; split
      · exact gc j (by omega)
      · rfl
    have add : WordsAdd m J.own S y' (fun p => ∑ d ∈ range (i.val + 1 - t.val), w * s ^ d * bitOf (seedRow J t.val z d) p)
        fun p => ∑ d ∈ range (i.val + 1 - t.val), bitOf (seedRow J t.val z d) p := by
      obtain ⟨a1, a2, a3, a4⟩ := h5.same
      obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6, b7⟩ := hy
      rw [row, a1, a2] at *
      simp only [show i.val + 1 - t.val = i.val - t.val + 1 by omega, sum_range_succ]
      exact ⟨⟨b1, b2, b3.trans a3, b4.trans a4⟩, b5, fun p hp => by rw [b6 p hp, h5.words p hp, h3, add_assoc],
        fun o p hp => by rw [b7 o p hp, h5.plain o p hp, add_assoc]⟩
    step as ⟨i3, e3'⟩
    step as ⟨a', ea⟩
    have : lg.val + step.val < 2 ^ 10 := by omega
    step as ⟨l1, el⟩
    have pw : generator m ^ l1.val = w * s ^ (i.val + 1 - t.val) := by
      rw [el, pow_add, h3, e3, g2, show i.val + 1 - t.val = i.val - t.val + 1 by omega, pow_succ s, mul_assoc]
    have ea : a'.val = 8 * pre (lensFrom J t.val) (i.val + 1 - t.val) := by rw [show i.val + 1 - t.val = i.val - t.val + 1 by omega]; omega
    split <;> rename_i c
    · step as ⟨l2, e2⟩
      refine ⟨_, rfl, by omega, by dsimp only; omega, ?_, ea, add⟩
      rw [← pw, show l1.val = l2.val + (2 ^ m - 1) by omega, pow_add, generator_order hm, mul_one]
    · exact (spec_ok _).2 ⟨_, rfl, by omega, by dsimp only; scalar_tac, pw, ea, add⟩
  · rintro it it' ⟨y, lg, a⟩ nx ⟨_, _, _, _, h5⟩
    simp only [firm.sweep.add_words_loop.body, nx, bind_tc_ok]
    have e (f : ℕ → K) (p : ℕ) : ∑ d ∈ range (J.lens.len.val - t.val), f d * bitOf (seedRow J t.val z d) p = ∑ d ∈ range (rows J), f d * bitOf (seedRow J t.val z d) p :=
      sum_subset (range_subset_range.2 (by simp [rows])) fun d _ hd => by simp [bitOf, seedRow_past z (show rows J ≤ t.val + d by simp [rows] at hd ⊢; omega)]
    refine (spec_ok _).2 ⟨_, rfl, h5.same, h5.fit, fun p hp => by rw [h5.words p hp, e], fun o p hp => ?_⟩
    have := e (fun _ => 1) p
    simp only [one_mul] at this
    rw [h5.plain o p hp, this]

end Refine.SeedEngineFirm.Proof.Pass
