import Refine.GlazeJoined.Proof.Cap.Transform
import Refine.GlazeJoined.Proof.Cap.Sponge
/-! # The values on a coset, and the inputs of its leaves -/
noncomputable section
namespace Refine.GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Finset
open Glaze (F Holds Canon fp)
open Glaze.Argument (Fps Rows eval)
open glaze_proof.field (Fp)

theorem powers_spec : tree.powers ⦃ v => Fn v.val 32 (((148483674554 : F) ^ 2 ^ 11) ^ ·) ⦄ := by
  unfold tree.powers
  have c := coset
  step as ⟨i, hi⟩
  step with root_spec tree.COSET 6 ⟨by omega, c⟩ as ⟨w, cw, hw, _⟩
  step as ⟨n, hn⟩
  rw [← show fp w = _ from hw]
  unfold tree.powers_loop
  refine index_loop _ (fun k (q : Fps × Fp) => Fn q.1.val k (fp w ^ ·) ∧ Canon q.2 ∧ fp q.2 = fp w ^ k) _ _ _ _ (by simp)
    ⟨Fn.nil, Glaze.one_canon, by simpa using Glaze.one_fp⟩ ?_ ?_
  · rintro k it it' ⟨v, p⟩ hk e ⟨h1, h2, h3⟩
    have := h1.length
    simp only [tree.powers_loop.body, e, bind_tc_ok]
    step as ⟨v', hv⟩
    step as ⟨p', c', hp⟩
    exact ⟨_, rfl, hv ▸ h1.push h2 h3, c', by rw [hp, show fp p = _ from h3, pow_succ]⟩
  · rintro it it' ⟨v, p⟩ e ⟨h1, _⟩
    simp only [tree.powers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by rwa [hn, c] at h1⟩

theorem fold_spec (x : Slice Fp) (polys : Slice Fps) (len : Usize) (s : Fp) (cs : Canon s) (W : ℕ) (hW : 0 < W ∧ W ≤ 256) (hl : len.val ≤ 64)
    (Q : ℕ → ℕ → F) (hq : Grid polys.val W len.val Q) (g : ℕ → ℕ → F) (hx : Flat x.val W g) :
    tree.fold x polys len s ⦃ y => Flat y.val W fun e i => if e < len.val then Q i e * fp s ^ e else 0 ⦄ := by
  unfold tree.fold
  have c := coset
  have w : (Slice.len polys).val = W := hq.1
  generalize Slice.len polys = n at w
  refine spec_bind (Pₘ := fun (q : Slice Fp × Fp) => Flat q.1.val W fun e i => if e < len.val then Q i e * fp s ^ e else 0) ?_ ?_
  · unfold tree.fold_loop0
    refine index_loop _ (fun k (q : Slice Fp × Fp) => (Canon q.2 ∧ fp q.2 = fp s ^ k) ∧ Fn q.1.val (64 * W) fun m => if m < k * W then
      (if m / W < len.val then Q (m % W) (m / W) * fp s ^ (m / W) else 0) else g (m / W) (m % W)) _ _ _ _ (by simp)
      ⟨⟨Glaze.one_canon, by simpa using Glaze.one_fp⟩, by simpa [Flat] using hx⟩ ?_ ?_
    · rintro e it it' ⟨y, p⟩ he nx ⟨⟨h1, h2⟩, h3⟩
      dsimp only at h1 h2 h3
      have b : (e.val + 1) * W ≤ 64 * W := Nat.mul_le_mul_right _ (by omega)
      have b' : 64 * W ≤ 64 * 256 := Nat.mul_le_mul_left _ hW.2
      rw [Nat.succ_mul] at b
      simp only [tree.fold_loop0.body, nx, bind_tc_ok]
      refine spec_bind (Pₘ := fun (z : Slice Fp) => Fn z.val (64 * W) fun m => if m < e.val * W + W then
        (if m / W < len.val then Q (m % W) (m / W) * fp s ^ (m / W) else 0) else g (m / W) (m % W)) ?_ fun z hz => ?_
      · unfold tree.fold_loop0_loop0
        refine index_loop _ (fun k (z : Slice Fp) => Fn z.val (64 * W) fun m => if m < e.val * W + k then
          (if m / W < len.val then Q (m % W) (m / W) * fp s ^ (m / W) else 0) else g (m / W) (m % W)) _ _ _ _ (by simp) h3 ?_ ?_
        · intro i it it' z hi nx hz
          simp only [tree.fold_loop0_loop0.body, nx, bind_tc_ok]
          have li : i.val < polys.val.length := by rw [hq.1]; omega
          have row := hq.2 i.val li
          step as ⟨v, hv⟩
          refine spec_bind (Pₘ := fun f => Canon f ∧ fp f = if e.val < len.val then Q i.val e.val * fp s ^ e.val else 0) ?_ fun f ⟨cf, hf⟩ => ?_
          · have lv : v.val.length = len.val := hv ▸ row.length
            split
            · have lt : e.val < len.val := by scalar_tac
              step as ⟨v1, hv1⟩
              have le : e.val < v1.val.length := by rw [hv1, row.length]; exact lt
              step as ⟨f1, hf1⟩
              have := (hv1 ▸ row : Fn v1.val _ _).get le
              step with Glaze.mul_spec f1 p (hf1 ▸ this.1) h1 as ⟨f, cf, hf⟩
              exact ⟨cf, by rw [hf, hf1, this.2, h2, if_pos lt]⟩
            · exact (spec_ok _).2 ⟨Glaze.zero_canon, by rw [if_neg (by scalar_tac)]; exact Glaze.zero_fp⟩
          · first | (step as ⟨i2, h2'⟩; · (rw [w]; scalar_tac)) | step as ⟨i2, h2'⟩
            rw [w] at h2'
            step as ⟨i3, h3'⟩
            step with fn_put hz i3 (by omega) f cf as ⟨z', hz'⟩
            refine ⟨_, rfl, hz'.congr fun m _ => ?_⟩
            rw [Function.update_apply]
            split_ifs with d1 d2 d3 <;> try first | omega | rfl
            all_goals
              have q : m / W = e.val ∧ m % W = i.val := by
                rw [d1, h3', h2', Nat.mul_comm]; exact Mldsa.Sponge.mul_add_div' W _ _ (by omega)
              simp only [q.1, q.2] at *
              simp only [hf, *, if_true, if_false]
        · intro it it' z nx hz
          simp only [tree.fold_loop0_loop0.body, nx, bind_tc_ok]
          exact (spec_ok _).2 ⟨z, rfl, w ▸ hz⟩
      · step as ⟨p', c', hp⟩
        exact ⟨_, rfl, c', by rw [hp, h2, pow_succ], by rw [Nat.succ_mul e.val]; exact hz⟩
    · rintro it it' ⟨y, p⟩ nx ⟨_, h3⟩
      simp only [tree.fold_loop0.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, Fn.congr h3 fun m hm => if_pos (c ▸ hm)⟩
  · rintro ⟨y, p⟩ hy
    unfold tree.fold_loop1
    refine span_loop stepsSize _ (fun _ (q : Slice Fp × Fp) => q.1 = y) _ _ _ _ rfl (fun i _ _ _ h1 h2 => by omega) ?_
    rintro it it' ⟨z, q⟩ nx rfl
    simp only [tree.fold_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩

/-- The place and the position of the leaf of row r. -/
def placeOf (r : ℕ) : ℕ := 32 * (rev 6 r % 2) + rev 6 r / 2
def positionOf (j r : ℕ) : ℕ := (j + 256 * (rev 6 r % 2)) * 32 + rev 6 r / 2
theorem place_facts : ∀ r < 64, (BitVec.ofNat 8 r).reverse.toNat >>> 2 = rev 6 r ∧ rev 6 r < 64 ∧ ∀ r' < r, placeOf r' ≠ placeOf r := by decide +kernel
theorem apart {p q i j n : ℕ} (h : p ≠ q) (hi : i < n) (hj : j < n) : p * n + i ≠ q * n + j := fun e => h <| by
  have a := (Mldsa.Sponge.mul_add_div' n p i hi).1
  rw [Nat.mul_comm, e, Nat.mul_comm, (Mldsa.Sponge.mul_add_div' n q j hj).1] at a; exact a.symm
/-- The words of the leaf of row r. -/
def Laid (y : List U64) (W j : ℕ) (g : ℕ → ℕ → F) (r : ℕ) : Prop :=
  (V y (placeOf r * (W + 1))).toNat = positionOf j r * 2 ^ 32 ∧ ∀ i < W, (V y (placeOf r * (W + 1) + (1 + i))).toNat = (g r i).val
theorem lay_spec (w64 : Glaze.Words64) (words : Slice U64) (x : Slice Fp) (W j cosets : Usize) (hW : 0 < W.val ∧ W.val ≤ 256) (hj : j.val < 256)
    (hc : cosets.val = 256) (hl : words.length = 64 * (W.val + 1)) (g : ℕ → ℕ → F) (hx : Flat x.val W.val g) :
    tree.lay words x W j cosets ⦃ y => y.length = words.length ∧ ∀ r < 64, Laid y.val W.val j.val g r ⦄ := by
  unfold tree.lay tree.lay_loop0
  have c := coset
  refine index_loop _ (fun k (y : Slice U64) => y.length = words.length ∧ ∀ r < k, Laid y.val W.val j.val g r) _ _ _ _ (by simp)
    ⟨rfl, fun r h => by simp at h⟩ ?_ ?_
  · rintro r it it' y hr nx ⟨h1, h2⟩
    obtain ⟨f1, f2, f3⟩ := place_facts r.val (c ▸ hr)
    simp only [tree.lay_loop0.body, nx, bind_tc_ok, lift, core.num.U8.reverse_bits]
    step as ⟨e, he, _⟩
    · rw [show System.Platform.numBits = 64 from w64]; decide
    replace he : e.val = rev 6 r.val := by
      have b : U8.bv (UScalar.cast .U8 r) = BitVec.ofNat 8 r.val := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact UScalar.cast_val_eq ..)
      rw [he, ← f1, U8.cast_Usize_val_eq, b]; rfl
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    first | (step as ⟨i5, h5⟩; · (rw [h3, c]; scalar_tac)) | step as ⟨i5, h5⟩
    rw [h3, c] at h5
    step as ⟨i6, h6⟩
    step as ⟨pl, hp⟩
    step as ⟨i7, h7⟩
    first | (step as ⟨i8, h8⟩; · (rw [hc]; scalar_tac)) | step as ⟨i8, h8⟩
    rw [hc] at h8
    step as ⟨i9, h9⟩
    first | (step as ⟨i10, h10⟩; · (rw [c]; scalar_tac)) | step as ⟨i10, h10⟩
    rw [c] at h10
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    step as ⟨pos, hpos⟩
    step as ⟨i14, h14⟩
    have ep : pl.val = placeOf r.val := by rw [placeOf]; omega
    have eq : pos.val = positionOf j.val r.val := by rw [positionOf]; omega
    have b : (pl.val + 1) * (W.val + 1) ≤ 64 * (W.val + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at b
    first | (step as ⟨i15, h15⟩; · (rw [h14]; scalar_tac)) | step as ⟨i15, h15⟩
    rw [h14] at h15
    step as ⟨v, hv, _⟩
    replace hv : v.val = pos.val * 2 ^ 32 := by
      have : (UScalar.cast .U64 pos).val = pos.val := by simp [UScalar.cast_val_eq]; omega
      rw [hv, this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
    step with put_V y i15 v (by omega) as ⟨s, s1, s2⟩
    refine spec_bind (Pₘ := fun (z : Slice U64) => z.length = s.length ∧ (∀ m, m ≤ i15.val ∨ i15.val + W.val < m → V z.val m = V s.val m) ∧
      ∀ i < W.val, (V z.val (i15.val + (1 + i))).toNat = (g r.val i).val) ?_ fun z ⟨z1, z2, z3⟩ => (spec_ok _).2 ⟨z, rfl, by omega, fun q hq => ?_⟩
    · unfold tree.lay_loop0_loop0
      refine index_loop _ (fun k (z : Slice U64) => z.length = s.length ∧ (∀ m, m ≤ i15.val ∨ i15.val + k < m → V z.val m = V s.val m) ∧
        ∀ i < k, (V z.val (i15.val + (1 + i))).toNat = (g r.val i).val) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, fun i h => by simp at h⟩ ?_ ?_
      · rintro i it it' z hi nx ⟨z1, z2, z3⟩
        simp only [tree.lay_loop0_loop0.body, nx, bind_tc_ok]
        have b1 : (r.val + 1) * W.val ≤ 64 * W.val := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at b1
        step as ⟨k1, e1⟩
        step as ⟨k2, e2⟩
        step with fn_get hx k2 (by omega) as ⟨f, cf, hf⟩
        step as ⟨u, hu⟩
        step as ⟨k4, e4⟩
        first | (step as ⟨k5, e5⟩; · (rw [e4]; scalar_tac)) | step as ⟨k5, e5⟩
        rw [e4] at e5
        step as ⟨k6, e6⟩
        step as ⟨k7, e7⟩
        step with put_V z k7 u (by omega) as ⟨t, t1, t2⟩
        refine ⟨_, rfl, by omega, fun m hm => by rw [t2, if_neg (by omega), z2 m (by omega)], fun a ha => ?_⟩
        rw [t2]
        split_ifs with d
        · have q := Mldsa.Sponge.mul_add_div' W.val r.val i.val hi
          show u.val = _
          rw [hu, hf, e2, e1, Nat.mul_comm r.val, q.1, q.2, show a = i.val by omega]
        · exact z3 a (by omega)
      · rintro it it' z nx hz
        simp only [tree.lay_loop0_loop0.body, nx, bind_tc_ok]
        exact (spec_ok _).2 ⟨z, rfl, hz⟩
    · by_cases d : q = r.val
      · rw [d, Laid, ← ep, ← h15, z2 _ (.inl le_rfl), s2, if_pos rfl, ← eq]
        exact ⟨hv, z3⟩
      · have old : ∀ i ≤ W.val, V z.val (placeOf q * (W.val + 1) + i) = V y.val (placeOf q * (W.val + 1) + i) := fun i hi => by
          have n := fun k (hk : k < W.val + 1) => apart (f3 q (by omega)) (show i < W.val + 1 by omega) hk
          rw [← ep, ← h15] at n
          rw [z2, s2, if_neg (show _ ≠ i15.val from n 0 (by omega))]
          by_contra z
          exact n (placeOf q * (W.val + 1) + i - i15.val) (by omega) (by omega)
        obtain ⟨a1, a2⟩ := h2 q (by omega)
        exact ⟨(congrArg _ (old 0 (by omega))).trans a1, fun i hi => by rw [old _ (by omega)]; exact a2 i hi⟩
  · rintro it it' y nx h
    simp only [tree.lay_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, c ▸ h⟩

end Refine.GlazeJoined.Tree
