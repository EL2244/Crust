import Refine.GlazeLasting.Proof.Argue.Tossed.Defs
import Refine.GlazeJoined.Proof.Cap.Room
/-! # The values on a coset, and the inputs of its leaves -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed.Tree
open GlazeJoined GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Finset
open Glaze (F Holds Canon fp)
open Glaze.Argument (Fps Rows eval)
open glaze_proof.field (Fp)

/-- The position of the leaf of row r. -/
def positionOf (j r : ℕ) : ℕ := (j + 128 * (rev 6 r % 2)) * 32 + rev 6 r / 2
/-- The words of the leaf of row r. -/
def Laid (y : List U64) (W j : ℕ) (g : ℕ → ℕ → F) (r : ℕ) : Prop :=
  (V y (placeOf r * (W + 1))).toNat = positionOf j r * 2 ^ 32 ∧ ∀ i < W, (V y (placeOf r * (W + 1) + (1 + i))).toNat = (g r i).val
theorem lay_spec (w64 : Glaze.Words64) (words : Slice U64) (x : Slice Fp) (W j cosets : Usize) (hW : 0 < W.val ∧ W.val ≤ 256) (hj : j.val < 128)
    (hc : cosets.val = 128) (hl : words.length = 64 * (W.val + 1)) (g : ℕ → ℕ → F) (hx : Flat x.val W.val g) :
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

end Refine.GlazeLasting.Argue.Tossed.Tree
