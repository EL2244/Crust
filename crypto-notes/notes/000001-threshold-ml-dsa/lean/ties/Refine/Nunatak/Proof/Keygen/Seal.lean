import Refine.Nunatak.Proof.Keygen.Split
/-! # The seal of a piece -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

/-- The top bit of (q - 1 - v) or v is clear exactly for v below q. -/
theorem above_zero (i v : U32) (h : i.val = 8380416) : (core.num.U32.wrapping_sub i v ||| v).val >>> 31 = 0 ↔ v.val < q := by
  have := v.hBounds
  have hq := Mldsa.q_val
  rw [UScalar.val_or, Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff]
  simp only [core.num.U32.wrapping_sub,
    UScalar.wrapping_sub_val_eq, Mldsa.size32, Nat.shiftRight_eq_div_pow, UScalarTy.numBits, h] at this ⊢
  omega
theorem below_of_lt {l : List U32} {n : ℕ} (hl : l.length = n) (h : ∀ i < l.length, (l[i]!).val < q) :
    Below q l fun i : Fin n => ((l[i.val]!).val : Fq) :=
  Has.below (f := fun i => ((l[i]!).val : Fq)) ⟨hl, fun i hi => ⟨h i (hl ▸ hi), rfl⟩⟩ fun _ => rfl
theorem lt_of_below {l : List U32} {n : ℕ} {v : Fin n → Fq} (h : Below q l v) (i : ℕ) (hi : i < l.length) : (l[i]!).val < q :=
  (below_iff.1 h).2 ⟨i, h.length ▸ hi⟩ ▸ ZMod.val_lt _
theorem seals_of [nunatak.Ext] {H : Hashes} (R : Runs H)
    (B : ∀ v : Slice U32, nunatak.keygen.below_q v ⦃ r => (r = true ↔ ∀ i < v.val.length, (v.val[i]!).val < q) ⦄)
    (salt : Std.Array U8 32#usize) (s1 s2 : Slice U32) : nunatak.keygen.seal salt s1 s2 ⦃ r =>
    match r with
    | .Err e => e = .Malformed ∧ ¬ ∃ piece, IsPair s1.val s2.val piece
    | .Ok y => ∃ piece, IsPair s1.val s2.val piece ∧ bytes y.val = H.digest (bytes salt.val) (hashBytes (.pieceHash piece)) ⦄ := by
  unfold nunatak.keygen.seal
  step as ⟨n1, h1⟩
  split
  · exact (spec_ok _).2 ⟨rfl, fun ⟨_, h⟩ => by have := h.1.length; scalar_tac⟩
  step as ⟨n2, h2⟩
  split
  · exact (spec_ok _).2 ⟨rfl, fun ⟨_, h⟩ => by have := h.2.length; scalar_tac⟩
  refine spec_bind (B s1) fun b1 e1 => ?_
  split
  swap
  · rename_i c; exact (spec_ok _).2 ⟨rfl, fun ⟨_, h⟩ => c (e1.2 (lt_of_below h.1))⟩
  refine spec_bind (B s2) fun b2 e2 => ?_
  split
  swap
  · rename_i c; exact (spec_ok _).2 ⟨rfl, fun ⟨_, h⟩ => c (e2.2 (lt_of_below h.2))⟩
  have P : IsPair s1.val s2.val (_, _) :=
    ⟨below_of_lt (n := 5 * 256) (by scalar_tac) (e1.1 ‹_›), below_of_lt (n := 6 * 256) (by scalar_tac) (e2.1 ‹_›)⟩
  exact spec_bind (sealed_bytes R salt s1 s2 P) fun a ha => (spec_ok _).2 ⟨_, P, ha⟩
theorem below_q_spec (v : Slice U32) :
    nunatak.keygen.below_q v ⦃ r => (r = true ↔ ∀ i < v.val.length, (v.val[i]!).val < q) ⦄ := by
  unfold nunatak.keygen.below_q nunatak.keygen.below_q_loop
  have hQ := Mldsa.Q_val
  refine spec_bind (flag_loop v (fun i => (v.val[i]!).val < q) _ ?_ ?_) fun a ha => ?_
  · intro i it it' a hi e
    simp only [nunatak.keygen.below_q_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨m, hm⟩
    repeat refine spec_bind (at_slice v i hi) ?_; rintro _ rfl
    step as ⟨t, ht⟩
    exact ⟨t, rfl, ht ▸ above_zero m _ (by omega)⟩
  · intro it it' a e; simp only [nunatak.keygen.below_q_loop.body, e, bind_tc_ok]; rfl
  · step as ⟨z, hz⟩
    rw [decide_eq_true_iff, UScalar.eq_equiv, hz]; exact ha

end Refine.Nunatak.Keygen
