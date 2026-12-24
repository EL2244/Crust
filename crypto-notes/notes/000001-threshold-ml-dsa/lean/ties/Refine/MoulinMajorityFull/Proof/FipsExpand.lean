import Refine.MoulinMajorityFull.Proof.FipsEntry
import Refine.MoulinMajorityFull.Proof.FipsMatrix
import Refine.MoulinMajorityFull.Proof.FipsRej
open Common Rust
namespace Refine.MoulinMajorityFull.Fips
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Shared.Games.Rust moulin_majority_full
open Common.ExpandA (rej)

theorem byte_cast (i : Usize) : Rust.byte (UScalar.cast .U8 i) = .ofNat 256 i.val := Fin.ext (UScalar.cast_val_eq ..)
variable [X : MoulinMajority.Rust.Ext]
theorem element_spec (rho : Array U8 32#usize) (e : Usize) (e' : Fin (6 * 5)) (he : e.val = e') {v : alloc.vec.Vec U32} {f : ℕ → Fq}
    (hf : ∀ k : Fin 256, f (256 * e.val + k) = Ntt.ntt (X.ora (.a (Rust.fixed 32 rho.val)) e'.divNat e'.modNat) k)
    (hv : Holds v.val (256 * e.val) f) : fips.Matrix.element rho e v ⦃ r => Holds r.val (256 * (e.val + 1)) f ⦄ := by
  have cs := consts
  have lt := e'.isLt
  unfold fips.Matrix.element
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  rw [l_val, he] at ei ej
  refine spec_bind (shake128_spec _) fun s hs => ?_
  have ht : (parts (Array.make 2#usize [rho.to_slice,
      (Array.make 2#usize [UScalar.cast .U8 i, UScalar.cast .U8 j]).to_slice]).to_slice.val).flatten =
      Tables.entryBytes (Rust.fixed 32 rho.val, e'.divNat, e'.modNat) := by
    rw [Tables.entryBytes, ofFn_fixed 32 _ rho.property]
    simp [parts, byte_cast, ei, ej]
  rw [ht] at hs
  generalize hp : ((Rust.fixed 32 rho.val, e'.divNat, e'.modNat) : ExpandA.Spot) = p at hs
  have hr : rej (X.entryStream p) = Ntt.ntt (X.ora (.a (Rust.fixed 32 rho.val)) e'.divNat e'.modNat) := by rw [X.rej_spot, ← hp]
  have kept := kept_first (X.shake128_spot p) (X.spot_full p)
  generalize X.entryStream p = x at hr kept
  generalize X.shake128 (Tables.entryBytes p) = t at hs kept
  unfold fips.Matrix.element_loop
  refine range_loop _ 256 (fun k st => Holds st.1.val (256 * e.val + k) f ∧
    StreamIs st.2 (Xof.past t (3 * readFrom x k))) _ _ _ n_val (by simp) ⟨hv, (show t = Xof.past t 0 from funext fun n => congrArg t (Nat.zero_add n).symm) ▸ hs⟩ ?_ ?_
  · rintro k it it' ⟨v, s⟩ hk en ⟨h1, h2⟩
    simp only [fips.Matrix.element_loop.body, en, bind_tc_ok]
    obtain ⟨k1, k2, k3, k4, k5⟩ := kept ⟨k, hk⟩
    dsimp only at k1 k2 k3 k4 k5
    obtain ⟨d, ed⟩ := Nat.exists_eq_add_of_le k1
    refine spec_bind (value_spec h2 (j := d) (by omega) (by rw [word_past, ← ed]; exact k3)
      fun i hi => by rw [word_past]; exact k5 _ (by omega) (by omega)) ?_
    rintro ⟨y, s1⟩ ⟨e1, e3⟩
    rw [word_past, ← ed] at e1
    refine spec_bind (alloc.vec.Vec.push_spec v y (by have := h1.1; dsimp only at this; scalar_tac)) fun v1 e4 => ?_
    refine (spec_ok _).2 ⟨_, rfl, e4 ▸ h1.push ?_, ?_⟩
    · rw [hf ⟨k, hk⟩, ← hr, k4, ZMod.val_cast_of_lt k3]; exact e1
    · convert e3 using 1
      exact funext fun n => congrArg t (by rw [readFrom, ed]; omega)
  · rintro it ⟨v, s⟩ en ⟨h1, -⟩
    simp only [fips.Matrix.element_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, h1⟩

theorem expand_spec (rho : Array U8 32#usize) : fips.Matrix.expand rho ⦃ r =>
    MatrixIs r (Rust.fixed 32 rho.val) (X.ora (.a (Rust.fixed 32 rho.val))) ⦄ := by
  have cs := consts
  unfold fips.Matrix.expand
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  unfold fips.Matrix.expand_loop
  let f := wide (nttVec (flat (X.ora (.a (Rust.fixed 32 rho.val)))))
  refine spec_bind (range_loop _ 30 (fun e v => Holds v.val (256 * e) f)
    (fun v => Holds v.val (6 * 5 * 256) f) _ _ (by simpa using e2) (by simp) (holds_nil _) ?_ ?_) fun v hv => ?_
  · rintro e it it' v he en hv
    simp only [fips.Matrix.expand_loop.body, en, bind_tc_ok]
    refine spec_bind (element_spec rho e ⟨e, he⟩ rfl (fun k => ?_) hv) fun v1 h1 => (spec_ok _).2 ⟨v1, rfl, h1⟩
    exact (part_wide _ ⟨e, he⟩ k).trans (by rw [elt_nttVec, elt_flat])
  · rintro it v en hv
    simp only [fips.Matrix.expand_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩
  · exact (spec_ok _).2 ⟨rfl, below_iff.2 hv⟩
end Refine.MoulinMajorityFull.Fips
