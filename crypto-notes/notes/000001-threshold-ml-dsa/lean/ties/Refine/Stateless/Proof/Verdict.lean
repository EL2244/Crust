import Rust.NunatakStateless.Funs.Check
import Refine.Nunatak.Proof.CheckGf
import Rust.Std.Spec
import Rust.Std.Bytes
/-! # The two words behind a verdict: each is zero exactly if its test holds -/
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (gf)
open Refine.Nunatak.Gf Refine.Nunatak.Check

theorem or_zero (a b : U64) : (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by
  rw [UScalar.val_or, Nat.or_eq_zero_iff]

theorem misses_spec (u v z z' : nunatak.field.Gf256) :
    check.misses u v z z' ⦃ r => r.val = 0 ↔ gf u * gf v = gf z + gf z' ⦄ := by
  unfold check.misses
  step with gf_mul_spec as ⟨t, ht⟩
  step with gf_sub_spec as ⟨t1, h1⟩
  step with gf_sub_spec as ⟨a, h2⟩
  have zero : gf a = 0 ↔ num a = 0 := by
    constructor
    · intro h; rw [← gfCode_gf, h]; simpa [Refine.Nunatak.gfOf] using Refine.Nunatak.gfCode_gfOf (n := 0) (by norm_num)
    · intro h; rw [gf, ← num, h]; simp [Refine.Nunatak.gfOf]
  rw [← sub_eq_zero, ← sub_sub, ← ht, ← h1, ← h2, zero, num_eq]
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  rw [UScalar.val_or, e4, UScalar.val_or, e2, UScalar.val_or]
  simp only [bang] at *
  subst_vars
  simp only [Nat.or_eq_zero_iff]
  omega

theorem differs_spec (a b : Std.Array U8 64#usize) : check.differs a b ⦃ r => r.val = 0 ↔ bytes a.val = bytes b.val ⦄ := by
  have la : a.val.length = 64 := by simp
  have lb : b.val.length = 64 := by simp
  unfold check.differs check.differs_loop
  rw [bytes_inj]
  have key := index_loop (fun x : Span × U8 => check.differs_loop.body a b x.1 x.2)
    (fun i d => d.val = 0 ↔ ∀ j < i, a.val[j]! = b.val[j]!) (fun d => d.val = 0 ↔ ∀ j < 64, a.val[j]! = b.val[j]!)
    0#usize 64#usize 0#u8 (by simp) (by simp) ?_ ?_
  · refine spec_bind key fun d hd => (spec_ok _).2 ?_
    have c : (UScalar.cast .U64 d).val = d.val := by scalar_tac
    rw [c, hd]
    refine ⟨fun h' => List.ext_getElem (la.trans lb.symm) fun j h1 h2 => ?_, fun h' j _ => by rw [h']⟩
    have := h' j (by omega)
    rwa [getElem!_pos a.val j h1, getElem!_pos b.val j h2] at this
  · intro i it it' d hi en hd
    have hi : i.val < 64 := by simpa using hi
    simp only [check.differs_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, UScalar.val_or, Nat.or_eq_zero_iff, hd, hz, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right,
      ← UScalar.eq_equiv, hx, hy, getElem!_pos a.val i.val (by omega), getElem!_pos b.val i.val (by omega)]
  · intro it it' d en hd
    simp only [check.differs_loop.body, en, bind_tc_ok]
    exact ⟨_, rfl, by simpa using hd⟩

end Refine.Stateless
