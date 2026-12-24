import Refine.Mldsa.Proof.Sign
import Refine.Chain.Witness.Vectors.Model
import Refine.Chain.Witness.Vectors.Run.SignA0
import Refine.Chain.Witness.Vectors.Run.SignA2
import Refine.Chain.Witness.Vectors.Run.SignA3
import Refine.Chain.Witness.Vectors.Run.SignB
import Refine.Chain.Witness.Vectors.Run.SignSkip
import Refine.Chain.Witness.Vectors.Run.SignMore
import Refine.Chain.Witness.Vectors.Run.SignStray
import Refine.Chain.Witness.Vectors.Run.SignStray2
/-! # The keys and signatures come from the seeds -/
namespace Refine.Chain.Witness.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Refine.Mldsa
open Fips204 (Bytes real ml65)

theorem Gives.makes {seed key signs} (h : Gives seed key signs) (hs : seed.length = 32 := by exact hex_length ..)
    (hM : ∀ x ∈ signs, x.1.length ≤ 10000 := by decide +kernel) : Makes seed key signs := by
  obtain ⟨sk, e, h⟩ := h
  replace e := (Fips204.monotone _ _ _ [] [] [] []).1 _ _ more_used _ e
  beta_reduce at e
  have ls := ((Fips204.correct _ (.inr (.inl rfl)) _ _ _ _).1 _ e).2.1
  obtain ⟨l1, l2, l3⟩ : ml65.pkLen = 1952 ∧ ml65.skLen = 4032 ∧ ml65.sigLen = 3309 := by
    simpa only [Prod.mk.injEq] using Fips204.lengths_hold.2.1
  have buffer (n : ℕ) (hn : n ≤ 10000) : ∃ s, slice (.replicate n 0) = ok s ∧ s.val.length = n := by
    obtain ⟨s, es, z⟩ := slice_ok (.replicate n 0) (by simpa)
    exact ⟨s, es, by simpa using congrArg List.length z⟩
  obtain ⟨pk0, r1, n1⟩ := buffer 1952 (by omega)
  obtain ⟨sk0, r2, n2⟩ := buffer 4032 (by omega)
  obtain ⟨sig0, r3, n3⟩ := buffer 3309 (by omega)
  obtain ⟨ctx, r4, n4⟩ := slice_ok [] (by simp)
  have es : Rust.bytes (Rust.arr 32#usize (Rust.fix _ seed)).val = seed := (Rust.bytes_arr ..).trans (Rust.ofFn_fix _ _ hs)
  obtain ⟨⟨made, pk, sk'⟩, run, h1, -, h3⟩ := spec_imp_exists (keygen_spec .MlDsa65 (Rust.arr 32#usize (Rust.fix _ seed)) pk0 sk0)
  rw [es, show par .MlDsa65 = ml65 from rfl, e] at h1 h3
  obtain rfl : made = true := h1.2 ⟨n1.trans l1.symm, n2.trans l2.symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h3 rfl))
  refine ⟨pk, sk', by simp only [keygen, r1, r2, run, bind_tc_ok], rfl, fun x hx => ?_⟩
  have ex := (Fips204.monotone _ _ _ _ _ _ []).2.1 _ _ more_used _ (h x hx)
  beta_reduce at ex
  obtain ⟨M, r5, n5⟩ := slice_ok x.1 (hM x hx)
  have er : Rust.bytes (Array.repeat 32#usize 0#u8).val = .replicate 32 0 := by rw [Array.repeat_val]; rfl
  obtain ⟨⟨signed, sig⟩, run, h1, -, h3⟩ := spec_imp_exists (sign_spec .MlDsa65 sk' ctx M (Array.repeat 32#usize 0#u8) sig0)
  rw [n4, n5, er, show par .MlDsa65 = ml65 from rfl, ex] at h1 h3
  obtain rfl : signed = true := h1.2 ⟨by simpa using ls, n3.trans l3.symm, rfl⟩
  exact ⟨sig, by simp only [sign, r3, r4, r5, run, bind_tc_ok], (Option.some.inj (h3 rfl)).symm⟩

theorem made_holds : Made := by
  obtain ⟨a1, a2, a3, a4⟩ := signA0
  obtain ⟨b1, b2, b3, b4⟩ := signA2
  obtain ⟨c1, c2, c3⟩ := signA3
  obtain ⟨d1, d2, d3⟩ := signB
  obtain ⟨e1, e2, e3⟩ := signSkip
  obtain ⟨f1, f2, f3⟩ := signMore
  obtain ⟨g1, g2, g3⟩ := signStray
  obtain ⟨h1, h2, h3⟩ := signStray2
  exact ⟨(Gives.cons (.after a1 (.last a2)) (.cons (.last a3) (.cons (.last g1) (.cons (.last g2) (.nil a3))))).makes,
    (Gives.cons (.last a4) (.cons (.last g3) (.nil a4))).makes,
    (Gives.cons (.last b1) (.cons (.after b2 (.after b3 (.last b4))) (.cons (.after e1 (.after e2 (.last e3)))
      (.cons (.last f1) (.cons (.after h1 (.last h2)) (.cons (.last h3) (.nil b1))))))).makes,
    (Gives.cons (.after c1 (.last c2)) (.nil c1)).makes, (Gives.nil c3).makes,
    (Gives.cons (.last d1) (.cons (.last f2) (.nil d1))).makes, (Gives.cons (.last d2) (.cons (.last f3) (.nil d2))).makes,
    (Gives.cons (.last d3) (.nil d3)).makes⟩

end Refine.Chain.Witness.Vectors
