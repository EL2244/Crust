import Proof.Port.Gather
import Proof.Port.DsaJobs
/-! # The routines of ML-DSA that follow pointers -/
namespace PQ.Dsa.Portable
open Spec.Dsa PQ.Port

def Follows (f : String) (μ : Meaning) : Prop := ∀ X Λ, Touching (wrapped dsaText) X Λ f μ.tight

abbrev OnTerms (f : String) (μ : Meaning) : Prop := Does f { μ with sig := gathered μ.sig }

theorem gather_is : (wrapped dsaText).funcs.lookup "gather" = some gatherF := by kernel_rfl

variable {d : Nat} (hd : d < 2 ^ 64)
include hd

theorem r0_44 (h : OnTerms "fastpq_dsa_r0_44_terms_portable" (r0 T 64 mldsa44 0).total) : Follows "fastpq_dsa_r0_44_portable" (r0 T 64 mldsa44 d).total := fun X Λ =>
  gathered_touching (A := [.both 1024 64]) (B := [scratch]) (swap := false) (len := 128) (τ := 39) (by kernel_rfl) gather_is (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id)
    (by kernel_rfl) rfl rfl (by decide) (by decide) (by decide) hd
theorem z_44 (h : OnTerms "fastpq_dsa_z_44_terms_portable" (z T 64 mldsa44 0).total) : Follows "fastpq_dsa_z_44_portable" (z T 64 mldsa44 d).total := fun X Λ =>
  gathered_touching (A := [.output (zBytes mldsa44.γ1) 1 64, (loose (zBytes mldsa44.γ1)).tight]) (B := [scratch]) (swap := false) (len := 128) (τ := 39)
    (by kernel_rfl) gather_is (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id) (by kernel_rfl) rfl rfl (by decide) (by decide) (by decide) hd
theorem hint_44 (h : OnTerms "fastpq_dsa_hint44_terms_portable" (hint T 64 mldsa44 0).total) : Follows "fastpq_dsa_hint44_portable" (hint T 64 mldsa44 d).total := fun X Λ =>
  gathered_touching (A := [.output 32, .input 1024 64, .input (w1Bytes mldsa44)]) (B := [scratch]) (swap := true) (len := 512) (τ := 39)
    (by kernel_rfl) gather_is (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id) (by kernel_rfl) rfl rfl (by decide) (by decide) (by decide) hd
theorem verify_row_44 (h : OnTerms "fastpq_dsa_verify_row44_terms_portable" (verifyRow T 64 mldsa44 0).total) :
    Follows "fastpq_dsa_verify_row44_portable" (verifyRow T 64 mldsa44 d).total := fun X Λ =>
  verifying_touching (A := (verifyRow T 64 mldsa44 0).sig.params.take 3) (B := [scratch]) (by kernel_rfl) (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id)
    (by kernel_rfl) rfl rfl rfl rfl hd

theorem r0_65 (h : OnTerms "fastpq_dsa_r0_65_terms_portable" (r0 T 64 mldsa65 0).total) : Follows "fastpq_dsa_r0_65_portable" (r0 T 64 mldsa65 d).total := fun X Λ =>
  gathered_touching (A := [.both 1024 64]) (B := [scratch]) (swap := false) (len := 128) (τ := 49) (by kernel_rfl) gather_is (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id)
    (by kernel_rfl) rfl rfl (by decide) (by decide) (by decide) hd
theorem z_65 (h : OnTerms "fastpq_dsa_z_65_terms_portable" (z T 64 mldsa65 0).total) : Follows "fastpq_dsa_z_65_portable" (z T 64 mldsa65 d).total := fun X Λ =>
  gathered_touching (A := [.output (zBytes mldsa65.γ1) 1 64, (loose (zBytes mldsa65.γ1)).tight]) (B := [scratch]) (swap := false) (len := 128) (τ := 49)
    (by kernel_rfl) gather_is (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id) (by kernel_rfl) rfl rfl (by decide) (by decide) (by decide) hd
theorem hint_65 (h : OnTerms "fastpq_dsa_hint65_terms_portable" (hint T 64 mldsa65 0).total) : Follows "fastpq_dsa_hint65_portable" (hint T 64 mldsa65 d).total := fun X Λ =>
  gathered_touching (A := [.output 32, .input 1024 64, .input (w1Bytes mldsa65)]) (B := [scratch]) (swap := true) (len := 512) (τ := 49)
    (by kernel_rfl) gather_is (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id) (by kernel_rfl) rfl rfl (by decide) (by decide) (by decide) hd
theorem verify_row_65 (h : OnTerms "fastpq_dsa_verify_row65_terms_portable" (verifyRow T 64 mldsa65 0).total) :
    Follows "fastpq_dsa_verify_row65_portable" (verifyRow T 64 mldsa65 d).total := fun X Λ =>
  verifying_touching (A := (verifyRow T 64 mldsa65 0).sig.params.take 3) (B := [scratch]) (by kernel_rfl) (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id)
    (by kernel_rfl) rfl rfl rfl rfl hd

theorem r0_87 (h : OnTerms "fastpq_dsa_r0_87_terms_portable" (r0 T 64 mldsa87 0).total) : Follows "fastpq_dsa_r0_87_portable" (r0 T 64 mldsa87 d).total := fun X Λ =>
  gathered_touching (A := [.both 1024 64]) (B := [scratch]) (swap := false) (len := 128) (τ := 60) (by kernel_rfl) gather_is (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id)
    (by kernel_rfl) rfl rfl (by decide) (by decide) (by decide) hd
theorem z_87 (h : OnTerms "fastpq_dsa_z_87_terms_portable" (z T 64 mldsa87 0).total) : Follows "fastpq_dsa_z_87_portable" (z T 64 mldsa87 d).total := fun X Λ =>
  gathered_touching (A := [.output (zBytes mldsa87.γ1) 1 64, (loose (zBytes mldsa87.γ1)).tight]) (B := [scratch]) (swap := false) (len := 128) (τ := 60)
    (by kernel_rfl) gather_is (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id) (by kernel_rfl) rfl rfl (by decide) (by decide) (by decide) hd
theorem hint_87 (h : OnTerms "fastpq_dsa_hint87_terms_portable" (hint T 64 mldsa87 0).total) : Follows "fastpq_dsa_hint87_portable" (hint T 64 mldsa87 d).total := fun X Λ =>
  gathered_touching (A := [.output 32, .input 1024 64, .input (w1Bytes mldsa87)]) (B := [scratch]) (swap := true) (len := 512) (τ := 60)
    (by kernel_rfl) gather_is (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id) (by kernel_rfl) rfl rfl (by decide) (by decide) (by decide) hd
theorem verify_row_87 (h : OnTerms "fastpq_dsa_verify_row87_terms_portable" (verifyRow T 64 mldsa87 0).total) :
    Follows "fastpq_dsa_verify_row87_portable" (verifyRow T 64 mldsa87 d).total := fun X Λ =>
  verifying_touching (A := (verifyRow T 64 mldsa87 0).sig.params.take 3) (B := [scratch]) (by kernel_rfl) (h X Λ) rfl (by kernel_rfl) rfl rfl (fun _ => id)
    (by kernel_rfl) rfl rfl rfl rfl hd

end PQ.Dsa.Portable
