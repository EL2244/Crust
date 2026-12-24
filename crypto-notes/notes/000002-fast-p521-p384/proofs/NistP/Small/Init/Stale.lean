import NistP.Small.Init.NoSeed
/-! # A key or peer with the stamp 0 is refused whatever else it holds -/
open NistP NistP.Small Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
set_option maxRecDepth 100000
namespace NistP.Small.Init

/-- The driver of function a, where the key or peer has the stamp 0 (or, with valid, as the input says). -/
def stale (files : String → Program) (field : String) (D : Dump) (head free : List ℕ) (cpu a : ℕ) (valid := "0") :=
  (files ((caller D head [(a, 32)]).replace "if (in[63] & 255)" s!"if ({valid})" ++ shim (Seam.field field).run (runsFor D a 32) free (paces D cpu a)), D)
def stales (a : ℕ) (valid := "0") := [
  stale (Text.Ifma521.files 0) "ifma521" (Text.Ifma521.dump 3) (Text.Ifma521.head 3) Text.Ifma521.free 3 a valid,
  stale (Text.Ifma384.files 0) "ifma384" (Text.Ifma384.dump 3) (Text.Ifma384.head 3) Text.Ifma384.free 3 a valid,
  stale (Text.Ifma128521.files 0) "ifma128521" (Text.Ifma128521.dump 16387) (Text.Ifma128521.head 16387) Text.Ifma128521.free 16387 a valid,
  stale (Text.Ifma128384.files 0) "ifma128384" (Text.Ifma128384.dump 16387) (Text.Ifma128384.head 16387) Text.Ifma128384.free 16387 a valid,
  stale (Text.Avx2521.files 0) "avx2521" (Text.Avx2521.dump 34) (Text.Avx2521.head 34) Text.Avx2521.free 34 a valid,
  stale (Text.Avx2384.files 0) "avx2384" (Text.Avx2384.dump 34) (Text.Avx2384.head 34) Text.Avx2384.free 34 a valid,
  stale (Text.Mulx521.files 0) "mulx521" (Text.Mulx521.dump 2) (Text.Mulx521.head 2) Text.Mulx521.free 2 a valid,
  stale (Text.Mulx384.files 0) "mulx384" (Text.Mulx384.dump 2) (Text.Mulx384.head 2) Text.Mulx384.free 2 a valid,
  stale (Text.Neon521.files 0) "neon521" (Text.Neon521.dump 12) (Text.Neon521.head 12) Text.Neon521.free 12 a valid,
  stale (Text.Neon384.files 0) "neon384" (Text.Neon384.dump 12) (Text.Neon384.head 12) Text.Neon384.free 12 a valid,
  stale (Text.Words384.files 0) "words384" (Text.Words384.dump 284) (Text.Words384.head 284) Text.Words384.free 284 a valid,
  stale (Text.Sve521.files 0) "sve521" (Text.Sve521.dump 2060) (Text.Sve521.head 2060) Text.Sve521.free 2060 a valid,
  stale (Text.Sve384.files 0) "sve384" (Text.Sve384.dump 2060) (Text.Sve384.head 2060) Text.Sve384.free 2060 a valid]

/-- STATUS: fastp_verify_prepared gives 1 on a key with the stamp 0, as prepare_key leaves a refused one, whatever words its tables and the combs of G hold. -/
theorem key_stale : ∀ x ∈ written% (stales 4), Fails x.1 (Text.entry x.2 4 32) [] := fun x h =>
  fails_walks ((show ∀ x ∈ written% (stales 4), Walks x.1 rules [] (Text.entry x.2 4 32) (keeps []) by each_way [[[]]] (fun _ => Plot.outsRope)) x h)
/-- STATUS: fastp_ecdh_prepared gives 1 and zeros on a peer with the stamp 0, whatever words its tables hold. -/
theorem peer_stale : ∀ x ∈ written% (stales 5), Fails x.1 (Text.entry x.2 5 32) (zeros x.2) := fun x h =>
  fails_walks ((show ∀ x ∈ written% (stales 5), Walks x.1 rules [] (Text.entry x.2 5 32) (keeps (zeros x.2)) by each_way [[[]]] (fun _ => Plot.outsRope)) x h)

end NistP.Small.Init
