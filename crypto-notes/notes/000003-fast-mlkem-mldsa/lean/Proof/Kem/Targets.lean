import Proof.Kem.Table
import Proof.Kem.Top
import Proof.Kem.Run.Lists
import Proof.Top.Pools
/-! # The routines that each target calls -/
namespace PQ.Kem
open Keccak Top
variable [Perm]

abbrev Entry := String × Call × Nat

def pool (l : List (String × Family)) : List Entry := (callsOf l).map fun e => (e.1, .common e.2.1, e.2.2)
def samples (name : String) : List Entry := [1, 3].map fun b => (name, .sample b, 0)

def arithmetic (js : List (String × List Job × Nat)) (ss : List (String × Nat × Nat)) : List Entry :=
  js.map (fun e => (e.1, .jobs e.2.1, e.2.2)) ++ ss.map fun e => (e.1, .select e.2.1, e.2.2)

structure Build where
  name : String
  L : Layout
  wipe : String
  calls : List Entry

def constants (g : Sig) : List Nat := g.params.filterMap fun | .const v => some v | _ => none

def Build.pick (B : Build) (f : String) (c : List Nat) : Option (List Nat) :=
  if f = B.wipe then some (1 :: c) else if f = "memcmp" then some (2 :: c) else
  (B.calls.findIdx? fun e => e.1 = f && (constants (@Call.meaning Spec.Keccak.onLanes B.L.T 0 e.2.1).sig).isPrefixOf c).map ([0, ·])

def Build.table (B : Build) : List Nat → Option (Call × Nat)
  | [0, i] => B.calls[i]?.map (·.2)
  | [1, n] => some (.common (.wipe B.L.T.a64 n), 0)
  | [2, n] => some (.common (.memcmp n), 0)
  | _ => none

def Build.meaning (B : Build) (tag : List Nat) : Meaning :=
  match B.table tag with
  | some c => c.1.meaning B.L.T c.2
  | none => { sig := { a64 := false, params := [] }, pre _ := False, post _ _ := False }

/-- The tag is one of the function. -/
def Build.named (B : Build) (f : String) : List Nat → Bool
  | [0, i] => B.calls[i]?.any (·.1 = f)
  | [1, n] => f = B.wipe && 0 < n && n % 64 = 0 && n ≤ 131072
  | [2, _] => f = "memcmp"
  | _ => false

def neonKem : List Entry := samples "fastpq_kem_sample_neon" ++ arithmetic neonJobs neonSelects ++
  neonRiding.map fun e => (e.1, .riding e.2.1 e.2.2.1 e.2.2.2.1, e.2.2.2.2)
def avx2Kem : List Entry := samples "fastpq_kem_sample_avx2" ++ arithmetic avx2Jobs avx2Selects
def avx512yKem : List Entry := samples "fastpq_kem_sample_avx512y" ++ arithmetic avx512yJobs avx512ySelects
def avx512Kem : List Entry := samples "fastpq_kem_sample_avx512" ++ arithmetic avx512Jobs avx512Selects

def avx2Build : Build := ⟨"avx2", ⟨avx2, true⟩, "fastpq_edge_wipe_avx2", avx2Kem ++ pool avx2Pool⟩
def avx512yBuild : Build := ⟨"avx512y", ⟨avx512y, true⟩, "fastpq_edge_wipe_avx2", avx512yKem ++ pool avx512yPool⟩
def avx512Build : Build := ⟨"avx512", ⟨avx512, true⟩, "fastpq_edge_wipe_avx512", avx512Kem ++ pool avx512Pool⟩
def zenBuild : Build := ⟨"zen", ⟨avx512, true⟩, "fastpq_edge_wipe_avx512", avx512Kem ++ pool zenPool⟩
def neonBuild : Build := ⟨"neon", ⟨Kem.neon, false⟩, "fastpq_edge_wipe_neon", neonKem ++ pool neonPool⟩
def sha3Build : Build := ⟨"sha3", ⟨Kem.neon, false⟩, "fastpq_edge_wipe_neon", neonKem ++ pool sha3Pool⟩
def v2Build : Build := ⟨"v2", ⟨Kem.neon, false⟩, "fastpq_edge_wipe_neon", neonKem ++ pool v2Pool⟩
def appleBuild : Build := ⟨"apple", ⟨Kem.neon, false⟩, "fastpq_edge_wipe_neon", neonKem ++ pool applePool⟩

end PQ.Kem
