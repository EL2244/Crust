import Proof.Dsa.Forms
import Proof.Dsa.Table
import Proof.Top.Pools
import Proof.Top.Find
/-! # The routines that each target calls -/
namespace PQ.Dsa
open Top Spec.Dsa
variable [π : Perm]

structure Build where
  (name wipe : String)
  pool : List (String × Family)
  (sample eta challenge ring terms : String)
  shape : Shape

def Build.commons (B : Build) : List (String × Common × Nat) := callsOf B.pool

def constants (g : Sig) : List Nat := g.params.filterMap fun | .const v => some v | _ => none

def Build.common (B : Build) : List Nat → Common
  | [0, i] => (B.commons.getD i ("", .spoil 0, 0)).2.1
  | [1, n] => .wipe B.shape.a64 n
  | [2, n] => .memcmp n
  | [3, n] => .spoil n
  | _ => .spoil 0

/-- Names, tags, and how many of the constant arguments belong to the tag. -/
def Build.names (B : Build) (N : Nat) : List (String × Nat × Nat) :=
  let η := if N = 65 then "4" else "2"
  let γ := if N = 44 then "17" else "19"
  let f (name target : String) := "fastpq_dsa_" ++ name ++ "_" ++ target
  let n := toString N
  [(f "sample" B.sample, 100, 1), (f ("eta" ++ η) B.eta, 101, 0), (f "challenge" B.challenge, 102, 1), (f ("pack_eta" ++ η) B.eta, 103, 0),
   (f "ntt_small" B.ring, 104, 0), (f ("key_row" ++ n) B.ring, 105, 0), (f ("windows" ++ η) B.terms, 106, 0), (f ("mask_ntt" ++ γ) B.ring, 107, 0),
   (f ("commit_row" ++ n) B.ring, 108, 0), (f ("r0_" ++ n) B.terms, 109, 1), (f ("z_" ++ n) B.terms, 110, 1), (f "prepare_t0" B.terms, 111, 0),
   (f ("hint" ++ n) B.terms, 112, 1), (f ("z_ntt" ++ n) B.ring, 113, 0), (f "prepare_t1" B.ring, 114, 0), ("verify_c", 115, 0),
   (f ("verify_row" ++ n) B.ring, 116, 1), ("spread", 117, 0), ("pack_hints", 118, 0), ("unpack_hints", 119, 0), ("message_state", 120, 0),
   (f ("mask_ntt" ++ γ ++ "_with") B.ring, 121, 0), (f ("commit_row" ++ n ++ "_with") B.ring, 122, 0),
   (B.wipe, 1, 1), ("memcmp", 2, 1), ("spoil", 3, 1)]

def Build.pick (B : Build) (N : Nat) (f : String) (c : List Nat) : Option (List Nat) :=
  match (B.names N).lookup f with
  | some x => if x.1 = 120 ∧ c ≠ [0] ∧ N ≠ 0 then none else some (x.1 :: c.take x.2)
  | none => (B.commons.findIdx? fun e => e.1 = f && (constants (@Common.meaning Spec.Keccak.onLanes 0 e.2.1).sig).isPrefixOf c).map ([0, ·])

def setOf (n : Nat) : Params := if n = 44 then mldsa44 else if n = 65 then mldsa65 else mldsa87

/-- The routines of ML-DSA in assembly; n is the parameter set, f the distance of the terms. -/
inductive Own where
  | sample (blocks : Nat) | eta (η : Nat) | challenge (len τ : Nat) | packEta (η : Nat) | nttSmall | keyRow (n : Nat) | windows (η : Nat)
  | maskNtt (log : Nat) | commitRow (n : Nat) | r0 (n f : Nat) | z (n f : Nat) | prepareT0 | hint (n f : Nat) | zNtt (n : Nat) | prepareT1
  | verifyRow (n f : Nat) | maskWith (log : Nat) | commitWith (n : Nat)
  deriving DecidableEq

def Own.meaning (T : Target) (s : Nat) : Own → Meaning
  | .sample b => Dsa.sample T 0 b
  | .eta η => Dsa.eta T 0 η
  | .challenge len τ => Dsa.challenge T 0 len τ
  | .packEta η => (Dsa.packEta T s η).total
  | .nttSmall => (Dsa.nttSmall T s).total
  | .keyRow n => (Dsa.keyRow T s (setOf n)).total
  | .windows η => Dsa.windows T s η
  | .maskNtt log => Dsa.maskNtt T s (2 ^ log)
  | .commitRow n => (Dsa.commitRow T s (setOf n)).total
  | .r0 n f => (Dsa.r0 T s (setOf n) f).total
  | .z n f => (Dsa.z T s (setOf n) f).total
  | .prepareT0 => Dsa.prepareT0 T s
  | .hint n f => (Dsa.hint T s (setOf n) f).total
  | .zNtt n => Dsa.zNtt T s (setOf n)
  | .prepareT1 => Dsa.prepareT1 T s
  | .verifyRow n f => (Dsa.verifyRow T s (setOf n) f).total
  | .maskWith log => carrying (Dsa.maskNtt T s (2 ^ log))
  | .commitWith n => carrying (Dsa.commitRow T s (setOf n)).total

def ownOf (n : Nat) : List Nat → Option Own
  | [100, b] => some (.sample b)
  | [101] => some (.eta (setOf n).η)
  | [102, len] => some (.challenge len (setOf n).τ)
  | [103] => some (.packEta (setOf n).η)
  | [104] => some .nttSmall
  | [105] => some (.keyRow n)
  | [106] => some (.windows (setOf n).η)
  | [107] => some (.maskNtt (if n = 44 then 17 else 19))
  | [108] => some (.commitRow n)
  | [109, f] => some (.r0 n f)
  | [110, f] => some (.z n f)
  | [111] => some .prepareT0
  | [112, f] => some (.hint n f)
  | [113] => some (.zNtt n)
  | [114] => some .prepareT1
  | [116, f] => some (.verifyRow n f)
  | [121] => some (.maskWith (if n = 44 then 17 else 19))
  | [122] => some (.commitWith n)
  | _ => none

def symbol (name target : String) : String := "fastpq_dsa_" ++ name ++ "_" ++ target

def samplers (t : String) : List (String × Own) := [1, 2, 3, 4, 5].map fun b => (symbol "sample" t, .sample b)
def etas (t : String) : List (String × Own) :=
  [(symbol "eta2" t, .eta 2), (symbol "eta4" t, .eta 4), (symbol "pack_eta2" t, .packEta 2), (symbol "pack_eta4" t, .packEta 4)]
def challenges (t : String) : List (String × Own) := [136, 272].flatMap fun len => [39, 49, 60].map fun τ => (symbol "challenge" t, .challenge len τ)
def sets : List (String × Nat) := [("44", 44), ("65", 65), ("87", 87)]
def rings (t : String) : List (String × Own) :=
  [(symbol "ntt_small" t, .nttSmall), (symbol "prepare_t1" t, .prepareT1), (symbol "mask_ntt17" t, .maskNtt 17), (symbol "mask_ntt19" t, .maskNtt 19)] ++
  sets.flatMap fun (s, n) => [(symbol ("z_ntt" ++ s) t, .zNtt n), (symbol ("key_row" ++ s) t, .keyRow n), (symbol ("commit_row" ++ s) t, .commitRow n)] ++
    (List.range (setOf n).k).map fun i => (symbol ("verify_row" ++ s) t, .verifyRow n (1600 * i))
def termed (t : String) : List (String × Own) :=
  [(symbol "prepare_t0" t, .prepareT0), (symbol "windows2" t, .windows 2), (symbol "windows4" t, .windows 4)] ++
  sets.flatMap fun (s, n) => (List.range (setOf n).k).map (fun i => (symbol ("hint" ++ s) t, .hint n (1600 * i))) ++
    (List.range (setOf n).k).map (fun i => (symbol ("r0_" ++ s) t, .r0 n (832 * ((setOf n).l + i)))) ++
    (List.range (setOf n).l).map fun j => (symbol ("z_" ++ s) t, .z n (832 * j))
def woven (t : String) : List (String × Own) :=
  [(symbol "mask_ntt17_with" t, .maskWith 17), (symbol "mask_ntt19_with" t, .maskWith 19), (symbol "commit_row44_with" t, .commitWith 44),
   (symbol "commit_row65_with" t, .commitWith 65), (symbol "commit_row87_with" t, .commitWith 87)]

def Build.own (B : Build) : List (String × Own) :=
  samplers B.sample ++ etas B.eta ++ challenges B.challenge ++ rings B.ring ++ termed B.terms ++ if B.ring = "neon" then woven B.ring else []

def Build.stack (B : Build) : Nat := if B.shape.a64 then 160 else 64

def strict : List Nat → Bool
  | [117] | [118] | [119] | [120] => true
  | _ => false

def policy : Policy := ⟨["entry", "small", "challenge"], [], ["attempt"], ["verify", "sign", "keep", "attempt", "fastpq_mldsa", "forget", "memcmp"]⟩

def avx2 : Build := ⟨"avx2", "fastpq_edge_wipe_avx2", avx2Pool, "avx2", "avx2", "avx2", "avx2", "avx2", x86 8⟩
def avx512y : Build := ⟨"avx512y", "fastpq_edge_wipe_avx2", avx512yPool, "avx512y", "avx2", "avx512y", "avx512y", "avx512y", x86 8⟩
def avx512 : Build := ⟨"avx512", "fastpq_edge_wipe_avx512", avx512Pool, "avx512", "avx512", "avx512y", "avx512", "avx512", x86 16⟩
def zen : Build := ⟨"zen", "fastpq_edge_wipe_avx512", zenPool, "avx512", "avx512", "avx512y", "avx512", "avx512", x86 16⟩
def neonB : Build := ⟨"neon", "fastpq_edge_wipe_neon", neonPool, "neon", "neon", "neon", "neon", "neon", neon⟩
def sha3 : Build := ⟨"sha3", "fastpq_edge_wipe_neon", sha3Pool, "neon", "neon", "neon", "wide", "neon", neon⟩
def v2 : Build := ⟨"v2", "fastpq_edge_wipe_neon", v2Pool, "neon", "neon", "neon", "wide", "neon", neon⟩
def apple : Build := ⟨"apple", "fastpq_edge_wipe_neon", applePool, "neon", "neon", "neon", "wide", "neon", neon⟩

end PQ.Dsa
