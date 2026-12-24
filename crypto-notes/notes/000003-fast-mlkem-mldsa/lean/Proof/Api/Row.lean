import TCB.Public
import TCB.Standins
/-! # The form of the functions of `api.c` -/
namespace PQ.Api
open NistP.Edge PQ.Top

/-- A line of `api.h`. `strings` are the arguments that are followed by their length; `spare` takes their place if it is 0. -/
structure Row where
  name : String
  kib : Nat
  arity : Nat
  status : Bool
  way : Way
  strings : List Nat := []
  spare : Nat := 0

def u32 : Ty := ⟨32, false, true⟩
def masked (x k : Nat) : Code := .bin .and u32 (.get x) (.num k)

namespace Row
variable (r : Row) (arm : Bool)

def lead : Nat := (first 0 r.way).length
/-- The variable that holds `cpu`. -/
def cpu : Nat := if r.lead = 1 then 0 else r.arity
def keyed : Bool := r.way matches .key _
def returns : Bool := r.status || r.way matches .key _

def argument (i : Nat) : Code :=
  if i ∈ r.strings then .ite (.get (r.lead + i + 1)) (.get (r.lead + i)) (.get (r.lead + r.spare)) else .get (r.lead + i)

/-- The arguments that the target gets. -/
def inner (args : List Val) : List Val := (List.range r.arity).map fun i =>
  if i ∈ r.strings ∧ args[i + 1]! = .int 0 then args[r.spare]! else args[i]!

def case (target leave : String) (last : Bool) (x : Nat) : Code :=
  let call := calling (r.name ++ "_" ++ target) ((List.range r.arity).map r.argument)
  let exit := if arm then calling "arm_leave" [.get r.cpu, .get x, .get (x + 1)] else calling leave [.get x, .get (x + 1)]
  let exit := if r.returns then .ret exit else .seq exit (.ret .unset)
  let exit := if last then .seq (calling "fastpq_edge_clear_portable" [.num r.kib]) exit else exit
  let exit := match r.way with
    | .stores j n => .seq (calling "seal" [.get (j + 1), .num n, if last then masked 0 0xffffff00 else .get 0, .get (x + 1)]) exit
    | _ => exit
  .seq (.set x (if arm then calling "arm_enter" [.get r.cpu] else calling "fastpq_edge_enter_x86" []))
    (.seq (.set (x + 1) (if r.status then call else .seq call (.num 1))) exit)

def chain : List (Nat × String × String) → Nat → Code
  | [], x =>
    let c := r.case arm "portable" "fastpq_edge_leave_sse2" true x
    if r.keyed then .seq (.ite (masked r.cpu 255) (.ret (.num 0)) .unset) c else c
  | e :: l, x => .seq (.ite (.bin .eq u32 (masked r.cpu 255) (.num e.1)) (r.case arm e.2.1 e.2.2 false x) .unset) (chain l (x + 2))

def machines : List (Nat × String × String) :=
  if arm then [(4, "neon", ""), (5, "sha3", ""), (8, "v2", ""), (6, "apple", "")] else
    [(1, "avx2", "fastpq_edge_leave_avx2"), (2, "avx512y", "fastpq_edge_leave_avx512"), (3, "avx512", "fastpq_edge_leave_avx512"),
     (7, "zen", "fastpq_edge_leave_avx512")]

def func : Func :=
  let rest := r.chain arm (machines arm) (r.arity + 1)
  ⟨r.lead + r.arity, r.arity + 11, match r.way with
    | .key j => .seq (.set r.arity (calling "cpu_in" [.get j]))
        (.seq (.ite (.bin .eq u32 (masked r.arity (2 ^ 31)) (.num 0)) (.ret (.num 0)) .unset) rest)
    | .state j => .seq (.set r.arity (.load 4 (.step 1 u64 (.get j) (.num 200)))) rest
    | _ => rest⟩

end Row

def kib (k : Nat) : Code := .bin .mul u64 (.num 1024) (.get k)

def helpers : List (String × Func) :=
  [("cpu_in", ⟨1, 2, .scope 1 (.num 4) 4 (.seq (.copy false (.get 1) (.get 0) (.num 4)) (.ret (.load 4 (.get 1))))⟩),
   ("seal", ⟨4, 5, .scope 4 (.num 4) 4 (.seq (.store 4 (.get 4) (.get 2)) (.seq (.store 4 (.get 4) (.bin .or u32 (.load 4 (.get 4)) (.num (2 ^ 31))))
      (.ite (.get 3) (.copy false (.get 0) (.get 4) (.num 4)) (calling "fastpq_edge_wipe_portable" [.get 0, .get 1]))))⟩),
   ("fastpq_edge_wipe_portable", ⟨2, 2, .seq (.fill (.get 0) (.num 0) (.get 1)) (.get 0)⟩),
   ("fastpq_edge_clear_portable", ⟨1, 2, .seq (.set 1 (.alloca (kib 0))) (.seq (.fill (.get 1) (.num 0) (kib 0)) (.get 1))⟩)]

def armHelpers : List (String × Func) :=
  [("arm_enter", ⟨1, 1, .ret (.ite (.bin .eq u32 (masked 0 256) (.num 0)) (.num 0)
      (.ite (masked 0 512) (calling "fastpq_edge_enter_dit_sb" []) (calling "fastpq_edge_enter_dit" [])))⟩),
   ("arm_leave", ⟨3, 3, .ret (.ite (masked 0 256) (calling "fastpq_edge_leave_dit" [.get 1, .get 2]) (calling "fastpq_edge_leave_neon" [.get 1, .get 2]))⟩)]

def arch (arm : Bool) (text : Program) : Arch := if arm then a64 text else x86 text

def targets : List String := ["avx2", "avx512y", "avx512", "zen", "neon", "sha3", "v2", "apple", "portable"]

/-- The text has the function of the row and the functions that it uses, and the functions that it calls outside are not in it. -/
structure Has (text : Program) (arm : Bool) (r : Row) : Prop where
  func : text.funcs.lookup r.name = some (r.func arm)
  helpers : ∀ e ∈ helpers ++ if arm then armHelpers else [], text.funcs.lookup e.1 = some e.2
  edges : ∀ f ∈ enters ++ leaves, text.funcs.lookup f = none
  outside : ∀ t ∈ targets, text.funcs.lookup (r.name ++ "_" ++ t) = none ∧ r.name ++ "_" ++ t ∉ enters ++ leaves
  kib : r.kib < 2 ^ 32
  cleared : 0 < r.kib ∧ ∃ e ∈ Text.cleared, r.name = "fastpq_" ++ e.1 ∧ r.kib = e.2
  strings : ∀ i ∈ r.strings, i + 1 < r.arity ∧ r.spare < r.arity ∧ i + 1 ∉ r.strings ∧ r.spare ∉ r.strings

def kemRows (s : String) (N ek dk : Nat) : List Row :=
  let n f := "fastpq_mlkem" ++ s ++ "_" ++ f
  [⟨n "keygen", N / 32, 3, false, .given, [], 0⟩, ⟨n "encaps", N / 32, 4, true, .given, [], 0⟩, ⟨n "decaps", N / 32, 3, true, .given, [], 0⟩,
   ⟨n "prepare_ek", 6, 2, true, .stores 0 ek, [], 0⟩, ⟨n "prepare_dk", 6, 2, true, .stores 0 dk, [], 0⟩,
   ⟨n "keygen_prepared", N / 64 + 4, 3, false, .stores 1 dk, [], 0⟩, ⟨n "encaps_prepared", N / 64 + 4, 4, false, .key 2, [], 0⟩,
   ⟨n "decaps_prepared", N / 64 + 4, 3, false, .key 2, [], 0⟩]

def dsaRows (s : String) (N sign sk pk : Nat) : List Row :=
  let n f := "fastpq_mldsa" ++ s ++ "_" ++ f
  [⟨n "keygen", N / 3 + 14, 3, true, .given, [], 0⟩, ⟨n "sign", sign, 7, true, .given, [2, 4], 6⟩, ⟨n "sign_mu", sign, 4, true, .given, [], 0⟩,
   ⟨n "verify", N / 3 + 17, 6, true, .given, [2, 4], 1⟩, ⟨n "verify_mu", N / 3 + 17, 3, true, .given, [], 0⟩,
   ⟨n "prepare_sk", 8, 2, true, .stores 0 sk, [], 0⟩, ⟨n "keygen_prepared", 29, 3, true, .stores 1 sk, [], 0⟩,
   ⟨n "sign_prepared", N / 2 + 27, 7, true, .key 1, [2, 4], 6⟩, ⟨n "sign_prepared_mu", N / 2 + 27, 4, true, .key 1, [], 0⟩,
   ⟨n "prepare_pk", 10, 2, true, .stores 0 pk, [], 0⟩, ⟨n "verify_prepared", 23, 6, true, .key 0, [2, 4], 1⟩,
   ⟨n "verify_prepared_mu", 23, 3, true, .key 0, [], 0⟩]

def absorbRow : Row := ⟨"fastpq_sha3_absorb", 2, 3, false, .state 0, [1], 0⟩
def squeezeRow : Row := ⟨"fastpq_sha3_squeeze", 2, 3, false, .state 0, [1], 0⟩
def muRow : Row := ⟨"fastpq_mldsa_mu", 3, 7, true, .given, [3, 5], 1⟩

def rows : List Row := [absorbRow, squeezeRow, muRow] ++ kemRows "512" 512 3520 5632 ++ kemRows "768" 768 6976 10112 ++
  kemRows "1024" 1024 11584 15744 ++ dsaRows "44" 44 74 29824 23168 ++ dsaRows "65" 65 100 49984 40832 ++ dsaRows "87" 87 142 83264 70784

end PQ.Api
