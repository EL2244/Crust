import Aggregate.Built.Statement
import Aggregate.Honest.Statement.RegistrationTest
import Fips204.Run.Stream
open Aggregate.Iop.KeyLists

/-!
# A test that a header is the registration of a key list

The test computes the rows of the registry from the keys and from the streams of their addresses, and hashes the tree. It serves lists of at most 256 keys with unit
weights. The streams are data: that they are the hashes of the addresses lies outside, as in the games, where the table of streams is drawn. The test serves the
smallest size class, of 2^8 slots, hashing 2^22 rows in roughly 2^26 permutations. On the sample's keys, run/aggregate-register.sh runs it as compiled code;
run/aggregate-registered.sh proves it in the kernel.
-/

namespace Aggregate.Honest.Reg
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Fips204 Fips204.Run Aggregate.Built
open Aggregate.Iop.KeyLists (Salt addr cleared)
open Aggregate.Iop.Mod.Scheme (build)
open Aggregate.Iop.Mod.Fidelity.End (fixed)
open Common (Bytes q)

/-- The first `n` bytes of SHAKE at rate `r`. -/
def squeeze (r : ℕ) (M : Bytes) (n : ℕ) : Array (Fin 256) :=
  let k := (Kept.start r 0x1F M).grow (n / r)
  Array.ofFn (n := n) fun i => (k.read r i).1

/-- ExpandA at the least bound, where each stream is squeezed once. -/
def matrix (rho : Bytes) : Option (Vector (Vector Rq 5) 6) := every fun r => every fun s =>
  let seed := rho ++ integerToBytes s 1 ++ integerToBytes r 1
  let b := squeeze 168 seed 894
  rejNTTPoly ⟨fun _ _ => 0, fun _ i => b.getD i 0⟩ .least seed

/-- The 37 rows of a key: its matrix, its vector times -2^13, and the half bytes of its hash, or 16 at an empty offset. -/
def keyRows (seated : Bool) (pk : Bytes) : Array (Array ℕ) :=
  let key := pkDecode ml65 pk
  let A := (matrix key.1).getD default
  let tr := squeeze 136 pk 64
  Array.ofFn (n := 37) fun c =>
    if c.val < 30 then (intt A[Fin.ofNat 6 (c / 5)][Fin.ofNat 5 c]).toArray.map ZMod.val
    else if c.val < 36 then key.2[Fin.ofNat 6 (c - 30)].toArray.map fun x => (-2 ^ 13 * x % q).toNat
    else Array.ofFn (n := 128) fun u => if seated then (tr.getD (u.val / 2) 0).val >>> (4 * (u.val % 2)) % 16 else 16

/-- The 36 rows of the matrix of a stream, in half `h`. -/
def streamRows (h : ℕ) (x : Digest.Stream) : Array (Array ℕ) :=
  let v := (Digest.kept x).toArray
  Array.ofFn (n := 36) fun c => Array.ofFn (n := 256) fun u => v.getD (256 * c + u) 0 % prime h

variable (keys : List (Bytes × Digest.Stream)) (absent : Bytes) (σ : Salt)

/-- The rows of both halves. -/
def rows : Rows := #[((keys.map fun k => keyRows true k.1 ++ streamRows 0 k.2) ++ [keyRows false absent]).toArray,
  (keys.map fun k => Array.replicate 37 #[] ++ streamRows 1 k.2).toArray]

/-- The test on keys, the absent key, the salt and the words of a header. -/
def test (com : List Word) : Bool :=
  let sw := (MessageClaim.chunks8 (List.ofFn σ)).map BitVec.toFin
  keys ≠ [] && keys.length ≤ 256 && (keys.map fun k => squeeze 136 k.1 8).Nodup &&
  keys.all (fun k => k.1.length = 1952 && 9216 ≤ (Digest.kept k.2).length) &&
  (absent :: keys.map Prod.fst).all (fun pk => (matrix (pkDecode ml65 pk).1).isSome) &&
  com = wd (0x7d + 2 ^ 8 + 2 ^ 32 * keys.length) :: (root (rows keys absent) keys.length
    ((List.range 7).map fun i => (cleared i (sw.getD i 0)).val.toUInt64)).map (·.toFin) ++ sw

/-- **The test is sound.** Tables with these streams at the keys' addresses exist. On each of them registration takes the
list, and its commitment at the built circuit is the header. -/
def Sound : Prop := ∀ F₀ file P sol keys σ com, F₀.eA = expand → test keys F₀.absent σ com = true →
  let l := keys.map fun k => (k.1, 1)
  (∃ T : Addr → Digest.Stream, ∀ k ∈ keys, T (addr k.1) = k.2) ∧
  ∀ T : Addr → Digest.Stream, (∀ k ∈ keys, T (addr k.1) = k.2) → Taken T l ∧
    Mod.Scheme.build (fixed F₀ file P sol) l (mats T l) σ = cut com

end Aggregate.Honest.Reg
