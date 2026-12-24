import Aggregate.Honest.Statement.PairsTest
import Aggregate.Honest.Statement.Registration
import Aggregate.RingForm.Statement.Circuit
import Aggregate.Trees.Statement.Zero
import Aggregate.Unregistered.Statement.Circuit
open Aggregate.Iop.KeyLists Aggregate.Unregistered

/-!
# Tests that a header is the registration of a key list, and that a commitment is that of a table of pairs

The first test serves the ring form and the tree, for lists of at most 256 keys with unit weights. The second serves the form for unregistered keys at 64 slots. The
streams are data: that they are hashes lies outside, as in the games. Each test serves the least size class and hashes 2^22 rows. The script run/aggregate-forms.sh runs
them as compiled code, the first on the header of the ring form's sample alone and the second against the verifier's constant for 64 slots. The scripts
run/aggregate-registered-ring.sh and -table.sh prove these two cases in the kernel; `Honest.Registered.Serves` joins them to the samples.
-/

namespace Aggregate.Honest.Reg.Pair
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Fips204 Digest.Family
open Aggregate.Iop.KeyLists (Salt addr cleared)
open Common (Bytes)

/-- The 32 rows of the pair of a stream, in half `h`. -/
def pairRows (h : ℕ) (x : Draws 8600) : Array (Array ℕ) :=
  let v := (keptIn x).toArray
  Array.ofFn (n := 32) fun c => Array.ofFn (n := 256) fun u => v.getD (4096 * (c / 16) + 16 * u + c % 16) 0 % prime h

/-- The test on keys with their streams, the absent key, the salt and the words of a header with the given version byte. -/
def test (version : ℕ) (keys : List (Bytes × Draws 8600)) (absent : Bytes) (σ : Salt) (com : List Word) : Bool :=
  let sw := (MessageClaim.chunks8 (List.ofFn σ)).map BitVec.toFin
  let R : Rows := #[((keys.map fun k => keyRows true k.1 ++ pairRows 0 k.2) ++ [keyRows false absent]).toArray,
    (keys.map fun k => Array.replicate 37 #[] ++ pairRows 1 k.2).toArray]
  keys ≠ [] && keys.length ≤ 256 && (keys.map fun k => squeeze 136 k.1 8).Nodup &&
  keys.all (fun k => k.1.length = 1952 && 8192 ≤ (keptIn k.2).length) &&
  (absent :: keys.map Prod.fst).all (fun pk => (matrix (pkDecode ml65 pk).1).isSome) &&
  com = wd (version + 2 ^ 8 + 2 ^ 32 * keys.length) ::
    (root ⟨8, 44, 160, 86, 362506, [8, 3, 8, 512, 25, 19, 4, 2, 1, keys.length.toUInt64]⟩ R keys.length
      ((List.range 7).map fun i => (cleared i (sw.getD i 0)).val.toUInt64)).map (·.toFin) ++ sw

/-- The commitment to the pairs of 48 streams, in the slots from 16 on, under the salt `ts`. -/
def top (ts : List UInt64) (streams : List (Draws 8600)) : List UInt64 :=
  let half (h : ℕ) := (List.replicate 16 #[] ++ streams.map fun x => Array.replicate 37 #[] ++ pairRows h x).toArray
  root ⟨6, 28, 80, 78, 624138, [6, 3, 6, 512, 20, 19, 4, 2, 1, 64]⟩ #[half 0, half 1] 64 ts

/-- **The ring form.** On each table with these streams at the keys' addresses, registration takes the list, and its header at
the built circuit is the given one. -/
def Ring : Prop := ∀ F₀ file P sol keys σ com, F₀.eA = Built.expand → test 0x77 keys F₀.absent σ com = true →
  let l := keys.map fun k => (k.1, 1)
  (∃ T : RingForm.Table, ∀ k ∈ keys, T (addr k.1) = k.2) ∧ ∀ T : RingForm.Table, (∀ k ∈ keys, T (addr k.1) = k.2) →
    RingForm.Taken T l ∧ build (RingForm.fixed F₀ file P sol) 0x77 l (RingForm.pairs T l) σ = cut com
/-- **The tree.** The same, where the root comes from the inner hash. -/
def Tree : Prop := ∀ (F : Tree.Fixed) absent keys σ com, test 0x6f keys absent σ com = true →
  let l := keys.map fun k => (k.1, 1)
  (∃ T : Tree.Table, ∀ k ∈ keys, T (addr k.1) = k.2) ∧ ∀ T : Tree.Table, (∀ k ∈ keys, T (addr k.1) = k.2) →
    Tree.Taken T l ∧ Tree.build (F.hashed absent) T l σ = cut com
/-- **Unregistered keys.** On each table that begins with these streams, the built commitment for 64 slots is `top`. -/
def Any : Prop := ∀ (ts : List UInt64) key file P (streams : List (Draws 8600)) (T : digest.Table), streams.length = 48 →
  (∀ x ∈ streams, 8192 ≤ (keptIn x).length) → (∀ i (h : i < streams.length), T (.ofNat _ i) = streams[i]) →
  List.ofFn ((fixed (ts.map (·.toNat)) key file P).top 6 T) = (top ts streams).map (·.toFin)

end Aggregate.Honest.Reg.Pair
