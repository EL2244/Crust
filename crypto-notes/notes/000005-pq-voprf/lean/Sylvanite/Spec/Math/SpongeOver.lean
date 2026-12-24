import Sylvanite.Spec.SpongeOver
import Sylvanite.Spec.Lemmas.Math.WordSponge
/-!
The sponge over any function on lists of words: blocks, absorbing, the state after the message so far, and `xorIn` as
`xorBlock` on lists.
-/
namespace Sylvanite.Over
open Fips202 hiding mid mid_nil absorb absorbed absorb_append absorb_one mid_block length_absorb length_mid mid_snoc absorbed_eq mid_of_dvd mid_rest
open Hash hiding midW midW_len midW_nil midW_snoc padW padW_short

def onList (f : KState → KState) (s : List Word) : List Word := List.ofFn (f fun i => s.getD i 0)

def block (f : KState → KState) (s : List Word) (b : List Byte) : List Word := onList f (xorBlock s b)

def absorb (f : KState → KState) (rate : ℕ) (s : List Word) (p : List Byte) : List Word :=
  (blocks rate (p.length / rate) p).foldl (block f) s

def absorbed (f : KState → KState) (rate : ℕ) (suffix : Byte) (m : List Byte) : List Word :=
  absorb f rate zeroState (pad rate suffix m)

variable {f : KState → KState}

/-- The state when the message so far is `m`. -/
def mid (f : KState → KState) (rate : Nat) (m : List (BitVec 8)) : List (BitVec 64) :=
  let n := rate * (m.length / rate)
  xorBlock (absorb f rate zeroState (m.take n)) (m.drop n)

theorem ofFn_xorIn (s : KState) (b : List Byte) : List.ofFn (xorIn s b) = xorBlock (List.ofFn s) b := by
  apply ext_getD 0#64 (by simp [length_xorBlock])
  intro k hk
  rw [getD_xorBlock _ _ _ (by simpa using hk), getD_of_lt _ hk, getD_of_lt _ (by simpa using hk),
    List.getElem_ofFn, List.getElem_ofFn]
  rfl

end Sylvanite.Over
