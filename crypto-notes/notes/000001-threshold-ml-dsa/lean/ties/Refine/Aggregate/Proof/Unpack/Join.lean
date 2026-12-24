import Refine.Aggregate.Proof.Unpack.Plain
import Refine.Aggregate.Statement.Packed.Test
/-! # The packed list decodes to the plain list, from tests that the kernel can run

ties/test/aggregate-unpack-run.sh writes modules that hold the tables and run these tests in pieces. -/

namespace Refine.Aggregate.Unpack

open Packed Packed.Dec Aggregate.Kernel Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Kernel.Files

variable (T : Tabs) (A : Aux) (s : Cd)

/-- Byte i of a table with 32 bytes in a leaf, entry i of one with sixteen entries of 32 bits, and the rows and the pattern that a number holds. -/
noncomputable def byteOf (t : NT) (i : Nat) : Nat := lit (i >>> 5) fun h => (getK t h >>> (8 * (i &&& 31))) % 256
@[inherit_doc byteOf]
noncomputable def wordOf (t : NT) (i : Nat) : Nat := lit (i >>> 4) fun h => (getK t h >>> (32 * (i &&& 15))) % 4294967296
@[inherit_doc byteOf]
def rowsAt : Nat → Nat → Keys
  | 0, _ => []
  | k + 1, n => lit (f16 n 0) fun a => lit (f16 n 16) fun b => lit (f16 n 32) fun c => lit (n >>> 48) fun m => [a, b, c] :: rowsAt k m
@[inherit_doc byteOf]
def patAt : Nat → Nat → Ents
  | 0, _ => []
  | k + 1, n => lit (f16 n 0) fun a => lit ((n >>> 16) % 2 ^ 256) fun b => lit (n >>> 272) fun m => (a, b) :: patAt k m

theorem byteOf_lt (t i) : byteOf t i < 256 := Nat.mod_lt _ (by decide)

noncomputable def startK' (mu m i : Nat) : Bool :=
  rdK T 0 0 fun a j => Nat.beq a mu && rdK T 0 j fun b j => Nat.beq b m && rdK T 0 j fun c j => Nat.beq c 4 &&
    rdK T 0 j fun x j => Nat.beq x 16 && loopK (typeK T A.dims) 16 0 j (Nat.beq i)

noncomputable def countK (item : Nat → Nat → (Nat → Bool) → Bool) (ch n i j : Nat) : Bool :=
  rdK T ch i fun x i => Nat.beq x n && loopK item n 0 i (Nat.beq j)

/-- After k templates from read i, the count of reads is j. -/
def Templates (i k j : Nat) : Prop := Reach templateStep (Tabbed T s (rowsOf T A)) (#[], at' T.num s i) k j
/-- After the blocks of k templates from read i, the state is x. -/
def Blocks (i k : Nat) (x : Far) : Prop := Reach (fun j t => readBlocks (setsOf T) (coefs T) (j % 2 ^ 32) t)
  (fun _ x t => t = farOf T A s x) (#[], ⟨[], [], 0, 0⟩, at' T.num s i) k x

variable {T A s}

theorem Templates.zero {i} : Templates T A s i 0 i := rfl
theorem Templates.next (g : Good T.num s T.N) {i k j n j'} (k' : Nat) (r : Templates T A s i k j)
    (e : loopK (templateK T A) n k j (Nat.beq j') = true) (hk : Nat.beq k' (k + n) = true := by decide +kernel) : Templates T A s i k' j' :=
  Reach.next (template_follows g) (fun _ _ => Nat.eq_of_beq_eq_true) k' r e hk
theorem Blocks.zero {i} : Blocks T A s i 0 (0, ⟨[], [], 0, 0⟩, i) := rfl
theorem Blocks.next (g : Good T.num s T.N) {i k x n x'} (k' : Nat) (r : Blocks T A s i k x)
    (e : loopK (blocksK T A) n k x (eqFar x') = true) (hk : Nat.beq k' (k + n) = true := by decide +kernel) : Blocks T A s i k' x' :=
  Reach.next (blocks_follows g) eqFar_eq k' r e hk

theorem decode_eq (g : Good T.num s T.N) {mu m i₁ i₂ i₃ i₄ i₅ i₆ i₇ w i₈} (h₁ : startK' T A mu m i₁ = true) (dl : A.dims.length = 16)
    (h₂ : countK T (kvK T) 3 T.nK i₁ i₂ = true) (h₃ : countK T (coefK T) 3 T.nC i₂ i₃ = true) (h₄ : countK T (patK T) 3 T.nP i₃ i₄ = true)
    (h₅ : rdK T 3 i₄ (fun x j => Nat.beq x A.T && Nat.beq j i₅) = true) (h₆ : Templates T A s i₅ A.T i₆)
    (h₇ : countK T (setK' T) 18 T.sets.length i₆ i₇ = true) (h₈ : Blocks T A s i₇ A.T (T.M, w, i₈))
    (b : Upto (builtK T A) A.T) (lt : ∀ k < A.T, ∀ e ∈ A.ents k, e.1 < 2 ^ 14)
    (o : Upto (orderK T) T.M) (u : Upto (sortedK T A) (T.M - 1)) : decodeFrom s = listOf T A mu m := by
  obtain ⟨_, _, e₁, k₁⟩ := rd g h₁
  rw [Bool.and_eq_true, Nat.beq_eq] at k₁
  obtain ⟨_, _, e₂, k₂⟩ := rd g k₁.2
  rw [Bool.and_eq_true, Nat.beq_eq] at k₂
  obtain ⟨_, _, e₃, k₃⟩ := rd g k₂.2
  rw [Bool.and_eq_true, Nat.beq_eq] at k₃
  rw [k₁.1] at e₁; rw [k₂.1] at e₂; rw [k₃.1] at e₃
  have r₁ := (type_returns g A.dims).counted g k₃.2
  have r₂ := (kv_returns g).counted g h₂
  have r₃ : counted 3 _ _ = (coefs T, _) := (coef_returns g).counted g h₃
  have r₄ := (pat_returns g).counted g h₄
  have r₅ : readTemplates (at' T.num s i₄) = (tab (rowsOf T A) A.T, at' T.num s i₆) := by
    obtain ⟨x, j, e, h⟩ := rd g h₅
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    simp only [readTemplates, e, h.1, h.2]
    exact h₆
  have r₇ : counted 18 _ _ = (setsOf T, _) := (set_returns g).counted g h₇
  have r₈ : readTerms A.T (setsOf T) (coefs T) (at' T.num s i₇) = farOf T A s (T.M, w, i₈) := h₈
  replace e₁ : v 0 s = _ := e₁
  simp only [decodeFrom, e₁, e₂, e₃, r₁, r₂, r₃, r₄, r₅, r₇, tab_size, r₈, farOf, keys_sorted o u, listOf, RList.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [tab, ← dl]; exact (eq_range fun k x h => by simp [List.getD, h]).symm
  · rw [show (tab (rowsOf T A) A.T).toList = (List.range A.T).map (rowsOf T A) from rfl, List.map_map]
    exact List.map_congr_left fun k hk => built_eq (b k (List.mem_range.1 hk)) (lt k (List.mem_range.1 hk))
  · rw [tab, List.map_map]; rfl

/-- The test on the files of a system passes if its prefix passes, the packed file holds the bytes of a table, and these decode to the plain list. -/
theorem packed_of {d : Dump} {cls head packed plain n mu m : Nat} {f : Nat → Nat} (p : prefixTest cls (d.list head) = true)
    (bytes : ((d.list packed).map UInt8.toNat).toArray = tab f n) (dec : decodeFrom (coded (tab f n)) = listOf T A mu m)
    (read : ∃ L, Tie.read (d.list plain) = some L ∧ ofPlain L = listOf T A mu m) :
    packedTest cls (d.list head) (d.list packed) (d.list plain) = true := by
  obtain ⟨L, r, e⟩ := read
  simp only [packedTest, p, r, Bool.true_and, decide_eq_true_eq]
  rw [Packed.dec, bytes, dec, e]

end Refine.Aggregate.Unpack
