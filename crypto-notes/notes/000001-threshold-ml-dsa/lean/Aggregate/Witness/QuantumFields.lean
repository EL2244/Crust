import Aggregate.Proof.QuantumFields
import Aggregate.Outer.Statement.Built
import Aggregate.Flat3.Statement
import Aggregate.Half.Statement
import Aggregate.High.Statement.Outer
import Aggregate.High.Statement.Systems
import Aggregate.More.Statement.Outer
import Aggregate.Registered.Statement
import Aggregate.RingForm.Statement
import Aggregate.RingForm.Statement.Outer
import Aggregate.Statement.Tail
import Aggregate.Trees.Statement.Bounds
import Aggregate.Unregistered.Statement
/-! # The written keyed functions at the types of the built schemes -/
noncomputable section
namespace Aggregate.Quantum.Tables.Witness
open Classical Common Function Digest.Family Iop.KeyLists
open Iop.Compile (Sorts Cell)

/-- Residues and bits at places with the numbers `num`. -/
abbrev residues {Z : Type} (num : Z → ℕ) (L : ℕ) : Fields Z (Fin L → ZMod Digest.P) := cubic.both cubic' (by norm_num) num L
@[inherit_doc residues] abbrev flags {Z : Type} (num : Z → ℕ) (L : ℕ) : Fields Z (Fin L → ZMod 2) := (binary 4).fields num L
/-- The number of an input of the salt function on unregistered keys. -/
def flagged (x : Bool × Iop.CompileOuter.Words (2 ^ 18)) : ℕ := number (2 ^ 64) (x.1.toNat :: x.2.1.map Fin.val)
/-- An identifier of either kind, as nine words. -/
def either : (Fin 8 → Iop.Word) ⊕ (Fin 8 → Iop.Word) → Fin 9 → Fin (2 ^ 64) :=
  Sum.elim (Matrix.vecCons 0) (Matrix.vecCons 1)
/-- Two optional keys as eighteen words, and an input of a check with a named list as a cell under both its keys. -/
def pad (o : Option (Fin 8 → Iop.Word)) : Fin 9 → Fin (2 ^ 64) := o.elim 0 (Matrix.vecCons 1)
@[inherit_doc pad] def both (x : Option (Fin 8 → Iop.Word) × Option (Fin 8 → Iop.Word)) : Fin (9 + 9) → Fin (2 ^ 64) :=
  Fin.append (pad x.1) (pad x.2)
@[inherit_doc pad] def unname {T : Sorts} {I : Type} (c : Option I × Cell (Outer.Named T I)) :
    Option (Option I × Option I) × Cell T :=
  match c.2 with
  | .leaf t x r => (some (c.1, none), .leaf t x r)
  | .node p a b => (some (c.1, none), .node p a b)
  | .keys l => (some (c.1, l.1), .keys l.2)
  | .round b i v m => (some (c.1, none), .round b i v m)
/-- Written keyed functions for the quantum bounds of `Aggregate.Readers.Statement`, in four groups: the hashes of the built
proof systems, the three salt functions, the coins of planted entries with their streams, and the coins of the reductions
to Module-LWE and ring-LWE with the streams alone. The outer proofs at 142 bits share one type of hash, and so do the
whole and the half form at category 3. The bounds for two layers and by position take the keyed hash as a premise and do not
run it. The hash of the inner proof alone has no clause. The bounds read coins and salts from one function on both
kinds of points, which is the pair of two clauses (`keysExist`) where a salt function is read. A short salt is read at one point,
and has no clause. A field of four elements holds no code of addresses. -/
def Serve : Prop := (∀ N,
  (∀ F, Keyed.Wise (E := fun _ : (Outer.system F).In => (Outer.system F).Out) ((bits 15 (input id) 110 64).keyed N) N) ∧
  (∀ F, Keyed.Wise (E := fun _ : (RingForm.Outer.system F).In => (RingForm.Outer.system F).Out)
    ((bits 15 (input id) 110 64).keyed N) N) ∧
  (∀ M len, Keyed.Wise (E := fun _ : (More.system M len).In => (More.system M len).Out) ((bits 15 (input id) 110 64).keyed N) N) ∧
  (∀ F J, Keyed.Wise (E := fun _ : (Tree.system F J).In => (Tree.system F J).Out) ((bits 15 (input id) 110 64).keyed N) N) ∧
  (∀ F, Keyed.Wise (E := fun _ : ((High.engine F).system F).In => ((High.engine F).system F).Out)
    ((bits 15 (input id) 216 64).keyed N) N) ∧
  Keyed.Wise (E := fun _ : Flat.system.In => Flat.system.Out) ((bits 15 (input both ∘ unname) 110 64).keyed N) N ∧
  Keyed.Wise (E := fun _ : Flat3.system.In => Flat3.system.Out) ((bits 15 (input both ∘ unname) 216 64).keyed N) N ∧
  Keyed.Wise (E := fun _ : Half.system.In => Half.system.Out) ((bits 15 (input both ∘ unname) 216 64).keyed N) N ∧
  (∀ (E : Type) [Field E] [Algebra Iop.Fields.K E] [Fintype E] (c : Registered.Coins E) [Fact (c.hw ≤ 8)],
    Keyed.Wise (E := fun _ : (Registered.system c).In => (Registered.system c).Out) ((bits 15 (input either) 216 64).keyed N) N) ∧
  (Keyed.Wise (E := fun _ : SName => Salt) ((bits 14 text 56 8).keyed N) N ∧
    Keyed.Wise (E := fun _ : Tree.Name => Salt) ((bits 14 (text (a := 64 * 16384)) 56 8).keyed N) N ∧
    Keyed.Wise (E := fun _ : Bool × Iop.CompileOuter.Words (2 ^ 18) => Fin 8 → Iop.Word) ((bits 15 flagged 8 64).keyed N) N) ∧
  (Keyed.Wise (E := fun _ : Addr => (Lazy.streams Addr).Coins)
      (((entryCoins module (flags address _) Addr (residues address _)).pair (bits 4 address 9656 48)).keyed N) N ∧
    Keyed.Wise (E := fun _ : Addr => (Streams.pointwise RingForm.source Addr).Coins)
      (((entryCoins (ring 4096) (flags address _) Addr (residues address _)).pair (bits 4 address 8600 48)).keyed N) N ∧
    Keyed.Wise (E := fun _ : Addr => (Streams.pointwise High.source Addr).Coins)
      (((entryCoins (shown 1024) (flags address _) Addr (residues address _)).pair (bits 4 address 8600 48)).keyed N) N ∧
    Keyed.Wise (E := fun _ : Addr => Tree.pointwise.Coins)
      (((entryCoins treeRing (flags address _) Addr (residues address _)).pair (bits 4 address 8600 48)).keyed N) N ∧
    Keyed.Wise (E := fun _ : Fin 1008 => (Streams.pointwise (Streams.pairs 1008) (Fin 1008)).Coins)
      (((entryCoins (ring 1008) (flags Fin.val _) (Fin 1008) (residues Fin.val _)).pair (bits 4 Fin.val 8600 48)).keyed N) N ∧
    Keyed.Wise (E := fun _ : Addr => (Streams.pointwise Flat.Ring.source Addr).Coins)
      (((entryCoins flatRing (flags address _) Addr (square.fields address _)).pair (bits 4 address 5474 64)).keyed N) N) ∧
  ((ownCoins module (flags address _) (residues address _)).keyed N).Wise N ∧
  ((ownCoins (ring 4096) (flags address _) (residues address _)).keyed N).Wise N ∧
  ((ownCoins (shown 1024) (flags address _) (residues address _)).keyed N).Wise N ∧
  ((ownCoins treeRing (flags address _) (residues address _)).keyed N).Wise N ∧
  ((ownCoins (ring 1008) (flags (Fin.val (n := 1008)) _) (residues Fin.val _)).keyed N).Wise N ∧
  ((ownCoins flatRing (flags address _) (square.fields address _)).keyed N).Wise N ∧
  (∀ m w, ((bits 4 address m w).keyed N).Wise N) ∧ ((bits 4 (Fin.val (n := 1008)) 8600 48).keyed N).Wise N) ∧
  ¬ (bits 0 address 1 1).Fits

theorem wise_of {Z V : Type} {i j : Fintype V} {n : Nonempty V} {F : Fields Z V} (h : @Fields.Fits _ _ i n F) (N : ℕ) :
    @Keyed.Wise _ _ (fun _ => j) (fun _ => n) (F.keyed N) N := by
  obtain rfl := Subsingleton.elim i j
  exact wise_keyed h N
theorem either_injective : Injective either := by
  rintro (x | x) (y | y) e
  · exact congrArg _ (Matrix.vecCons_inj.1 e).2
  · exact absurd (congrFun e 0) (by simp [either])
  · exact absurd (congrFun e 0) (by simp [either])
  · exact congrArg _ (Matrix.vecCons_inj.1 e).2
theorem both_injective : Injective both := fun x y e => by
  have p : Injective pad := by
    rintro (_ | x) (_ | y) e
    · rfl
    · exact absurd (congrFun e 0) (by simp [pad])
    · exact absurd (congrFun e 0) (by simp [pad])
    · exact congrArg _ (Matrix.vecCons_inj.1 e).2
  exact Prod.ext (p (funext fun i => by simpa [both] using congrFun e (Fin.castAdd 9 i)))
    (p (funext fun i => by simpa only [both, Fin.append_right] using congrFun e (Fin.natAdd 9 i)))
theorem unname_injective {T : Sorts} {I : Type} : Injective (unname (T := T) (I := I)) := by
  rintro ⟨k, c⟩ ⟨k', c'⟩ e
  cases c <;> cases c' <;> simp_all [unname, Prod.ext_iff]
theorem flagged_fits : (bits 15 flagged 8 64).Fits := by
  have small (x : Bool × Iop.CompileOuter.Words (2 ^ 18)) : ∀ y ∈ x.1.toNat :: x.2.1.map Fin.val, y < 2 ^ 64 :=
    List.forall_mem_cons.2 ⟨x.1.toNat_lt.trans (by norm_num), vals_lt _⟩
  refine fits_bits 15 8 64 (fun x y e => ?_) fun x => (number_lt (n := 2 ^ 18 + 2) (by norm_num) (small x) ?_).trans_le
    (pow_le (w := 64) (by decide))
  · obtain ⟨e₁, e₂⟩ := List.cons.inj (number_inj (by norm_num) (small x) (small y) e)
    exact Prod.ext (by revert e₁; cases x.1 <;> cases y.1 <;> simp) (Subtype.ext (List.map_injective_iff.2 Fin.val_injective e₂))
  · have := x.2.2
    rw [List.length_cons, List.length_map]; omega
/-- The fields at the 1,008 positions. -/
theorem positions : (∀ m w, (bits 4 (Fin.val (n := 1008)) m w).Fits) ∧ ∀ L, (flags (Fin.val (n := 1008)) L).Fits ∧
    Fields.Fits (V := Fin L → ZMod Digest.P) (residues (Fin.val (n := 1008)) L) := by
  have b (x : Fin 1008) : x.1 < 2 ^ (2 * 3 ^ 4) := x.2.trans_le (by norm_num)
  refine ⟨fun m w => fits_bits 4 m w Fin.val_injective b, fun L => ⟨fits_fields _ L Fin.val_injective (by rwa [binary_degree]),
    fits_both cubic cubic' _ L Fin.val_injective (fun x => ?_) fun x => ?_⟩⟩
  · rw [cubic, Polynomial.natDegree_X_pow_sub_C]; exact x.2.trans_le (by norm_num)
  · rw [cubic', Polynomial.natDegree_X_pow_sub_C]; exact x.2.trans_le (by norm_num)
theorem serve : Serve := by
  obtain ⟨streams, plain, coins, salts, hash⟩ := fitted
  obtain ⟨streams', plain'⟩ := positions
  refine ⟨fun N => ⟨fun _ => wise_of (hash _ _ _ _ 8 id 4 110 injective_id (by norm_num) (by norm_num)) N,
    fun _ => wise_of (hash _ _ _ _ 8 id 4 110 injective_id (by norm_num) (by norm_num)) N,
    fun _ _ => wise_of (hash _ _ _ _ 8 id 4 110 injective_id (by norm_num) (by norm_num)) N,
    fun _ _ => wise_of (hash _ _ _ _ 8 id 4 110 injective_id (by norm_num) (by norm_num)) N,
    fun _ => wise_of (hash _ _ _ _ 8 id 6 216 injective_id (by norm_num) (by norm_num)) N,
    wise_of (fits_bits 15 110 64 ((input_injective both_injective).comp unname_injective) fun c =>
      (input_lt (unname c)).trans_le (pow_le (w := 64) (by decide))) N,
    wise_of (fits_bits 15 216 64 ((input_injective both_injective).comp unname_injective) fun c =>
      (input_lt (unname c)).trans_le (pow_le (w := 64) (by decide))) N,
    wise_of (fits_bits 15 216 64 ((input_injective both_injective).comp unname_injective) fun c =>
      (input_lt (unname c)).trans_le (pow_le (w := 64) (by decide))) N,
    fun _ _ _ _ c h => wise_of (hash _ _ _ _ 9 either c.hw 216 either_injective (by norm_num) (h.out.trans (by norm_num))) N,
    ⟨wise_of salts N, wise_of (fits_text 14 56 8 (by norm_num)) N, wise_of flagged_fits N⟩,
    ⟨wise_of (((coins _ Addr module _ (plain _).1).1 _ (plain _).2.1).pair (streams 9656 48)) N,
      wise_of (((coins _ Addr (ring 4096) _ (plain _).1).1 _ (plain _).2.1).pair (streams 8600 48)) N,
      wise_of (((coins _ Addr (shown 1024) _ (plain _).1).1 _ (plain _).2.1).pair (streams 8600 48)) N,
      wise_of (((coins _ Addr treeRing _ (plain _).1).1 _ (plain _).2.1).pair (streams 8600 48)) N,
      wise_of (((coins _ (Fin 1008) (ring 1008) _ (plain' _).1).1 _ (plain' _).2).pair (streams' 8600 48)) N,
      wise_of (((coins _ Addr flatRing _ (plain _).1).1 _ (plain _).2.2).pair (streams 5474 64)) N⟩,
    wise_of ((coins _ Addr module _ (plain _).1).2 _ (plain _).2.1) N,
    wise_of ((coins _ Addr (ring 4096) _ (plain _).1).2 _ (plain _).2.1) N,
    wise_of ((coins _ Addr (shown 1024) _ (plain _).1).2 _ (plain _).2.1) N,
    wise_of ((coins _ Addr treeRing _ (plain _).1).2 _ (plain _).2.1) N,
    wise_of ((coins _ Addr (ring 1008) _ (plain' _).1).2 _ (plain' _).2) N,
    wise_of ((coins _ Addr flatRing _ (plain _).1).2 _ (plain _).2.2) N,
    fun m w => wise_of (streams m w) N, wise_of (streams' 8600 48) N⟩, fun h => ?_⟩
  have i : (bits 0 address 1 1).ι := ⟨0, by rw [binary_degree]; norm_num⟩
  have := Fintype.card_le_of_injective _ (h.1 i)
  rw [show Fintype.card ((bits 0 address 1 1).F i) = _ from card_fields (binary 0) address _ i, binary_degree] at this
  simp at this
end Aggregate.Quantum.Tables.Witness
