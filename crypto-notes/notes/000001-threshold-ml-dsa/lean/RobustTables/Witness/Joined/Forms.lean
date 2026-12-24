import RobustTables.Proof.Joined.View
import RobustTools.Witness.Accounts
import RobustTools.Witness.FormsNamed

/-! # Joined accounts: many rows on one shared factor, and controls on the weights -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Finset Function Classical Common RobustTools Groups Groups.Form
open RobustTools.Checks (said coin omega depth Used Straight Sound Stops talk)
open RobustTools.Proof.Form (affine affine_const affine_at said_of_lt)
open SeedEngine (Nodes lag)
open SeedEngine.Proof.Check (error_next_true isUnit_lag)

namespace Sharing
section General
variable {G : Checks} {S : Statement G} {t : G.Talk} {c : G.Rg} {h : G.Hand}
/-- The parts of honest code on the coins `l`, with no test on the rows and no stop. -/
def message (S : Statement G) (h : G.Hand) (l : List G.Coins) : G.Talk := l.foldl (fun t a => t ++ [(part S t h, a)]) []
theorem message_spec (l : List G.Coins) : Account.Honest S h (message S h l) ∧ (message S h l).map (·.2) = l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ hn => absurd hn (Nat.not_lt_zero _), rfl⟩
  | append_singleton l a ih =>
    simp only [message, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    exact ⟨ih.1.snoc a, by rw [List.map_append, ih.2]; rfl⟩
/-- On the parts of honest code each level multiplies the error by a public factor. -/
theorem honest_error (nodes : Nodes (G.node c)) (v : Valid S) (hl : t.length = depth (spread S) + 2) (hp : Account.Honest S h t) {n : ℕ}
    (hn : n ≤ (spread S c).blocks.length) : (folded S t c (h c) n).error (len S c n) =
      (∏ i ∈ range n, lag (G.node c) (2 * (spread S c).blocks.getD i 0 - 1) 0 (coin t c (i + 1))) * (folded S t c (h c) 0).error (len S c 0) := by
  have := le_depth S c
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨-, h1, h8⟩ := blocks_ok v c (n := n) hn
    rw [(len_step v hn).2, folded.eq_2, error_next_true nodes h1 h8, ← (len_step v hn).1, ih (by omega), prod_range_succ]
    · ring
    intro m hm
    rw [said_of_lt (by omega), hp _ (by omega), part_level h (by simp; omega) hn (mem_Ico.1 hm).1 (by have := (mem_Ico.1 hm).2; omega),
      folded_take _ n.lt_succ_self, Fintype.sum_unique]
    exact add_sub_cancel ..
/-- So `Δ` is the weighted sum of the rows times these factors. -/
theorem honest_delta (nodes : Nodes (G.node c)) (v : Valid S) (hl : t.length = depth (spread S) + 2) (hp : Account.Honest S h t) : delta S t c (h c) =
    (∏ i ∈ range (spread S c).blocks.length, lag (G.node c) (2 * (spread S c).blocks.getD i 0 - 1) 0 (coin t c (i + 1))) *
      ((spread S c).all.map fun y => omega t c y.2 * y.1.eval ((spread S c).wires (h c) (said t c 0))).sum := by
  have := le_depth S c
  rw [delta_eq, honest_error nodes v hl hp le_rfl, first_error v]
  split_ifs with p
  · exact add_zero _
  · rw [said_of_lt (n := depth (spread S) + 1) (by omega), hp _ (by omega), part_last h (by simp; omega) p, folded_take _ (by omega), sub_self, mul_zero, add_zero]
end General

local instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
/-- One ring, the residues modulo 8380417, with a wire for each number, the affine forms on them, and up to `N` rows. -/
abbrev room (N : ℕ) : Checks where
  Rg := Unit
  K _ := ZMod 8380417
  η _ := Unit × (ℕ → ZMod 8380417)
  A _ := Fin (N + 1)
  B _ := Unit
  forms _ := affine ⊤ ℕ
  node _ := Nat.cast
  pair _ p := (.ofNat (N + 1) p, ())
  cap := N
theorem room_ok (N : ℕ) : (room N).Ok := fun _ => ⟨affine_const (A := ⊤) Submodule.mem_top 1, SeedEngine.Witness.numbers_are_nodes, fun a ha b hb e => by
  have e : a % (N + 1) = b % (N + 1) := congrArg (·.1.val) e
  rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt ha), Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hb)] at e⟩
/-- The rows `u (i + 1) · u 0 = k i` for `i < n`, with `u 0` as the shared factor and one level of two blocks. -/
def onZero (n : ℕ) (k : ℕ → ZMod 8380417) : Grouped (Unit × (ℕ → ZMod 8380417)) (ZMod 8380417) :=
  ⟨[(·.2 0)], [], 0, (List.range n).map fun i => ⟨⟨[], fun _ => -k i⟩, fun _ v => v.1.2 (i + 1)⟩, [2]⟩
variable {n : ℕ} {k : ℕ → ZMod 8380417}
theorem zero_rows : (onZero n k).spread.rows = (List.range n).map fun i => ⟨[(fun v => v.1.2 (i + 1), fun v => v.1.2 0)], fun _ => -k i⟩ := by
  simp [onZero, Grouped.spread, Row.spread, comp_def]
theorem zero_all : (onZero n k).spread.all = ((List.range n).map fun i => ⟨[(fun v => v.1.2 (i + 1), fun v => v.1.2 0)], fun _ => -k i⟩).zipIdx := by
  rw [Claim.all, zero_rows]; rfl
theorem zero_products : (onZero n k).spread.products.length = n := by
  rw [Claim.products, zero_all, List.length_flatMap, List.zipIdx_map, List.map_map]
  simp [comp_def]
theorem zero_count : (onZero n k).count = 1 := by
  simp [Grouped.count, Claim.products, Claim.all, Grouped.own, onZero, List.zipIdx_map, comp_def]
theorem zero_folds (pos : 1 ≤ n) : ¬ (onZero n k).spread.Plain := fun p => by
  have := zero_products (n := n) (k := k)
  rw [show (onZero n k).spread.products = [] from p] at this
  exact absurd this.symm (Nat.one_le_iff_ne_zero.1 pos)
theorem zero_ok {N : ℕ} (pos : 1 ≤ n) (le : n ≤ N) : (onZero n k).Ok N :=
  ⟨by rw [zero_all]; simpa using le, by rw [if_neg (zero_folds pos), zero_count]; simp [onZero, Grouped.spread]⟩
/-- The same ring, with one pair of weights for all rows. -/
abbrev onePair : Checks := { room 2 with pair := fun _ _ => (0, ()) }
/-- The points 1, 1 and -1, on which the rows `u 1 · u 0 = 0` and `u 2 · u 0 = 0` have the values 1 and -1. -/
def signs (i : ℕ) : ZMod 8380417 := if i = 2 then -1 else 1
theorem signs_false (μ e) : ¬ (onZero 2 0).spread.Holds ((onZero 2 0).spread.wires (((), signs), μ) e) := fun z =>
  one_ne_zero (α := ZMod 8380417) (by
    simpa [Quad.eval, Claim.wires, signs] using z (⟨[(fun v => v.1.2 1, fun v => v.1.2 0)], fun _ => -0⟩, 0) (by rw [zero_all]; simp [List.range_succ]))
theorem signs_sum (ω : ℕ → ZMod 8380417) (μ e) : ((onZero 2 0).spread.all.map fun y => ω y.2 * y.1.eval ((onZero 2 0).spread.wires (((), signs), μ) e)).sum = ω 0 - ω 1 := by
  rw [zero_all]; simp [List.range_succ, Quad.eval, Claim.wires, signs, sub_eq_add_neg]
theorem message_length {G : Checks} {S : Statement G} {h : G.Hand} (l : List G.Coins) : (message S h l).length = l.length := by
  rw [← List.length_map (·.2), (message_spec l).2]
end Sharing
open Sharing
local instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- **Many rows fold as one product.** In a setting that meets the premises on nodes and weights, for each number `n` of rows from 1 up to the cap, the statement with `n` products on
one shared wire is valid with one level of two blocks and has degree two. With its products one by one it is not valid at these block counts from two rows on. -/
theorem many_rows_one_product (N n : ℕ) (k : ℕ → ZMod 8380417) (pos : 1 ≤ n) (le : n ≤ N) : let S : Statement (room N) := fun _ => onZero n k
    (room N).Ok ∧ Valid S ∧ Straight (spread S) ∧ (spread S ()).all.length = n ∧ (S ()).count = 1 ∧ (S ()).blocks = [2] ∧ (2 ≤ n → ¬ Checks.Valid (spread S)) := by
  intro S
  have wire (i : ℕ) : Affine (J := ℕ) (affine ⊤ ℕ) fun v : (Unit × (ℕ → ZMod 8380417)) × (ℕ → ZMod 8380417) => v.1.2 i :=
    ⟨_, affine_at ⊤ i, 0, fun _ _ => (add_zero _).symm⟩
  refine ⟨room_ok N, fun _ => zero_ok pos le, fun _ y hy => ?_, (congrArg List.length zero_all).trans (by simp), zero_count, rfl, fun two v => ?_⟩
  · obtain ⟨i, -, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx (zero_all ▸ hy))
    rw [← e]
    exact ⟨fun z hz => by obtain rfl := List.mem_singleton.1 hz; exact ⟨wire _, wire _⟩, affine_const (room_ok N ()).1 _⟩
  · have := ((if_neg (zero_folds pos)).mp (v ()).2).2
    rw [show (spread S ()).products.length = n from zero_products, show (spread S ()).blocks.prod = 2 from rfl] at this
    omega

/-- **Control: one pair of weights for two rows.** On the points 1, 1 and -1 both rows on the shared wire are false. If they take one pair of weights they cancel in the joined
product, and the message of honest code is fooled on all coins and masks. -/
theorem one_pair_fooled (μ : Mask → ZMod 8380417) (a₀ a₁ a₂ : onePair.Coins) : let S : Statement onePair := fun _ => onZero 2 0
    let h : onePair.Hand := fun _ => (((), signs), μ)
    Fooled S (message S h [a₀, a₁, a₂]) h := by
  intro S h
  have v : Valid S := fun _ => zero_ok one_le_two le_rfl
  have l : (message S h [a₀, a₁, a₂]).length = depth (spread S) + 2 := by rw [message_length]; simp [depth, spread, S, onZero, Grouped.spread]
  refine ⟨v, l, (), signs_false _ _, ?_⟩
  rw [honest_delta SeedEngine.Witness.numbers_are_nodes v l (message_spec _).1]
  exact mul_eq_zero_of_right _ ((signs_sum _ _ _).trans (sub_self _))

/-- **A false account is caught at a point, and fooled at another.** Take the same rows and points, with a pair of weights for each row. On the weights 1 and 0 and the coin 100,
which meets no node, the whole message of honest code is caught and has `Δ ≠ 0`. On the weights 1 and 1 it is fooled. So the bound on joined accounts speaks of an event that
can happen, and of one that need not. -/
theorem caught_and_fooled (μ : Mask → ZMod 8380417) : let S : Statement (room 2) := fun _ => onZero 2 0
    let h : (room 2).Hand := fun _ => (((), signs), μ)
    let a : (room 2).Coins := fun _ => ((fun i => if i = 0 then 1 else 0, 1), 100); let a' : (room 2).Coins := fun _ => (1, 100)
    (room 2).Ok ∧ (let t := message S h [a, a, a]; ¬ Stops (spread S) t ∧ Caught S t h ∧ delta S t () (h ()) ≠ 0) ∧ Fooled S (message S h [a', a', a']) h := by
  intro S h a a'
  have v : Valid S := fun _ => zero_ok one_le_two le_rfl
  have l (b : (room 2).Coins) : (message S h [b, b, b]).length = depth (spread S) + 2 := by rw [message_length]; simp [depth, spread, S, onZero, Grouped.spread]
  have far : ¬ SeedEngine.Meets ((room 2).node ()) 100 := fun ⟨_, hm, k⟩ => k (RobustTools.Witness.Proving.far hm)
  have ne : delta S (message S h [a, a, a]) () (h ()) ≠ 0 := by
    rw [honest_delta SeedEngine.Witness.numbers_are_nodes v (l a) (message_spec _).1]
    refine mul_ne_zero (prod_ne_zero_iff.2 fun i hi => ?_) ((signs_sum _ _ _).trans_ne ?_)
    · obtain rfl : i = 0 := by simpa [spread, S, onZero, Grouped.spread] using hi
      exact (isUnit_lag SeedEngine.Witness.numbers_are_nodes (n := 3) (by omega) (by omega) far).ne_zero
    · simp [Checks.omega, message, a]
  refine ⟨room_ok 2, ⟨fun ⟨_, i, hi, _, k⟩ => ?_, .inr fun _ _ => ?_, ne⟩, v, l a', (), signs_false _ _, ?_⟩
  · obtain rfl : i = 0 := by simpa [spread, S, onZero, Grouped.spread] using hi
    exact far k
  · rwa [slip, if_neg (by rw [l a]; omega)]
  · rw [honest_delta SeedEngine.Witness.numbers_are_nodes v (l a') (message_spec _).1]
    exact mul_eq_zero_of_right _ ((signs_sum _ _ _).trans (by simp [Checks.omega, message, a']))

end RobustTables.Witness.Knitted
