import Refine.MoulinHelped.Core.Proof.Gauss.DrawWord
import Refine.MoulinHelped.Core.Proof.Params.Law
import Refine.MoulinHelped.Proof.Engine.Assign
import Refine.MoulinHelped.Proof.Key.Program
import Refine.MoulinHelped.Proof.Reads
import MoulinHelped.Proof.Packed.Base
open Moulin MoulinHelped
/-! # Where the program of key generation stands in each of the rounds 4 to 16 -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts

abbrev row : Row := Class.c32.row
abbrev Next' := List (Fp × Affine) → Program Affine (Outputs Affine)
/-- A party holds its points of the tied values x and of the autocorrelation y, and a follower holds none. -/
def TiedIs (role : Role) (A : Affine → Fp) (td gm : alloc.vec.Vec U64) (x y : ℕ → Affine) : Prop :=
  if role = .follower then td.val = [] ∧ gm.val = [] else Fps td.val 4352 (fun i => A (x i)) ∧ Fps gm.val 128 fun i => A (y i)
def Lens (n len : ℕ) (L : ℕ → List (Affine × Affine)) : Prop := ∀ c < n, (L c).length = len
/-- The count of segments with k rounds left, in the comparisons with the caps. -/
def lateLen (k : ℕ) : ℕ := [3, 6, 11, 22].getD k 0
variable (role : Role) (D : Prop) (A : Affine → Fp) (e : ℕ → Affine) (pr : key.Program) (op : key.Opened) (td gm : alloc.vec.Vec U64)
/-- In round m the claims c have left, and the program goes on as k. D says that the party multiplies. -/
inductive ProgAt : ℕ → List (Relation Affine) → Next' → Prop
  | four : (D → Fps pr.bits.val 30984 (fun i => A (bitAt e i)) ∧ pr.tested.val = []) →
      ProgAt 4 (claimList (some false) 5632 [(base (cell true), base (cell true))] 0 ++ pairClaims e)
        fun a => five row (cell true) e (heldOf (a.take 5632)) (pairsOf a)
  | five (sq p) : (D → Holds A pr e p ∧ Fps pr.squares.val 5632 (fun i => A (sq i)) ∧ pr.tested.val = [] ∧
        ComparesIs A pr.tests ((List.range 6).map fun c => (num e p c).segments P)) →
      ProgAt 5 (claimList none 5632 [(base (cell true), sq)] 0 ++ cmpClaims 6 fun c => (num e p c).segments P) fun a =>
        if ∀ i < 5632, shownOf (a.take 5632) i ≠ 0 then six row (cell true) e (keyOf (cell true) sq (shownOf (a.take 5632))) p
          (cmpNext (fun c => (num e p c).segments P) ((a.drop 5632).map (·.2))) else .fail
  | six (s p L) : Lens 6 11 L → (D → Holds A pr e p ∧ pr.tested.val = [] ∧ ComparesIs A pr.tests ((List.range 6).map L)) →
      ProgAt 6 ((claimList true 4352 [] (tiedVal e s) ++ claimList true 128 (gramPairs row s) 0) ++ cmpClaims 6 L) fun a =>
        seven row (cell true) e (heldOf (a.take 4352)) (gramOf (heldOf ((a.take 4480).drop 4352))) p (cmpNext L ((a.drop 4480).map (·.2)))
  | seven (x y p L) : Lens 6 6 L → TiedIs role A td gm x y → (D → Holds A pr e p ∧ Fps pr.tested.val 1 (fun _ => A (low row y 0)) ∧
        ComparesIs A pr.tests ((List.range 6).map L)) →
      ProgAt 7 (claimList false 1 (squarePairs row y) 0 ++ cmpClaims 6 L) fun a =>
        middle row (cell true) e (x, y, heldOf a 0) p (cmpNext L ((a.drop 1).map (·.2))) 2
  | middle (x p L k) : k < 2 → Lens 6 (2 + k) L → TiedIs role A td gm x.1 x.2.1 →
      (D → Holds A pr e p ∧ Fps pr.tested.val 2 (fun i => A (tested row x i)) ∧ ComparesIs A pr.tests ((List.range 6).map L)) →
      ProgAt (9 - k) (cmpClaims 6 L) fun a => middle row (cell true) e x p (cmpNext L (a.map (·.2))) k
  | ten (x p) (L : ℕ → List (Affine × Affine)) : TiedIs role A td gm x.1 x.2.1 → (D → Holds A pr e p ∧ Fps pr.tested.val 2 fun i => A (tested row x i)) →
      ProgAt 10 (claimList none 6 [] fun c => ((L c).headD 0).1) fun a =>
        if (∀ c < 6, shownOf a c = 0 ∨ shownOf a c = 1) ∧ 2 ≤ (found (shownOf a)).length then
          eleven row (cell true) e x p fun i => (found (shownOf a)).getD i 0 else .fail
  | eleven (x p good) : TiedIs role A td gm x.1 x.2.1 → GoodIs op good → (D → Holds A pr e p) →
      ProgAt 11 (claimList none 2 [] fun i => tested row x i + (num e p (good i)).val) fun a =>
        late row (cell true) x (shownOf a) (fun n => (num e p (good (n / 2))).segments (bound row (shownOf a) n)) 4
  | late (x o L k) : k < 4 → Lens 4 (lateLen k) L → TiedIs role A td gm x.1 x.2.1 → Fps op.masked.val 2 o →
      (D → ComparesIs A pr.tests ((List.range 4).map L)) →
      ProgAt (15 - k) (cmpClaims 4 L) fun a => late row (cell true) x o (cmpNext L (a.map (·.2))) k
  | sixteen (x o L) : TiedIs role A td gm x.1 x.2.1 →
      ProgAt 16 (claimList true 2 (capPairs L) (capVal row L o)) fun a => pure (outs (cell true) x (heldOf a))

/-- The counts of a round: plain masks, kept masks and products. -/
def plainSteps : List ℕ := [5764, 126, 60, 31, 12, 6, 0, 0, 84, 40, 20, 8, 0]
def keptSteps : List ℕ := [0, 0, 4480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
def productSteps : List ℕ := [5764, 5758, 1468, 157, 12, 6, 0, 0, 84, 40, 20, 8, 4]
def allSteps : List ℕ := [5764, 5758, 4540, 31, 12, 6, 6, 2, 84, 40, 20, 8, 2]
def prods (c : List (Relation Affine)) : ℕ := (c.map (·.pairs.length)).sum
theorem prods_append (c c' : List (Relation Affine)) : prods (c ++ c') = prods c + prods c' := by simp [prods]
theorem prods_claimList (m n) (p : Pairs Affine) (v) : prods (claimList m n p v) = n * p.length := by
  simp [prods, claimList, Function.comp_def]
theorem roundClaims_times : ∀ (l : List (Affine × Affine)), ∀ c ∈ roundClaims l, c.mask = some false ∧ c.pairs.length = 1
  | [] | [_] => by simp [roundClaims]
  | [_, _] => by simp [roundClaims, timesClaim]
  | _ :: _ :: z :: l => by
    have := roundClaims_times (z :: l)
    rw [roundClaims]
    · simpa [timesClaim] using this
    · simp
theorem cmp_counts {n len : ℕ} {L} (h : Lens n len L) : (cmpClaims n L).length = n * (len - 1) ∧ Helped.masksIn false (cmpClaims n L) = n * (len - 1) ∧
    Helped.masksIn true (cmpClaims n L) = 0 ∧ prods (cmpClaims n L) = n * (len - 1) := by
  have l := cmpClaims_length h
  have t : ∀ c ∈ cmpClaims n L, c.mask = some false ∧ c.pairs.length = 1 := fun c hc => by
    obtain ⟨_, -, q⟩ := List.mem_flatMap.1 hc; exact roundClaims_times _ c q
  refine ⟨l, by rw [masksIn_all fun c hc => (t c hc).1, if_pos rfl, l], by rw [masksIn_all fun c hc => (t c hc).1]; rfl, ?_⟩
  rw [prods, List.map_congr_left (g := fun _ => 1) fun c hc => (t c hc).2, ← l]; simp
variable {role D A e pr op td gm}
theorem ProgAt.counts {m c k} (h : ProgAt role D A e pr op td gm m c k) : 4 ≤ m ∧ m ≤ 16 ∧ c.length = allSteps.getD (m - 4) 0 ∧
    Helped.masksIn false c = plainSteps.getD (m - 4) 0 ∧ Helped.masksIn true c = keptSteps.getD (m - 4) 0 ∧ prods c = productSteps.getD (m - 4) 0 := by
  have sg : ∀ p, Lens 6 22 fun c => (num e p c).segments P := fun p c _ => segments_length ..
  cases h with
  | four => simp [pairClaims_eq, Helped.masksIn_append, Helped.masksIn_claimList, prods_append, prods_claimList, allSteps, plainSteps, keptSteps, productSteps]
  | five sq p => simp [cmp_counts (sg p), Helped.masksIn_append, Helped.masksIn_claimList, prods_append, prods_claimList, allSteps, plainSteps, keptSteps, productSteps]
  | six s p L h | seven x y p L h =>
    simp [cmp_counts h, gramPairs, squarePairs, Helped.masksIn_append, Helped.masksIn_claimList, prods_append, prods_claimList, allSteps, plainSteps, keptSteps, productSteps]
  | middle x p L k hk h | late x o L k hk h => interval_cases k <;> simp [cmp_counts h, allSteps, plainSteps, keptSteps, productSteps, lateLen]
  | ten | eleven | sixteen => simp [capPairs, Helped.masksIn_claimList, prods_claimList, allSteps, plainSteps, keptSteps, productSteps]
theorem claimList_mask (m n) (p : Pairs Affine) (v) : ∀ x ∈ claimList m n p v, x.mask = m := fun x hx => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl
theorem ProgAt.at_six {m c k} (h : ProgAt role D A e pr op td gm m c k) (hm : m = 6) :
    ∃ c1 c2, c = c1 ++ c2 ∧ c1.length = 4480 ∧ ∀ x ∈ c1, x.mask = some true := by
  cases h with
  | six => exact ⟨_, _, rfl, by simp, fun x hx => (List.mem_append.1 hx).elim (claimList_mask _ _ _ _ x) (claimList_mask _ _ _ _ x)⟩
  | _ => omega
theorem ProgAt.at_sixteen {m c k} (h : ProgAt role D A e pr op td gm m c k) (hm : m = 16) : ∃ x o L, TiedIs role A td gm x.1 x.2.1 ∧
    c = claimList true 2 (capPairs L) (capVal row L o) ∧ k = fun a => pure (outs (cell true) x (heldOf a)) := by
  cases h with
  | sixteen x o L T => exact ⟨x, o, L, T, rfl, rfl⟩
  | _ => omega

/-- The first two places that hold 1. -/
theorem found_eq {y : ℕ → Fp} {u v : ℕ} (h1 : ∀ i, 0 ≤ i → i < u → y i ≠ 1) (h2 : u < 6 → y u = 1) (h3 : u + 1 ≤ v) (h4 : ∀ i, u + 1 ≤ i → i < v → y i ≠ 1)
    (h5 : v < 6 → y v = 1) (hv : v ≤ 6) : if v < 6 then 2 ≤ (found y).length ∧ (found y).getD 0 0 = u ∧ (found y).getD 1 0 = v
      else ¬ 2 ≤ (found y).length := by
  have d : ∀ i < 6, decide (y i = 1) = (if i < u then false else if i = u then true else if i < v then false else if i = v then true else decide (y i = 1)) := by
    intro i hi
    split_ifs with a b c d
    exacts [decide_eq_false (h1 i (by omega) a), decide_eq_true (b ▸ h2 (by omega)), decide_eq_false (h4 i (by omega) c),
      decide_eq_true (d ▸ h5 (by omega)), rfl]
  rw [found, List.filter_congr fun i hi => d i (List.mem_range.1 hi)]
  generalize (fun i => decide (y i = 1)) = b
  have : u < 6 := by omega
  interval_cases v <;> interval_cases u <;> first | omega | simp [List.range_succ, List.filter_cons]
theorem found_none {y : ℕ → Fp} (h : ∀ i, 0 ≤ i → i < 6 → y i ≠ 1) : ¬ 2 ≤ (found y).length := by
  rw [found, List.filter_eq_nil_iff.2 fun i hi => by simpa using h i (by omega) (List.mem_range.1 hi)]; simp
end Refine.Helped.Key
