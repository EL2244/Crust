import Faest.Proof.OwPrpMath
import Faest.Spec.PRP
/-! The lazily sampled permutation. -/
namespace Faest
open Prog Enum

/-- The `n`-bit strings not in `used`, in increasing order. -/
def unusedG (n : Nat) (used : List (BitVec n)) : List (BitVec n) :=
  ((List.range (2 ^ n)).map (BitVec.ofNat n)).filter (!used.contains ·)

theorem nodup_blocks (n : Nat) : ((List.range (2 ^ n)).map (BitVec.ofNat n)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb h e => h ?_) List.nodup_range
  have := congrArg BitVec.toNat e
  rw [List.mem_range] at ha hb
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem mem_blocks {n : Nat} (a : BitVec n) : a ∈ (List.range (2 ^ n)).map (BitVec.ofNat n) :=
  List.mem_map.2 ⟨a.toNat, List.mem_range.2 a.isLt, by simp⟩

theorem nodup_unusedG (n : Nat) (used : List (BitVec n)) : (unusedG n used).Nodup :=
  (nodup_blocks n).sublist List.filter_sublist

theorem mem_unusedG {n : Nat} {used : List (BitVec n)} {a : BitVec n} : a ∈ unusedG n used ↔ a ∉ used := by
  simp only [unusedG, List.mem_filter, mem_blocks, true_and]; simp

theorem length_unusedG_aux (n : Nat) (used : List (BitVec n)) :
    (unusedG n used).length +
      (((List.range (2 ^ n)).map (BitVec.ofNat n)).filter (used.contains ·)).length = 2 ^ n := by
  have h := List.length_eq_countP_add_countP (fun a => used.contains a)
    (l := (List.range (2 ^ n)).map (BitVec.ofNat n))
  rw [List.length_map, List.length_range, List.countP_eq_length_filter, List.countP_eq_length_filter] at h
  have : (fun a => decide ¬(used.contains a = true)) = fun a => !used.contains a := by
    funext a; simp
  rw [this] at h
  unfold unusedG; omega

theorem le_length_unusedG (n : Nat) (used : List (BitVec n)) :
    2 ^ n ≤ (unusedG n used).length + used.length := by
  have h := length_unusedG_aux n used
  have : (((List.range (2 ^ n)).map (BitVec.ofNat n)).filter (used.contains ·)).length ≤ used.length :=
    ((nodup_blocks n).sublist List.filter_sublist).length_le_of_subset fun a ha => by
      simpa using (List.mem_filter.1 ha).2
  omega

theorem length_unusedG {n : Nat} {used : List (BitVec n)} (hu : used.Nodup) :
    (unusedG n used).length = 2 ^ n - used.length := by
  have h := length_unusedG_aux n used
  have h1 := le_length_unusedG n used
  have : used.length ≤ (((List.range (2 ^ n)).map (BitVec.ofNat n)).filter (used.contains ·)).length :=
    hu.length_le_of_subset fun a ha => List.mem_filter.2 ⟨mem_blocks a, by simpa using ha⟩
  omega

theorem lsum_finRange_getD {α : Type} {l : List α} {m : Nat} (h : m ≤ l.length) (z : α) (g : α → Rat) :
    lsum (List.finRange m) (fun i => g (l.getD i z)) = lsum (l.take m) g := by
  have : l.take m = (List.finRange m).map fun i : Fin m => l.getD i z := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have : i < l.length := by simp at h1; omega
      simp [List.getElem?_eq_getElem this]
  rw [this, lsum_map]

/-- One step of `lazyPerm`, for any block length. -/
def permStep (n : Nat) (used : List (BitVec n)) : Prog Sig.empty (BitVec n) :=
  .unif (2 ^ n - used.length - 1) fun i => .pure ((unusedG n used).getD i 0)

theorem natCast_sub_len {n k : Nat} (h : k < 2 ^ n) :
    ((2 ^ n - k - 1 + 1 : Nat) : Rat) = 2 ^ n - k := by
  have : (2 ^ n - k - 1 + 1) + k = 2 ^ n := by omega
  have := congrArg (Nat.cast : Nat → Rat) this
  rw [Rat.natCast_add, Rat.natCast_pow] at this
  simp only [Rat.natCast_ofNat] at this
  grind

theorem expect_permStep {n : Nat} {used : List (BitVec n)} (ht : used.length < 2 ^ n) (g : BitVec n → Rat) :
    (permStep n used).expect g =
      lsum ((unusedG n used).take (2 ^ n - used.length - 1 + 1)) g / (2 ^ n - used.length) := by
  have := le_length_unusedG n used
  simp only [permStep, expect_unif, expect_pure, avg, card_fin, natCast_sub_len ht]
  rw [← lsum_finRange_getD (by omega) 0]; rfl

theorem expect_permStep_eq {n : Nat} {used : List (BitVec n)} (hu : used.Nodup)
    (ht : used.length < 2 ^ n) (g : BitVec n → Rat) :
    (permStep n used).expect g = lsum (unusedG n used) g / (2 ^ n - used.length) := by
  rw [expect_permStep ht, List.take_of_length_le (by rw [length_unusedG hu]; omega)]

theorem expect_permStep_le {n : Nat} {used : List (BitVec n)} (ht : used.length < 2 ^ n)
    {g : BitVec n → Rat} (hg : ∀ y, 0 ≤ g y) :
    (permStep n used).expect g ≤ 2 ^ n / (2 ^ n - used.length) * avg g := by
  have h := lsum_le_of_subset ((nodup_unusedG n used).sublist
    (List.take_sublist (2 ^ n - used.length - 1 + 1) _)) (fun a _ => complete a) (f := g) fun a _ => hg a
  have hp : (0 : Rat) < 2 ^ n - used.length := by
    rw [← natCast_sub_len ht]; exact Rat.natCast_pos.2 (by omega)
  have h2 : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have : 2 ^ n / (2 ^ n - used.length) * avg g = lsum elems g / (2 ^ n - used.length) := by
    simp only [avg, card_bitVec, Rat.natCast_pow, Rat.natCast_ofNat]; grind
  rw [this, expect_permStep ht]; exact div_le_div_right' (Rat.le_of_lt hp) h

theorem all_permStep {n : Nat} {used : List (BitVec n)} (ht : used.length < 2 ^ n) :
    All (· ∉ used) (permStep n used) := by
  intro i
  have := le_length_unusedG n used
  have hi : i.val < (unusedG n used).length := by have := i.isLt; omega
  show _ ∉ used
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact mem_unusedG.1 (List.getElem_mem hi)

theorem lazyPerm_hit {x y : Block} {t : List (Block × Block)} (hx : t.lookup x = some y) :
    lazyPerm x t = .pure (y, t) := by unfold lazyPerm; rw [hx]

theorem lazyPerm_fresh {x : Block} {t : List (Block × Block)} (hx : t.lookup x = none) :
    lazyPerm x t = (permStep 128 (t.map (·.2))).bind fun y => .pure (y, (x, y) :: t) := by
  unfold lazyPerm permStep; rw [hx, List.length_map]; rfl

variable {x : Block} {t : List (Block × Block)}

theorem expect_lazyPerm_fresh (hx : t.lookup x = none) (hu : (t.map (·.2)).Nodup) (ht : t.length < 2 ^ 128)
    (f : Block × List (Block × Block) → Rat) :
    (lazyPerm x t).expect f =
      lsum (unusedG 128 (t.map (·.2))) (fun y => f (y, (x, y) :: t)) / (2 ^ 128 - t.length) := by
  rw [lazyPerm_fresh hx, expect_bind, expect_permStep_eq hu (by rwa [List.length_map]), List.length_map]
  rfl

theorem lazyPerm_fresh_le (hx : t.lookup x = none) (ht : t.length < 2 ^ 128)
    {f : Block × List (Block × Block) → Rat} (hf : ∀ r, 0 ≤ f r) :
    (lazyPerm x t).expect f ≤ 2 ^ 128 / (2 ^ 128 - t.length) * avg fun y => f (y, (x, y) :: t) := by
  rw [lazyPerm_fresh hx, expect_bind]
  have := expect_permStep_le (used := t.map (·.2)) (by rwa [List.length_map])
    (g := fun y => f (y, (x, y) :: t)) fun _ => hf _
  rwa [List.length_map] at this

theorem all_lazyPerm_fresh (hx : t.lookup x = none) (ht : t.length < 2 ^ 128) :
    All (fun r => r.1 ∉ t.map (·.2) ∧ r.2 = (x, r.1) :: t) (lazyPerm x t) := by
  rw [lazyPerm_fresh hx]
  exact (all_permStep (by rwa [List.length_map])).bind fun y hy => ⟨hy, rfl⟩

end Faest
