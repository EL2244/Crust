import Refine.GlazeNamed.Witness.Carried.Flows
import Refine.GlazeNamed.Proof.Game.Twist
import Refine.GlazeNamed.Proof.Lists
/-! # A stream that expands to the rotation of kept words -/
noncomputable section
namespace Refine.Glaze.Play.Reader
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Finset Rotation

/-- The words of a twist in the support pass the two tests of the rotation. -/
theorem kept_of {ω : Fin 257 → Fin 129 → Spec.Words} (h : ω ∈ Rotation.spec.law.support) (t : Fin 257) : (∀ n, 2 ^ 28 ≤ (ω t n).1.val) ∧
    (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, Spec.vector t (ω t) i ^ 2 := by
  have k : ω t ∈ (Spec.kept t).support := by
    have : Common.indep Spec.kept ω ≠ 0 := h
    rw [Common.indep_apply, prod_ne_zero_iff] at this
    exact this t (mem_univ _)
  let w : Spec.Words := (⟨2 ^ 28, by norm_num⟩, ⟨2 ^ 61, by norm_num⟩)
  have big : w ∈ (Common.given (Common.unif Spec.Words) fun x => 2 ^ 28 ≤ x.1.val).support :=
    mem_given (PMF.mem_support_uniformOfFintype _) le_rfl
  refine ⟨fun n => ?_, Common.given_passes (Common.event_ne_zero_iff.2 ⟨fun _ => w, ?_, ?_⟩) k⟩
  · have := Common.support_given_subset k
    rw [PMF.mem_support_iff, Common.each_apply, prod_ne_zero_iff] at this
    exact Common.given_passes (test := fun x : Spec.Words => 2 ^ 28 ≤ x.1.val)
      (Common.event_ne_zero_iff.2 ⟨w, (le_rfl : 2 ^ 28 ≤ w.1.val), PMF.mem_support_uniformOfFintype _⟩) (this n (mem_univ _))
  · have p : 2 ^ 56 ≤ (((Spec.pair w).1 + 2 ^ 19) / 2 ^ 20) ^ 2 ∧ 2 ^ 56 ≤ (((Spec.pair w).2 + 2 ^ 19) / 2 ^ 20) ^ 2 := by decide +kernel
    have each (i : Fin 257) : (if t ≤ i then (2 : ℤ) ^ 56 else 0) ≤ Spec.vector t (fun _ => w) i ^ 2 := by
      unfold Spec.vector
      split
      · dsimp only; split
        · exact p.1
        · exact p.2
      · exact sq_nonneg _
    have s := sum_le_sum fun i (_ : i ∈ univ) => each i
    rw [← sum_filter, sum_const, show filter (fun i => t ≤ i) univ = Ici t from by ext; simp, Fin.card_Ici, nsmul_eq_mul,
      Nat.cast_sub t.isLt.le] at s
    have z : (0 : ℤ) ≤ ∑ i, Spec.vector t (fun _ => w) i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [Set.mem_setOf_eq]
    push_cast at s ⊢
    linarith
  · rw [PMF.mem_support_iff, Common.each_apply, prod_ne_zero_iff]
    exact fun _ _ => big

/-- The pairs that vector t reads, and their bytes. -/
def pairsOf (t : ℕ) (w : Fin 129 → Spec.Words) : List Spec.Words := (List.ofFn w).take ((257 - t + 1) / 2)
def wordBytes (x : Spec.Words) : Bytes := le 8 x.1.val ++ le 8 x.2.val
def entriesOf (t : ℕ) (w : Fin 129 → Spec.Words) : List ℤ := (flat ((pairsOf t w).map Spec.pair)).take (257 - t)
theorem pairsOf_length (t w) : (pairsOf t w).length = (257 - t + 1) / 2 := by
  rw [pairsOf, List.length_take, List.length_ofFn]; omega
theorem entriesOf_length (t w) : (entriesOf t w).length = 257 - t := by
  rw [entriesOf, List.length_take, flat_length, List.length_map, pairsOf_length]; omega
theorem vector_eq (t : Fin 257) (w) (n : Fin 257) : Spec.vector t w n = pad t (entriesOf t w) n := by
  unfold Spec.vector pad
  have l := pairsOf_length t w
  by_cases c : t ≤ n
  · have c' : t.val ≤ n.val := c
    have := n.isLt
    rw [if_pos c, if_pos c', getElem!_pos _ _ (by rw [entriesOf_length]; omega)]
    simp only [entriesOf, List.getElem_take]
    rw [← getElem!_pos (flat _) _ (by rw [flat_length, List.length_map]; omega), flat_get _ _ (by rw [List.length_map]; omega)]
    simp only [List.getElem_map, pairsOf, List.getElem_take, List.getElem_ofFn]
    rfl
  · rw [if_neg c, if_neg (show ¬ t.val ≤ n.val from c)]
theorem at_entries {f : Flow} {t j : ℕ} {w : Fin 129 → Spec.Words} (big : ∀ n, 2 ^ 28 ≤ (w n).1.val)
    (a : At f j ((pairsOf t w).flatMap wordBytes)) :
    entries (257 - t) f j = some (entriesOf t w, j + ((pairsOf t w).flatMap wordBytes).length) := by
  have := At.draws (S := pair f) wordBytes Spec.pair (pairsOf t w) (fun x hx i b => by
    obtain ⟨n, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hx)
    have len : (wordBytes (w n)).length = 16 := by simp [wordBytes]
    have n1 : number ((wordBytes (w n)).take 8) = (w n).1.val := by
      rw [wordBytes, List.take_left' (le_length ..), number_small ((w n).1.isLt.trans_eq (by norm_num))]
    have n2 : number ((wordBytes (w n)).drop 8) = (w n).2.val := by
      rw [wordBytes, List.drop_left' (le_length ..), number_small ((w n).2.isLt.trans_eq (by norm_num))]
    rw [pair, b.first (v := Spec.pair (w n)) len (by rw [n1, n2, if_pos (big n), pair_eq]), len]) a
  rw [pairsOf_length] at this
  rw [entries, this]; rfl
theorem retry_first {α : Type} {try' : ℕ → Option (α × ℕ)} {keep : α → Prop} {i x} (e : try' i = some x) (k : keep x.1) :
    retry try' keep i = some x := by
  have z : ∃ y ∈ tried try' 0 i >>= try', keep y.1 := ⟨x, e, k⟩
  have ex : ∃ n, ∃ y ∈ tried try' n i >>= try', keep y.1 := ⟨0, z⟩
  rw [retry, dif_pos ex, (Nat.find_eq_zero ex).2 z]
  exact e
theorem sum_vector (t : Fin 257) (w) : ∑ n, Spec.vector t w n ^ 2 = Glaze.sq (entriesOf t w) := by
  have ht := t.isLt
  simp only [vector_eq]
  rw [Fin.sum_univ_eq_sum_range (fun n => pad t (entriesOf t w) n ^ 2), ← sq257_pad (entriesOf t w) t (by rw [entriesOf_length]; omega)]
  rfl
variable (ω : Fin 257 → Fin 129 → Spec.Words)
def wordsAt (t : ℕ) : Fin 129 → Spec.Words := ω (Fin.ofNat 257 t)
def rotationBytes (n : ℕ) : Bytes := (List.range n).flatMap fun t => (pairsOf t (wordsAt ω t)).flatMap wordBytes
theorem at_made {f : Flow} (h : ω ∈ Rotation.spec.law.support) (n : ℕ) (hn : n ≤ 257) (a : At f 0 (rotationBytes ω n)) :
    Rotation.made f n = some ((List.range n).map fun t => (Rotation.lifted (entriesOf t (wordsAt ω t)), Rotation.sign (entriesOf t (wordsAt ω t))),
      (rotationBytes ω n).length) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : rotationBytes ω (n + 1) = rotationBytes ω n ++ (pairsOf n (wordsAt ω n)).flatMap wordBytes := by
      rw [rotationBytes, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl
    rw [e] at a
    obtain ⟨big, keep⟩ := kept_of h (Fin.ofNat 257 n)
    have v : (Fin.ofNat 257 n).val = n := Nat.mod_eq_of_lt (by omega)
    rw [sum_vector, v] at keep
    have r := retry_first (keep := fun x => ((257 - n : ℕ) : ℤ) * 2 ^ 56 ≤ 4 * Glaze.sq x) (at_entries big a.split.2)
      (by rw [Nat.cast_sub (by omega)]; exact keep)
    have := ih (by omega) a.split.1
    rw [Rotation.made] at this
    rw [Rotation.made, List.range'_concat, List.foldlM_append, this, e, List.range_succ, List.map_append, List.length_append]
    rw [Nat.zero_add] at r
    simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul, reflection_eq, r]
    rfl
/-- On a stream of the words, expand gives their rotation. -/
theorem ex_rotation (h : ω ∈ Rotation.spec.law.support) : ∃ f, ∀ H s i k, stream H "glaze/rotation" [s, eight i, eight k] = f →
    ∃ r ∈ expand H s i k, Turns r ω ∧ r.vectors.length = 257 ∧ r.tag = [s, eight i, eight k].flatMap fun b => eight b.length ++ b := by
  refine ⟨opening (rotationBytes ω 257), fun H s i k e => ⟨_, by rw [expand_eq, e, at_made ω h 257 le_rfl (at_opening _)]; rfl,
    fun t => ?_, by simp only [List.length_map, List.length_range], rfl⟩⟩
  have ht := t.isLt
  have w : wordsAt ω t = ω t := congrArg ω (Fin.ofNat_val_eq_self t)
  have lx := entriesOf_length t (ω t)
  have sg : Spec.sign ω t = Rotation.sign (entriesOf t (ω t)) := by rw [Spec.sign, vector_eq, Rotation.sign]; simp [pad]
  dsimp only
  rw [getElem!_pos _ _ (by simp only [List.length_map, List.length_range]; omega),
    getElem!_pos (List.map _ _) _ (by simp only [List.length_map, List.length_range]; omega)]
  simp only [List.getElem_map, List.getElem_range, w]
  refine ⟨sg, by simp [Rotation.lifted, lx], fun n => ?_⟩
  have hn := n.isLt
  rw [Spec.mirror, vector_eq, sg, sum_vector]
  generalize entriesOf t (ω t) = x at lx
  unfold pad Rotation.lifted
  by_cases c : n = t
  · subst c
    rw [if_pos le_rfl, if_pos rfl, if_pos le_rfl, Nat.sub_self, getElem!_pos (List.set _ _ _) 0 (by simp; omega), List.getElem_set_self]
    rfl
  · have : n.val ≠ t.val := fun e => c (Fin.ext e)
    rw [if_neg c, add_zero]
    split
    · rw [getElem!_pos (List.set _ _ _) _ (by simp; omega), List.getElem_set_ne (by omega), getElem!_pos _ _ (by omega)]
    · rfl
/-- On a stream of the coins, the matrix is the rounded one. -/
theorem ex_matrix (v : Twist .spec) : ∃ f, ∀ H r, stream H "glaze/rotation-round" [r.tag] = f → Turns r v.word →
    r.vectors.length = 257 → matrix H r = Argument.flat v.rounded := by
  refine ⟨laid 4 fun n => (v.coins (Fin.ofNat 257 (n / 257)) (Fin.ofNat 257 n)).val, fun H r e hω hl => Eq.symm ?_⟩
  rw [matrix, e, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.ofFn_mul]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_)))
  have hj := j.isLt
  have a : (i.val * 257 + j.val) / 257 = i := by omega
  have b : Fin.ofNat 257 (i.val * 257 + j.val) = j := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have lt := (v.coins i j).isLt
  simp only [Function.comp]
  rw [read_laid (by norm_num) _ _ ((Fin.isLt _).trans (by norm_num)), show (i.val * 257 + j.val) % 257 = j by omega, a, b,
    Fin.ofNat_val_eq_self, Nat.mod_eq_of_lt lt, ← column_same hl hω]
  rfl

end Refine.Glaze.Play.Reader
