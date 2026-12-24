import NistP.Cores.P521Ifma256.Bits
import NistP.Arith.NetSound
import NistP.Word.Embed
/-! # Indices made of bits of a long number: proofs -/
namespace NistP.Cores
open Isa NistP.Arith NistP.Sched

theorem wordsNat_testBit : ∀ (l : List W) (i j : Nat), j < 64 →
    (wordsNat l).testBit (64 * i + j) = (l.getD i 0).toNat.testBit j
  | [], _, _, _ => by simp [wordsNat]
  | w :: r, i, j, hj => by
    rw [wordsNat, Nat.add_comm, Nat.testBit_two_pow_mul_add _ w.isLt]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [ite_eq_right (by omega), show 64 * (i + 1) + j - 64 = 64 * i + j by omega, wordsNat_testBit r i j hj]; rfl

theorem bitsNum_lt (x : Nat) : ∀ l : List Sel, bitsNum x l < 2 ^ l.length
  | [] => by simp [bitsNum]
  | s :: r => by
    have := bitsNum_lt x r
    have := Bool.toNat_le (s.eval x)
    simp only [bitsNum, List.length_cons, Nat.pow_succ]; omega

theorem bitsNum_append (x : Nat) : ∀ a b : List Sel, bitsNum x (a ++ b) = bitsNum x a + 2 ^ a.length * bitsNum x b
  | [], b => by simp [bitsNum]
  | s :: r, b => by simp only [List.cons_append, bitsNum, bitsNum_append x r b, List.length_cons]; ring

theorem bitsNum_range (x v lo : Nat) (f : Nat → Sel) : ∀ n, (∀ j, j < n → (f j).eval x = v.testBit (lo + j)) →
    bitsNum x ((List.range n).map f) = (v >>> lo) % 2 ^ n
  | 0, _ => by simp [bitsNum, Nat.mod_one]
  | n + 1, h => by
    rw [List.range_succ, List.map_append, bitsNum_append, bitsNum_range x v lo f n fun j hj => h j (by omega)]
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil, bitsNum, h n (by omega)]
    rw [Nat.mod_pow_succ, ← Nat.testBit_shiftRight, Nat.toNat_testBit]; simp

theorem sliceSels_sound {σ : Nat → W} {words s l} (h : sliceSels words s = some l) :
    l.length = s.len ∧ bitsNum (wordsNat (words.map (·.eval σ))) l = ((s.src.eval σ).toNat >>> s.lo) % 2 ^ s.len := by
  unfold sliceSels at h
  split at h
  · rename_i v e
    cases h
    refine ⟨by simp, ?_⟩
    rw [e]
    exact bitsNum_range _ _ _ _ _ fun j _ => by simp only [Atom.eval]; split <;> simp_all [Sel.eval]
  · dsimp only at h
    split at h
    · rename_i c
      cases h
      refine ⟨by simp, bitsNum_range _ _ _ _ _ fun j hj => ?_⟩
      simp only [Sel.eval]
      rw [Nat.add_assoc, wordsNat_testBit _ _ _ (by omega)]
      simp [List.getD_eq_getElem?_getD, c.1]
    · cases h

theorem catSels_sound {σ : Nat → W} {words} : ∀ {c l}, catSels words c = some l →
    bitsNum (wordsNat (words.map (·.eval σ))) l = catNat σ c
  | [], l, h => by cases h; rfl
  | s :: r, l, h => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [bitsNum_append, (sliceSels_sound ha).2, (sliceSels_sound (σ := σ) ha).1, catSels_sound hb]; rfl

theorem sat_append {F : Calls} {σ} : ∀ (a b : List Stmt) (i : Nat), Sat F σ i (a ++ b) → Sat F σ i a ∧ Sat F σ (i + bodyLen a) b
  | [], _, _, h => ⟨trivial, h⟩
  | s :: a, b, i, h => by
    have := sat_append a b _ h.2
    exact ⟨⟨h.1, this.1⟩, by rw [bodyLen, ← Nat.add_assoc]; exact this.2⟩

theorem sat_cats {F : Calls} {σ} : ∀ (c : List (List Slice)) (i : Nat), Sat F σ i (c.map .cat) →
    (List.range c.length).map (fun j => σ (i + j)) = c.map (catEval σ)
  | [], _, _ => rfl
  | s :: c, i, h => by
    have := sat_cats c (i + 1) h.2
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, ← this]
    congr 1
    · exact h.1
    · apply List.map_congr_left; intro j _; simp [Nat.add_assoc, Nat.add_comm 1]

theorem bodyLen_eq : ∀ l, bodyLen l = bodyWidth l
  | [] => rfl
  | s :: r => by simp [bodyLen, bodyWidth, bodyLen_eq r]

theorem withBits_eval {F : Calls} {h cats specs} (ok : bitsOk h cats specs = true) (x : List W) :
    (withBits h cats).eval F x = specs.map fun l => BitVec.ofNat 64 (bitsNum (wordsNat (h.eval F x)) l) := by
  simp only [bitsOk, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, e⟩, -⟩ := ok
  have s := (withBits h cats).nodes_sat F x w1
  obtain ⟨s1, s2⟩ := sat_append _ _ _ s
  have hv : h.eval F x = h.outs.map (·.eval ((withBits h cats).nodes F.fn x)) := by
    rw [← Fn.eval_of_sat h (by simp only [Fn.wf, w2, ← bodyLen_eq, w3]; rfl) s1]
    simp only [Fn.eval, Fn.nodes]
    have : (List.range h.nIn).map (((List.range h.nIn).map ((withBits h cats).nodes F.fn x)).getD · 0) =
        (List.range h.nIn).map (x.getD · 0) := by
      apply List.map_congr_left
      intro i hi
      have hi : i < h.nIn := by simpa using hi
      simp [hi, (withBits h cats).nodes_in F x i hi]
    simp only [Fn.nodes] at this
    rw [this]
  have := sat_cats _ _ s2
  rw [hv, Fn.eval]
  simp only [withBits, List.map_map] at this ⊢
  refine Eq.trans this ?_
  apply List.ext_getElem
  · simpa using congrArg List.length e
  · intro j h1 h2
    simp only [List.length_map] at h1 h2
    have : catSels h.outs cats[j] = some specs[j] := by
      have := congrArg (·[j]?) e
      simpa [h1, h2] using this
    simp only [List.getElem_map, catEval, catSels_sound this]

theorem lookup_zipIdx (f : List Sel → Rng) : ∀ (l : List (List Sel)) (k j : Nat) (h : j < l.length),
    List.lookup (k + j) ((l.zipIdx k).map fun e => (e.2, f e.1)) = some (f l[j])
  | s :: r, k, 0, _ => by simp
  | s :: r, k, j + 1, h => by
    have := lookup_zipIdx f r (k + 1) j (by simpa using h)
    simp only [List.zipIdx_cons, List.map_cons, List.lookup, show (k + (j + 1) == k) = false by simp]
    rw [show k + (j + 1) = k + 1 + j by omega]; exact this

/-- STATUS: indices that pass `bitsOk` are the named bits of the number whose words the scalar stage computes.
It is stated for inputs in the ranges and congruences of the input side. -/
theorem withBits_meets {F : Calls} {m : Nat} {h cats specs i} {X : List (ZMod m) → Nat} (ok : bitsOk h cats specs = true)
    (hX : ∀ x, i.InRange x → wordsNat (h.eval F x) = X (i.res m x)) :
    Meets m i (indexSide specs) ((withBits h cats).eval F)
      fun a b => b = specs.map fun l => (bitsNum (X a) l : ZMod m) := by
  intro x hx
  rw [withBits_eval ok, hX x hx]
  obtain ⟨len, few⟩ : (∀ l ∈ specs, l.length ≤ 64) ∧ specs.length ≤ vbase := by
    simp only [bitsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok; exact ok.2
  beta_reduce
  generalize X (i.res m x) = y
  have key : ∀ j (hj : j < specs.length), (indexSide specs).words.get j = ⟨0, 2 ^ specs[j].length - 1⟩ ∧
      (indexSide specs).words.int (specs.map fun l => BitVec.ofNat 64 (bitsNum y l)) j = bitsNum y specs[j] := fun j hj => by
    have a : (indexSide specs).words.get j = ⟨0, 2 ^ specs[j].length - 1⟩ := by
      have := lookup_zipIdx (fun l => ⟨0, 2 ^ l.length - 1⟩) specs 0 j hj
      simp only [Nat.zero_add] at this
      simp only [Ranges.get, indexSide, this, Option.getD_some]
    refine ⟨a, ?_⟩
    have b := bitsNum_lt y specs[j]
    have c : 2 ^ specs[j].length ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (len _ (List.getElem_mem hj))
    rw [Ranges.int_lt _ _ (by omega)]
    simp only [a, dec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨fun e he => ?_, by simp [indexSide], by simp [indexSide], by simp [indexSide]⟩, ?_⟩
  · have hj : e.1 < specs.length := by
      simp only [indexSide, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      simpa using (List.mem_zipIdx ha).2.1
    rw [(key _ hj).2, (key _ hj).1]
    have b := bitsNum_lt y specs[e.1]
    have : ((2 ^ specs[e.1].length : Nat) : Int) = 2 ^ specs[e.1].length := by push_cast; rfl
    dsimp only; omega
  · apply List.ext_getElem
    · simp [Side.res, Side.vals, indexSide]
    · intro j h1 h2
      simp only [List.length_map] at h2
      have := (key j h2).2
      simp only [Side.res, Side.vals, List.getElem_map]
      simp only [indexSide, List.getElem_map, List.getElem_range, Fe.val] at this ⊢
      rw [this]; simp

end NistP.Cores
