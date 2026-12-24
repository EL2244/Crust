import NistP.Cores.A64P384.Hand
import NistP.Cores.A64P384.Follow
import NistP.Cert.Shell.Facts
import NistP.Arith.CertSound
/-!
# Six words from six words and a count of `2^384`

The count is at most 2.  `delta = 2^384 - p` is added for each, and once more if one of these sums carries; then the words are small, and nothing carries again.
-/
set_option exponentiation.threshold 600
namespace NistP.Cores.P384A64h
open Isa NistP.Word NistP.Arith NistP.Shell NistP.Cores.A64P384 NistP.Cores.A64P384.Hand

/-- Six words with `delta` added under a mask, and the mask of the carry. -/
def plusFn : Fn := ⟨7, [.cat [⟨.n 6, 0, 32⟩], .op .sub (.c 0) (.n 7) (.c 0), .cat [⟨.n 6, 0, 1⟩],
  .op .add (.n 0) (.n 8) (.c 0), .op (.carry 64) (.n 0) (.n 8) (.c 0), .op .adc (.n 1) (.n 7) (.n 11), .op (.carry 64) (.n 1) (.n 7) (.n 11),
  .op .adc (.n 2) (.n 9) (.n 13), .op (.carry 64) (.n 2) (.n 9) (.n 13), .op .adc (.n 3) (.c 0) (.n 15), .op (.carry 64) (.n 3) (.c 0) (.n 15),
  .op .adc (.n 4) (.c 0) (.n 17), .op (.carry 64) (.n 4) (.c 0) (.n 17), .op .adc (.n 5) (.c 0) (.n 19), .op (.carry 64) (.n 5) (.c 0) (.n 19),
  .op .sub (.c 0) (.n 21) (.c 0)], [.n 10, .n 12, .n 14, .n 16, .n 18, .n 20, .n 22]⟩

def foldFn (p : Nat) : Fn := ⟨7, [.cat [⟨.n 6, 0, 1⟩], .op (.sext 1) (.n 7) (.c 0) (.c 0), .cat [⟨.n 6, 1, 1⟩], .op (.sext 1) (.n 9) (.c 0) (.c 0),
  .op .or (.n 8) (.n 10) (.c 0), .app p [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 11] 7, .app p [.n 12, .n 13, .n 14, .n 15, .n 16, .n 17, .n 10] 7,
  .op .or (.n 18) (.n 25) (.c 0), .app p [.n 19, .n 20, .n 21, .n 22, .n 23, .n 24, .n 26] 7], [.n 27, .n 28, .n 29, .n 30, .n 31, .n 32]⟩

def num (σ : Nat → W) (i : Nat) : Int :=
  (σ i).toNat + 2 ^ 64 * (σ (i + 1)).toNat + 2 ^ 128 * (σ (i + 2)).toNat + 2 ^ 192 * (σ (i + 3)).toNat + 2 ^ 256 * (σ (i + 4)).toNat + 2 ^ 320 * (σ (i + 5)).toNat

theorem num_range (σ : Nat → W) (i : Nat) : 0 ≤ num σ i ∧ num σ i < 2 ^ 384 := by
  have := (σ i).isLt; have := (σ (i + 1)).isLt; have := (σ (i + 2)).isLt; have := (σ (i + 3)).isLt; have := (σ (i + 4)).isLt; have := (σ (i + 5)).isLt
  unfold num; omega

def Mask (m : W) (b : Int) : Prop := m = 0 ∧ b = 0 ∨ m = -1 ∧ b = 1

theorem plus_eval (F : Calls) (x : List W) {b : Int} (h : Mask (x.getD 6 0) b) :
    ∃ c, Mask ((plusFn.eval F x).getD 6 0) c ∧ num ((plusFn.eval F x).getD · 0) 0 + 2 ^ 384 * c = num (x.getD · 0) 0 + delta * b := by
  have s := plusFn.nodes_sat F x (by decide)
  have i (j : Nat) (hj : j < 7 := by decide) := plusFn.nodes_in F x j hj
  unfold Fn.eval
  generalize plusFn.nodes F.fn x = σ at *
  simp only [plusFn, Sat, Stmt.Sat, Stmt.width, evalN, Nat.reduceAdd, show ∀ v, (Atom.c v).eval σ = v from fun _ => by rw [Atom.eval]] at s
  obtain ⟨l, n, t, s0, c0, s1, c1, s2, c2, s3, c3, s4, c4, s5, c5, m, -⟩ := s
  have e0 := n_adc_carry (c := 0) (s0.trans (by simp [Op.eval])) c0 (by decide)
  have e1 := n_adc_carry s1 c1 e0.2
  have e2 := n_adc_carry s2 c2 e1.2
  have e3 := n_adc_carry s3 c3 e2.2
  have e4 := n_adc_carry s4 c4 e3.2
  have e5 := n_adc_carry s5 c5 e4.2
  have k : ((σ 8).toNat : Int) = (2 ^ 64 - 2 ^ 32 + 1) * b ∧ ((σ 7).toNat : Int) = (2 ^ 32 - 1) * b ∧ ((σ 9).toNat : Int) = b := by
    rw [n, l, t]
    simp only [catEval, catNat, evalN, i 6]
    rcases h with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rw [u] <;> decide
  refine ⟨(σ 21).toNat, ?_, ?_⟩
  · change Mask (σ 22) _
    rw [m]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 e5.2 with z | z <;> rw [z]
    · exact .inl ⟨by rw [show σ 21 = 0 from BitVec.eq_of_toNat_eq z]; rfl, rfl⟩
    · exact .inr ⟨by rw [show σ 21 = 1 from BitVec.eq_of_toNat_eq z]; rfl, rfl⟩
  · change ((σ 10).toNat : Int) + _ * (σ 12).toNat + _ * (σ 14).toNat + _ * (σ 16).toNat + _ * (σ 18).toNat + _ * (σ 20).toNat + _ = _
    simp only [num, Nat.reduceAdd, Nat.zero_add, ← i 0, ← i 1, ← i 2, ← i 3, ← i 4, ← i 5, show (0 : W).toNat = 0 from rfl] at *
    unfold delta
    omega

def foldSpec : Spec where
  m := params384.p
  inp := { words := [(6, ⟨0, 2⟩)], sums := [], elems := [seven] }
  out := { words := (List.range 6).map (·, ⟨0, 2 ^ 64 - 1⟩), sums := [], elems := [six] }
  prog := same

theorem mask_or {x y : W} {a b : Int} (h : Mask x a) (k : Mask y b) : Mask (Op.eval .or x y 0) (max a b) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold Mask <;> decide

theorem fold_holds {F : Calls} {p : Nat} {g f : Fn} (e : Exact F p g) (h : g = plusFn ∧ f = foldFn p) : foldSpec.Holds (f.eval F) (f.Pre F) := by
  obtain ⟨rfl, rfl⟩ := h
  intro x ⟨hw, _⟩
  have w := hw _ (List.mem_cons_self ..)
  have a (i : Nat) (hi : i < 7) : foldSpec.inp.words.int x i = (x.getD i 0).toNat :=
    int_zero (by revert i; decide) (Nat.lt_trans hi (by decide)) x
  rw [a _ (by decide)] at w
  change ((x.getD 6 0).toNat : Int) ≤ 2 at w
  have s := (foldFn p).nodes_sat F x rfl
  have i (j : Nat) (hj : j < 7 := by decide) := (foldFn p).nodes_in F x j hj
  have ev : (foldFn p).eval F x = (foldFn p).outs.map (·.eval ((foldFn p).nodes F.fn x)) := rfl
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [foldFn, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact (e _).2.2 (pre_of_plain rfl _)
  rw [ev]
  generalize (foldFn p).nodes F.fn x = σ at *
  simp only [foldFn, Sat, Stmt.Sat, Stmt.width, evalN, Nat.reduceAdd, show ∀ v, (Atom.c v).eval σ = v from fun _ => by rw [Atom.eval], List.map,
    fun y => (e y).1] at s ⊢
  obtain ⟨b0, m0, b1, m1, o1, p1, p2, o2, p3, -⟩ := s
  obtain ⟨u, v, hu, hv, t⟩ : ∃ u v : Int, Mask (σ 11) u ∧ Mask (σ 10) v ∧ v ≤ u ∧ u + v = (x.getD 6 0).toNat := by
    rw [o1, m1, m0, b1, b0]
    simp only [catEval, catNat, evalN, i 6]
    obtain z | z | z : (x.getD 6 0).toNat = 0 ∨ (x.getD 6 0).toNat = 1 ∨ (x.getD 6 0).toNat = 2 := by omega
    · exact ⟨0, 0, by rw [z]; unfold Mask; decide⟩
    · exact ⟨1, 0, by rw [z]; unfold Mask; decide⟩
    · exact ⟨1, 1, by rw [z]; unfold Mask; decide⟩
  obtain ⟨c1, k1, e1⟩ := plus_eval F [σ 0, σ 1, σ 2, σ 3, σ 4, σ 5, σ 11] hu
  obtain ⟨c2, k2, e2⟩ := plus_eval F [σ 12, σ 13, σ 14, σ 15, σ 16, σ 17, σ 10] hv
  rw [← p1 6 (by decide)] at k1
  rw [← p2 6 (by decide)] at k2
  obtain ⟨c3, k3, e3⟩ := plus_eval F [σ 19, σ 20, σ 21, σ 22, σ 23, σ 24, σ 26] (b := max c1 c2) (o2 ▸ mask_or k1 k2)
  have n {y : List W} {k : Nat} (h : ∀ j, j < 7 → σ (k + j) = y.getD j 0) : num (y.getD · 0) 0 = num σ k := by
    simp only [num, Nat.zero_add, ← h 0 (by decide), ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide), ← h 4 (by decide), ← h 5 (by decide), Nat.add_zero]
  rw [n p1] at e1
  rw [n p2] at e2
  rw [n p3] at e3
  change _ = num σ 0 + _ at e1
  change _ = num σ 12 + _ at e2
  change _ = num σ 19 + _ at e3
  have b (j : Nat) (hj : j < 6) : foldSpec.out.words.int [σ 27, σ 28, σ 29, σ 30, σ 31, σ 32] j = (σ (27 + j)).toNat := by
    rw [int_zero (by revert j; decide) (Nat.lt_trans hj (by decide))]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  refine ⟨⟨fun t ht => ?_, fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
    have hj := List.mem_range.1 hj
    have := (σ (27 + j)).isLt
    rw [b j hj, (by decide : ∀ j < 6, (foldSpec.out.words.get j).hi = 2 ^ 64 - 1) j hj]; omega
  · refine congr_same (a := Fe.val foldSpec.out.words _ six) (b := Fe.val foldSpec.inp.words x seven) ⟨-(u + v) - max c1 c2, ?_⟩
    have r0 := num_range σ 0; have r1 := num_range σ 12; have r2 := num_range σ 19; have r3 := num_range σ 27
    have o : Fe.val foldSpec.out.words [σ 27, σ 28, σ 29, σ 30, σ 31, σ 32] six = num σ 27 := by
      simp only [Fe.val, six, b, Nat.reduceLT, num]; ring
    have q : Fe.val foldSpec.inp.words x seven = num σ 0 + 2 ^ 384 * (u + v) := by
      simp only [Fe.val, seven, a, Nat.reduceLT, num, Nat.zero_add, i 0, i 1, i 2, i 3, i 4, i 5, t.2]; ring
    rw [o, q, show ((foldSpec.m : Nat) : Int) = 2 ^ 384 - delta by decide]
    generalize num σ 0 = y0, num σ 12 = y1, num σ 19 = y2, num σ 27 = y3 at *
    unfold delta at *
    rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hv with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases k1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases k2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      rcases k3 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

end NistP.Cores.P384A64h
