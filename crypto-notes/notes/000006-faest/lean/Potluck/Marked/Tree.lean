import Potluck.Marked.Params
import Faest.Proof.TreeMuIdeal
import Faest.Proof.TreeLeaves
import Faest.Proof.SufWalk2
import Faest.Proof.BitsLin
/-! The hybrid over the marked keys, as a distribution of leaf data. -/
namespace Faest.Quantum.Marked
open Ctx
variable {C : Ctx} {iv : BitVec 128} {uh : BitVec (3 * C.P.lam)}

noncomputable def avgF (G : (Nat → C.KeyOut) → Rat) : Rat :=
  avg fun f : Vector C.KeyOut (3 * C.P.L) => G fun q => f.getD q (0, 0, 0)

def setAt (f : Nat → C.KeyOut) (p : Nat) (o : C.KeyOut) (q : Nat) : C.KeyOut := if q = p then o else f q

theorem avgF_map (σ : Nat → C.KeyOut → C.KeyOut) (h1 : ∀ q o, σ q (σ q o) = o)
    (h2 : ∀ q o, 3 * C.P.L ≤ q → σ q o = o) (G : (Nat → C.KeyOut) → Rat) :
    avgF (fun f => G fun q => σ q (f q)) = avgF G := by
  unfold avgF
  rw [← avg_inj (fun f : Vector C.KeyOut (3 * C.P.L) => Vector.ofFn fun q => σ q.val f[q]) ?_
    (fun f => G fun q => f.getD q (0, 0, 0))]
  · refine avg_congr fun f => congrArg G (funext fun q => ?_)
    by_cases h : q < 3 * C.P.L
    · simp [Vector.getD, h]
    · simp [Vector.getD, h, h2 q _ (by omega)]
  · intro a b h
    refine Vector.ext fun q hq => ?_
    simpa [h1] using congrArg (fun v => σ q v[q]) h

theorem avgF_set {p : Nat} (hp : p < 3 * C.P.L) (G : (Nat → C.KeyOut) → Rat) :
    avg (fun o => avgF fun f => G (setAt f p o)) = avgF G := by
  unfold avgF
  rw [← si_swap (fun (f : Vector C.KeyOut (3 * C.P.L)) o => f.setIfInBounds p o) (fun f o => f.getD p o)
    (fun f o => si_set1 f p o) (fun f o => si_set2 f p o) (fun f => G fun q => f.getD q (0, 0, 0))]
  refine avg_congr fun o => avg_congr fun f => congrArg G (funext fun q => ?_)
  simp only [setAt, Vector.getD, Vector.toArray_setIfInBounds, getD_setIfInBounds, Vector.size_toArray]
  grind

theorem outAt_mem {r R f p} (h : p ∈ R) : C.outAt iv uh r R f p = f p := by rw [outAt, ite_eq_left h]

theorem outAt_child {r R f p} (h : p ∉ R) (hp : C.P.placeParent p < p) : C.outAt iv uh r R f p =
    C.expandKey iv uh p (C.keyFrom p (C.outAt iv uh r R f (C.P.placeParent p))) := by
  rw [outAt, ite_eq_right h, ite_eq_left hp]

theorem outAt_top {r R f p} (h : p ∉ R) (hp : ¬ C.P.placeParent p < p) :
    C.outAt iv uh r R f p = C.expandKey iv uh p r := by rw [outAt, ite_eq_right h, ite_eq_right hp]

theorem outAt_map {r R} (σ : Nat → C.KeyOut → C.KeyOut) (h1 : ∀ q o, q ∉ R → σ q o = o)
    (h2 : ∀ q o, q ∉ R → C.P.placeParent q < q → C.keyFrom q (σ (C.P.placeParent q) o) = C.keyFrom q o) (f : Nat → C.KeyOut) :
    C.outAt iv uh r R (fun q => σ q (f q)) = fun q => σ q (C.outAt iv uh r R f q) := by
  funext q
  induction q using Nat.strongRecOn with | _ q ih =>
  by_cases h : q ∈ R
  · rw [outAt_mem h, outAt_mem h]
  by_cases hp : C.P.placeParent q < q
  · rw [outAt_child h hp, outAt_child h hp, ih _ hp, h2 _ _ h hp, h1 _ _ h]
  · rw [outAt_top h hp, outAt_top h hp, h1 _ _ h]

theorem outAt_extend (r R f p) :
    C.outAt iv uh r (R ++ [p]) (setAt f p (C.outAt iv uh r R f p)) = C.outAt iv uh r R f := by
  funext q
  induction q using Nat.strongRecOn with | _ q ih =>
  by_cases e : q = p
  · rw [outAt_mem (by simp [e]), setAt, ite_eq_left e, e]
  by_cases h : q ∈ R
  · rw [outAt_mem (by simp [h]), outAt_mem h, setAt, ite_eq_right e]
  have h' : q ∉ R ++ [p] := by simp [h, e]
  by_cases hp : C.P.placeParent q < q
  · rw [outAt_child h hp, outAt_child h' hp, ih _ hp]
  · rw [outAt_top h hp, outAt_top h' hp]

theorem L_big (hP : ParamsOK C.P) : 4 ≤ C.P.L := by have := Params.L_ge hP; have := hP.tau_ge; omega

theorem parent_lt (hP : ParamsOK C.P) {q : Nat} (h : q ≠ 0) : C.P.placeParent q < q := by
  have := L_big hP; unfold Params.placeParent; split <;> omega

theorem outAt_root (hP : ParamsOK C.P) {R} (h0 : 0 ∈ R) (r r' f) : C.outAt iv uh r R f = C.outAt iv uh r' R f := by
  funext q
  induction q using Nat.strongRecOn with | _ q ih =>
  by_cases h : q ∈ R
  · rw [outAt_mem h, outAt_mem h]
  have hp := parent_lt hP (q := q) (by grind)
  rw [outAt_child h hp, outAt_child h hp, ih _ hp]

variable (iv uh) in
noncomputable def hyb (R : List Nat) (g : C.LeafData → Rat) : Rat :=
  avg fun r => avgF fun f => g (C.leafData (C.outAt iv uh r R f))

variable (iv uh) in
noncomputable def mid (R : List Nat) (p : Nat) (g : C.LeafData → Rat) (o : C.KeyOut) : Rat :=
  avg fun r => avgF fun f => g (C.leafData (C.outAt iv uh r R (setAt f p o)))

/-- Add `e` to the key at place `p`, inside the expansion of its parent. -/
def bump (p : Nat) (e : C.Key) (q : Nat) (o : C.KeyOut) : C.KeyOut :=
  if q ≠ C.P.placeParent p then o else
  if p < 2 * C.P.L - 1 ∧ p % 2 = 0 then (o.1, o.2.1 ^^^ e.setWidth _, o.2.2) else (o.1 ^^^ e, o.2)

theorem bump_ne {p e q} (h : q ≠ C.P.placeParent p) (o : C.KeyOut) : bump p e q o = o := ite_eq_left h

theorem bump_bump (p e q) (o : C.KeyOut) : bump p e q (bump p e q o) = o := by
  unfold bump; split
  · rfl
  · split <;> simp only [bv_xor_cancel_right]

theorem bump_side (p e q) (o : C.KeyOut) : (bump p e q o).2.2 = o.2.2 := by
  unfold bump; repeat' split
  all_goals rfl

theorem keyFrom_bump (p e) (o : C.KeyOut) : C.keyFrom p (bump p e (C.P.placeParent p) o) = C.keyFrom p o ^^^ e := by
  rw [bump, ite_eq_right (by simp)]; unfold keyFrom; split
  · rw [setWidth_xor', BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  · rfl

theorem keyFrom_bump_ne {p q} (hp : p ≠ 0) (hq : q ≠ 0) (h : q ≠ p) (e) (o : C.KeyOut) :
    C.keyFrom q (bump p e (C.P.placeParent q) o) = C.keyFrom q o := by
  unfold bump; split
  · rfl
  rename_i h1
  have : (q < 2 * C.P.L - 1 ∧ q % 2 = 0) ↔ ¬ (p < 2 * C.P.L - 1 ∧ p % 2 = 0) := by
    unfold Params.placeParent at h1; split at h1 <;> split at h1 <;> omega
  unfold keyFrom
  by_cases c : p < 2 * C.P.L - 1 ∧ p % 2 = 0
  · rw [ite_eq_left c, ite_eq_right (fun x => this.1 x c), ite_eq_right (fun x => this.1 x c)]
  · rw [ite_eq_right c, ite_eq_left (this.2 c), ite_eq_left (this.2 c)]

theorem leafData_bump {p} (h0 : p ≠ 0) (hem : 2 * C.P.L - 1 ≤ p → C.P.em = false) (e) (out : Nat → C.KeyOut) :
    C.leafData (fun q => bump p e q (out q)) = C.leafData out := by
  simp only [leafData, bump_side]
  congr 1
  refine range_map_congr fun i _ => range_map_congr fun j _ => ?_
  by_cases h : C.P.pos i j = C.P.placeParent p
  · have hp : 2 * C.P.L - 1 ≤ p := by
      have := Params.pos_ge C.P i j
      unfold Params.placeParent at h; split at h <;> omega
    rw [bump, ite_eq_right (c := _ ≠ _) (by simpa using h), ite_eq_right (c := _ ∧ _) (by omega)]
    simp [hem hp]
  · rw [bump_ne h]

/-- The key at the next place is uniform, and is used only through its expansion. -/
theorem hyb_real (hP : ParamsOK C.P) {R p} (h : Next C.P R p) (g : C.LeafData → Rat) :
    hyb iv uh R g = avg fun κ => mid iv uh (R ++ [p]) p g (C.expandKey iv uh p κ) := by
  obtain ⟨hlt, hR, hpar, hem, -⟩ := h
  unfold hyb mid
  by_cases h0 : p = 0
  · refine avg_congr fun κ => ?_
    simp only [fun r => outAt_root (iv := iv) (uh := uh) hP (R := R ++ [p]) (by simp [h0]) r κ, avg_const]
    congr 1; funext f
    rw [← outAt_top (f := f) hR (by omega), outAt_extend]
  have hp := parent_lt hP h0
  have hm := hpar.resolve_left h0
  rw [avg_comm]
  refine avg_congr fun r => ?_
  let Φ (f : Nat → C.KeyOut) (κ : C.Key) := g (C.leafData (C.outAt iv uh r (R ++ [p]) (setAt f p (C.expandKey iv uh p κ))))
  have h1 (f) : g (C.leafData (C.outAt iv uh r R f)) = Φ f (C.keyFrom p (f (C.P.placeParent p))) := by
    rw [← outAt_extend r R f p, outAt_child hR hp, outAt_mem hm]
  have h2 (e) (f : Nat → C.KeyOut) (κ) : Φ (fun q => bump p e q (f q)) κ = Φ f κ := by
    have this (o) : setAt (fun q => bump p e q (f q)) p o = fun q => bump p e q (setAt f p o q) := by
      funext q; unfold setAt; split
      · rw [bump_ne (by omega)]
      · rfl
    simp only [Φ]
    rw [this, outAt_map (bump p e) (fun q o hq => bump_ne (by grind) o)
      (fun q o hq hl => keyFrom_bump_ne h0 (by omega) (by grind) e o), leafData_bump h0 hem]
  have h3 (e : C.Key) : avgF (fun f => Φ f (C.keyFrom p (f (C.P.placeParent p)))) =
      avgF fun f => Φ f (C.keyFrom p (f (C.P.placeParent p)) ^^^ e) := by
    rw [← avgF_map (bump p e) (bump_bump p e) (fun q o hq => bump_ne (by omega) o)]
    simp only [h2, keyFrom_bump]
  simp only [h1]
  rw [← avg_const (α := C.Key) (avgF _), avg_congr h3]
  unfold avgF
  rw [avg_comm, avg_comm (α := C.Key)]
  exact avg_congr fun f => Reg.xor_left _ (Φ _)

theorem avg_keyOut (p : Nat) (G : C.KeyOut → Rat) : avg (fun s => avg fun t => G (C.keyOut uh p s t)) = avg G := by
  refine (si_halves C.P.lam (3 * C.P.lam) (by omega) fun x y =>
    avg fun t => G (x, if C.P.em ∨ p < C.P.L - 1 then y else C.leafHash uh x y, t)).trans ?_
  rw [avg_prod]
  refine avg_congr fun x => ?_
  rw [avg_prod]
  split
  · rfl
  · exact Reg.xor_left _ fun y => avg fun t => G (x, y, t)

theorem hyb_ideal {p} (hp : p < 3 * C.P.L) (R) (g : C.LeafData → Rat) : avg (mid iv uh R p g) = hyb iv uh R g := by
  unfold mid hyb
  rw [avg_comm]
  exact avg_congr fun r => avgF_set hp fun f => g (C.leafData (C.outAt iv uh r R f))

/-! ## With nothing replaced, this is the real tree -/

theorem prg_bit (k : C.Key) (t m i) : (C.prg k iv t m).getLsbD i =
    (decide (i < m) && (C.E k (ivAdd iv t (i / 128))).getLsbD (i % 128)) := by
  by_cases h : i < m
  · rw [prg, suf_getLsbD_joinBlocks _ _ h]; simp [h]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [h]

theorem group_pos (hP : ParamsOK C.P) {i j} (hi : i < C.P.tau) (hj : j < C.P.N i) :
    C.P.placeGroup (C.P.pos i j) = i ∧ C.P.placeGroup (C.P.pos i j + C.P.L) = i := by
  have h1 := Params.pos_lt hP hi hj
  have h2 := Params.pos_ge C.P i j
  have h3 : ¬ C.P.pos i j + C.P.L < 2 * C.P.L - 1 := by omega
  simp only [Params.placeGroup, h1, h3, ite_true, ite_false, Nat.add_sub_cancel, and_self]
  by_cases h : j < 2 ^ (C.P.k - 1)
  · have e : C.P.pos i j - (C.P.L - 1) = C.P.tau * j + i := by rw [Params.pos, ite_eq_left h]; omega
    have := Nat.mul_le_mul_left C.P.tau h
    rw [Nat.mul_succ] at this
    rw [e, ite_eq_left (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  · have e : C.P.pos i j - (C.P.L - 1) = C.P.tau * 2 ^ (C.P.k - 1) + (C.P.tau1 * (j % 2 ^ (C.P.k - 1)) + i) := by
      rw [Params.pos, ite_eq_right h]; omega
    have : i < C.P.tau1 := by
      unfold Params.N Params.d at hj; split at hj <;> omega
    rw [e, ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt this]

theorem outAt_nil (hP : ParamsOK C.P) (r f) {q} (hq : q < 2 * C.P.L - 1) :
    C.outAt iv uh r [] f q = C.expandKey iv uh q ((C.fullKeys iv r).getD q 0) := by
  induction q using Nat.strongRecOn with | _ q ih =>
  by_cases h0 : q = 0
  · rw [outAt_top (by simp) (by omega), h0, fullKeys_zero hP]
  have hp := parent_lt hP h0
  rw [outAt_child (by simp) hp, ih _ hp (by omega), fullKeys_child iv r (β := q) (by omega) hq]
  congr 1
  have hl : (q - 1) / 2 < C.P.L - 1 := by omega
  simp only [Params.placeParent, hq, ite_true, keyFrom, expandKey, keyOut, Params.mainTweak, hl, or_true, true_and, childKey]
  generalize (C.fullKeys iv r).getD _ 0 = κ
  by_cases e : q % 2 = 0
  · rw [ite_eq_left e, ite_eq_right (by omega)]
    refine bv_ext fun i hi => ?_
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', prg_bit]
    simp (disch := omega) only [decide_eq_true, Bool.true_and]
  · rw [ite_eq_right e, ite_eq_left (by omega)]
    refine bv_ext fun i hi => ?_
    simp only [BitVec.getLsbD_extractLsb', prg_bit]
    simp (disch := omega) only [decide_eq_true, Bool.true_and]

theorem leafData_nil (hP : ParamsOK C.P) (hM : OK C.P) (r f) : C.leafData (C.outAt iv uh r [] f) =
    ((C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)), C.streams iv (C.leaves uh iv (C.fullKeys iv r)),
      C.prg r iv (2 ^ 31 - 1) _) := by
  have hL := L_big hP
  rw [leaves_coms_eq, streams_leaves, leafData]
  refine Prod.ext (range_map_congr fun i hi => range_map_congr fun j hj => ?_)
    (Prod.ext (range_map_congr fun i hi => range_map_congr fun j hj => ?_) ?_)
  · have h2 := Nat.not_lt.2 (Params.pos_ge C.P i j)
    simp only [outAt_nil hP r f (Params.pos_lt hP hi hj), expandKey, keyOut, Params.mainTweak, h2, ite_false, or_false,
      (group_pos hP hi hj).1, leafAt, leafCommit]
    split
    · rename_i hem
      have : C.P.ncom = 2 * C.P.lam := by simp [Params.ncom, hem]
      refine bv_ext fun b hb => ?_
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', prg_bit, Nat.zero_add]
      split
      · simp (disch := omega) only [decide_eq_true, Bool.true_and]
      · simp (disch := omega) only [decide_eq_true, Bool.true_and, Nat.add_sub_cancel']
    · rfl
  · have h2 := Nat.not_lt.2 (Params.pos_ge C.P i j)
    have h1 := outAt_nil (iv := iv) (uh := uh) hP r f (Params.pos_lt hP hi hj)
    simp only [Params.streamPlace, leafAt, leafCommit]
    split
    · simp only [h1, expandKey, keyOut, Params.sideTweak, h2, ite_false, (group_pos hP hi hj).1, stream]
    · have h3 : ¬ C.P.pos i j + C.P.L < 2 * C.P.L - 1 := by omega
      have h4 : ¬ C.P.pos i j + C.P.L < C.P.L - 1 := by omega
      rw [outAt_child (by simp) (parent_lt hP (by omega))]
      simp only [Params.placeParent, h3, h4, h1, expandKey, keyOut, Params.sideTweak, Params.mainTweak, h2, ite_false,
        group_pos hP hi hj, stream, keyFrom, false_and, Nat.add_sub_cancel]
  · have h : 0 < C.P.L - 1 := by omega
    have : 10 * C.P.w ≤ C.P.lhat := by have := hM.grind; have := hP.ell_ge; unfold Params.lhat; omega
    rw [outAt_top (p := 0) (by simp) (by omega)]
    refine bv_ext fun b hb => ?_
    simp only [expandKey, keyOut, Params.sideTweak, h, ite_true, BitVec.getLsbD_setWidth, prg_bit]
    simp (disch := omega) only [decide_eq_true, Bool.true_and]

end Faest.Quantum.Marked
