import NistP.Cores.P521AdxBase.Gather
import NistP.Cores.P521AdxBase.CasesSound
import NistP.Word.LanesSound
import NistP.Word.TableCheckSound
import NistP.Scalar.RecodeWordsThm
import NistP.Formulas.Repr
import NistP.Spec.P521
/-! # Soundness of `digitsOk` and `looksOk` -/
namespace NistP.Cores.P521Comb
open Isa NistP.Word NistP.Sched NistP.Link

theorem sat_append {F : Calls} {σ : Nat → W} : ∀ {a b : List Stmt} {i : Nat}, Sat F σ i (a ++ b) →
    Sat F σ i a ∧ Sat F σ (i + bodyWidth a) b
  | [], _, _, h => ⟨trivial, h⟩
  | s :: r, b, i, h => by
    obtain ⟨h1, h2⟩ := sat_append (a := r) h.2
    exact ⟨⟨h.1, h1⟩, by rwa [bodyWidth, ← Nat.add_assoc]⟩

theorem sat_slices {F : Calls} {σ : Nat → W} (f : Fn) : ∀ {l : List Bits} {i : Nat}, Sat F σ i (sliceStmts f l) →
    (List.range' i l.length).map σ = l.map fun b => catEval σ [⟨f.outs.getD b.i (.c 0), b.lo, b.len⟩]
  | [], _, _ => rfl
  | b :: r, i, h => by
    have := sat_slices f (l := r) h.2
    simp only [List.length_cons, List.range'_succ, List.map_cons]
    rw [← this]; exact congrArg (· :: _) h.1

theorem slices_eval (F : Calls) {f : Fn} {l : List Bits} (hf : f.wf = true) (h : (slices f l).wf = true) (x : List W) :
    (slices f l).eval F x = l.map fun b => catEval ((f.eval F x).getD · 0) [b.slice] := by
  have hw : wfBody f.nIn (f.body ++ sliceStmts f l) = true := by
    simp only [Fn.wf, Bool.and_eq_true] at h; exact h.1
  have hs := (slices f l).nodes_sat F x hw
  obtain ⟨h1, h2⟩ := sat_append hs
  have e := f.eval_of_sat hf h1
  have e2 : f.eval F ((List.range f.nIn).map ((slices f l).nodes F.fn x)) = f.eval F x := by
    have : (List.range f.nIn).map (((List.range f.nIn).map ((slices f l).nodes F.fn x)).getD · 0) =
        (List.range f.nIn).map (x.getD · 0) := by
      apply List.map_congr_left
      intro i hi
      have hi : i < f.nIn := by simpa using hi
      rw [← (slices f l).nodes_in F x i hi]; simp [List.getD, hi]
    generalize (List.range f.nIn).map ((slices f l).nodes F.fn x) = y at this
    simp only [Fn.eval, Fn.nodes, this]
  rw [← e2, e]
  have := sat_slices f h2
  simp only [Fn.eval, slices, List.map_map] at this ⊢
  refine this.trans (List.map_congr_left fun b _ => ?_)
  simp only [catEval, catNat, Bits.slice, Atom.eval, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases f.outs[b.i]? <;> rfl

/-- The words hold the string of signs `x` from bit 1 on. -/
def Signs (x : Nat) (y : List W) : Prop := ∀ p, x.testBit p = (y.getD ((p + 1) / 64) 0).toNat.testBit ((p + 1) % 64)

theorem signs_of_val {x : Nat} {y : List W} (h : x = wordsVal y >>> 1) : Signs x y := fun p => by
  rw [h, Nat.testBit_shiftRight, testBit_wordsVal, Nat.add_comm 1]; rfl

/-- The teeth as a number. -/
def teeth (x : Nat) : List Sel → Nat
  | [] => 0
  | b :: r => (if b.eval x then 1 else 0) + 2 * teeth x r

theorem cat_teeth {x y} (h : Signs x y) : ∀ {l : List Sel}, l.all isBit = true →
    catNat (y.getD · 0) ((l.map selBits).map (·.slice)) = teeth x l
  | [], _ => rfl
  | b :: r, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    cases b <;> simp only [isBit, Bool.false_eq_true, false_and] at hl
    rename_i p
    rw [List.map_cons, List.map_cons, catNat, cat_teeth h hl.2]
    simp only [teeth, selBits, Bits.slice, Atom.eval, Sel.eval, h p, pow_one]
    congr 1
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    split <;> simp_all

theorem teeth_lt (x : Nat) : ∀ l : List Sel, teeth x l < 2 ^ l.length
  | [] => by simp [teeth]
  | b :: r => by have := teeth_lt x r; simp only [teeth, List.length_cons, pow_succ]; split <;> omega

theorem teeth_append (x : Nat) (t : Sel) : ∀ l : List Sel,
    teeth x (l ++ [t]) = teeth x l + 2 ^ l.length * (if t.eval x then 1 else 0)
  | [] => by simp [teeth]
  | b :: r => by simp only [List.cons_append, teeth, teeth_append x t r, List.length_cons, pow_succ]; ring

theorem index_teeth (x : Nat) (s : Bool) : ∀ l : List Sel,
    Sched.index x s l = if s then teeth x l else 2 ^ l.length - 1 - teeth x l
  | [] => by simp [Sched.index, teeth]
  | b :: r => by
    have := index_teeth x s r
    have := teeth_lt x r
    simp only [Sched.index, teeth, List.length_cons, pow_succ]
    cases s <;> cases b.eval x <;> simp_all <;> omega

/-- The digits in `z` hold the teeth of the table lookups. -/
def Teeth (x : Nat) (z : List W) (looks : List Look) (ds : List Digit) : Prop :=
  ∀ e l, looks[e]? = some l → catNat (z.getD · 0) ((ds.getD e default).at'.map (·.slice)) = teeth x (l.low ++ [l.top])

theorem digitsOk_sound (F : Calls) {f looks ds x y} (h : digitsOk f looks ds = true) (hx : Signs x y) :
    Teeth x (f.eval F y) looks ds := by
  intro e l he
  simp only [digitsOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i g hg
  have := List.all_eq_true.1 h (l, e) (List.mem_zipIdx_iff_getElem?.2 he)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  have c := Lanes.constLanes_sound hg this.2 F y
  rw [cat_teeth hx this.1.1, slices_eval F h1 h2] at c
  have hlt : e < ds.length := h3 ▸ (List.getElem?_eq_some_iff.1 he).1
  have h4 := List.all_eq_true.1 h4 ds[e] (List.getElem_mem hlt)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 h4.1
  have c' : catEval ((f.eval F y).getD · 0) [b.slice] = BitVec.ofNat 64 (teeth x (l.low ++ [l.top])) := by
    simpa [List.getD_eq_getElem?_getD, hlt, hb] using c
  have p1 := catNat_lt ((f.eval F y).getD · 0) ds[e].at'
  have p2 : 2 ^ bitsLen ds[e].at' ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  have p3 := teeth_lt x (l.low ++ [l.top])
  have p4 : 2 ^ (l.low ++ [l.top]).length ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by simp; omega)
  have e1 := congrArg BitVec.toNat c'
  rw [hb] at p1 p2
  rw [List.map_singleton] at p1
  rw [List.getD_eq_getElem?_getD (l := ds), List.getElem?_eq_getElem hlt, Option.getD_some, hb, List.map_singleton]
  rwa [catEval, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := catNat _ _) (Nat.lt_of_lt_of_le p1 p2),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le p3 p4)] at e1

theorem directOk_sound (F : Calls) {f looks ds x y} (h : directOk f looks ds = true) (hx : Signs x y) (hy : y.length = 9) :
    Teeth x (f.eval F y) looks ds := by
  intro e l he
  simp only [directOk, Bool.and_eq_true, beq_iff_eq] at h
  have := List.all_eq_true.1 h.2 (l, e) (List.mem_zipIdx_iff_getElem?.2 he)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  have e : f.eval F y = y := by
    rw [h.1]
    match y, hy with
    | [_, _, _, _, _, _, _, _, _], _ => rfl
  rw [e, this.2, cat_teeth hx this.1]

theorem catNat_append_mod (σ : Nat → W) (b : List Bits) : ∀ a : List Bits,
    catNat σ ((a ++ b).map (·.slice)) % 2 ^ bitsLen a = catNat σ (a.map (·.slice))
  | [] => by simp [bitsLen, catNat, Nat.mod_one]
  | s :: r => by
    have h : ((σ s.i).toNat >>> s.lo) % 2 ^ s.len < 2 ^ s.len := Nat.mod_lt _ (Nat.two_pow_pos _)
    have := catNat_append_mod σ b r
    simp only [List.cons_append, List.map_cons, catNat, bitsLen, Bits.slice, Atom.eval, Nat.pow_add] at this ⊢
    rw [Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt h, Nat.zero_add, this]

theorem looksOk_sound (F : Calls) {f tables L looks ds m} (h : ∀ r, r < m → looksOk f tables L looks ds m r = true) (hm : 0 < m)
    (hL : areCombs P521.toParams {} (P521.gx, P521.gy) tables L = true) {x : Nat} {z : List W} {e l}
    (he : looks[e]? = some l) (hd : Teeth x z looks ds) :
    let ws := (List.range' (18 * e) 18).map ((f.eval F z).getD · 0)
    canon (ws.take 9) = true ∧ canon (ws.drop 9) = true ∧
      Rep.aff (l.val x [P521.G]) ((val58 (ws.take 9) : ℤ) : P521.F) ((val58 (ws.drop 9) : ℤ) : P521.F) := by
  have h := h _ (Nat.mod_lt e hm)
  unfold looksOk at h
  split at h
  case h_2 => cases h
  rename_i g hg
  have := List.all_eq_true.1 h (l, e) (List.mem_zipIdx_iff_getElem?.2 he)
  simp only [bne_self_eq_false, Bool.false_or, lookOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨ht, hb⟩, hn⟩, hlen⟩, hc⟩ := this
  have c := Lanes.constLanes_sound hg hc F z
  intro ws
  change isEntry _ _ _ ws = true at c
  generalize hv : catNat _ _ = v at c
  have hT := teeth_lt x (l.low ++ [l.top])
  have hlow := teeth_lt x l.low
  have hv2 : v % 2 ^ (l.low.length + 1) = teeth x (l.low ++ [l.top]) := by
    rw [← hv, ← hlen, catNat_append_mod, hd e l he]
  rw [teeth_append] at hv2
  have hs : v.testBit l.low.length = l.top.eval x := by
    have : v.testBit l.low.length = (v % 2 ^ (l.low.length + 1)).testBit l.low.length := by simp [Nat.testBit_mod_two_pow]
    rw [this, hv2, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlow]
    cases l.top.eval x <;> simp
  have hm2 : v % 2 ^ l.low.length = teeth x l.low := by
    rw [← Nat.mod_mod_of_dvd v (pow_dvd_pow 2 (Nat.le_succ l.low.length)), hv2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  simp only [isEntry, hs, hm2, ← index_teeth, Bool.and_eq_true, beq_iff_eq] at c
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
  refine ⟨c1, c2, ?_⟩
  obtain ⟨t1, t2⟩ := areCombs_sound (C := P521) P521.G_isAff hL _ ht
  have hT' : tables.getD (tables.idxOf l.tbl) default = l.tbl := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; simp
  rw [hT'] at t1 t2
  have hi : Sched.index x (l.top.eval x) l.low < (L.getD (tables.idxOf l.tbl) []).length := by
    rw [t1, ← hn, index_teeth]; split <;> omega
  have a := t2 _ _ (List.getElem?_eq_getElem hi)
  rw [List.getD_eq_getElem?_getD (l := L.getD _ []), List.getElem?_eq_getElem hi, Option.getD_some] at c3 c4
  simp only [Scale.x, Scale.y, Int.cast_one, one_mul, Int.cast_zero, add_zero] at a
  simp only [Look.val, hb, Lin.eval, List.getD_cons_zero, one_smul, add_zero, c3, c4]
  split
  · exact ⟨_, _, a, rfl, rfl⟩
  · refine ⟨_, _, a.neg, rfl, ?_⟩
    have : ((2 ^ 521 - 1 : ℤ) : P521.F) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by decide +kernel)
    rw [Int.cast_sub, this, zero_sub]

end NistP.Cores.P521Comb
