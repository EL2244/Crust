import NistP.Small.Words.Halves
import NistP.Small.Check.Split
/-! # The elements of the field avx2 (c/avx2.c) -/
namespace NistP.Small.Avx2
variable [rt : Routines]
open Isa NistP.Arith NistP.SmallBase.Trace NistP.Cert.Inv NistP.Word Isa.Word

/-- Word j has limb j in its low and limb j + planes in its high half.  Limb i begins at bit at' i, and lies within ±most i;
in class 0 (products, sums and entries of tables) it is at least −low. -/
structure Layout where
  planes : ℕ
  at' : ℕ → ℕ
  most : ℕ → ℤ
  low : ℤ
  fine : 0 < planes ∧ 0 ≤ low ∧ low < 2 ^ 31 ∧ ∀ i, low ≤ most i

def layout384 : Layout := ⟨8, (24 * ·), fun _ => 2 ^ 24 + 2 ^ 18, 2 ^ 10, by decide, by decide, by decide, fun _ => by decide⟩
def layout521 : Layout := ⟨9, (29 * ·), fun _ => 2 ^ 28 + 2 ^ 8, 2 ^ 28 + 2 ^ 8, by decide, by decide, by decide, fun _ => by decide⟩

def part (planes i : ℕ) : Lanes.Part := if i < planes then .lo else .hi

variable (Y : Layout) {p : ℕ}

def least (c i : ℕ) : ℤ := if c = 0 then -Y.low else -Y.most i
def limb (l : List W) (i : ℕ) : ℤ := ((part Y.planes i).get (l.getD (i % Y.planes) 0)).toInt
def Fits (c : ℕ) (l : List W) : Prop := l.length = Y.planes ∧ ∀ i < 2 * Y.planes, least Y c i ≤ limb Y l i ∧ limb Y l i ≤ Y.most i
def value (l : List W) : ℤ := ((List.range (2 * Y.planes)).map fun i => 2 ^ Y.at' i * limb Y l i).sum
def Plain (c : ℕ) (l : List W) (v : ZMod p) : Prop := Fits Y c l ∧ (value Y l : ZMod p) = v
/-- Entry i of half a table. -/
def entry (t : List W) (i : ℕ) : List W := (List.range Y.planes).map fun j =>
  .ofNat 64 ((t.getD (splitAt i j Y.planes) 0).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32 + 2 ^ 32 * ((t.getD (splitAt i j Y.planes + 2) 0).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32))

/-- Class 200, which occurs inside products only, holds what diagonals makes of an element. -/
def formatOf (p : ℕ) (diagonals : List W → List W) : Format p where
  le := splitLe
  rep c l v := if c = 200 then ∃ b, Plain Y 1 b v ∧ l = diagonals b else Plain Y c l v
  is k l t := t.length ≤ k ∧ ∀ i < t.length, Plain (p := p) Y 0 (entry Y l i) (t.getD i 0 : ℕ)
  rep_mono {c d l v} h r := by
    simp only [splitLe, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with rfl | ⟨⟨a, b⟩, e⟩
    · exact r
    · rw [if_neg a] at r
      rw [if_neg b]
      refine ⟨⟨r.1.1, fun i hi => ⟨le_trans ?_ (r.1.2 i hi).1, (r.1.2 i hi).2⟩⟩, r.2⟩
      have := Y.fine.2.2.2 i
      simp only [least, e, if_false]; split <;> omega

/-- Part of the statements. -/
abbrev format384 : Format params384.p := formatOf layout384 _ id
abbrev format521 (diagonals : List W → List W) : Format params521.p := formatOf layout521 _ diagonals

/-- Six words -/
def six : Layout := ⟨6, fun _ => 0, fun _ => 0, 0, by decide, by decide, by decide, fun _ => le_rfl⟩
/-- The elements of c/p384.c, with the tables of table_x there.  Part of the statements. -/
def _root_.NistP.Small.formatMulx384 : Format params384.p :=
  { Small.format384 with is k l t := t.length ≤ k ∧ ∀ i < t.length, Small.format384.rep 0 (entry six l i) (t.getD i 0 : ℕ) }

/-! ## From the checker of lanes -/

def parts (k : ℕ) : List (ℕ × Lanes.Part) := (List.range (2 * Y.planes * k)).map fun n =>
  (Y.planes * (n / (2 * Y.planes)) + n % (2 * Y.planes) % Y.planes, part Y.planes (n % (2 * Y.planes)))
def side (cs : List ℕ) : Side :=
  ⟨(List.range (2 * Y.planes * cs.length)).map fun n => (n, ⟨least Y (cs.getD (n / (2 * Y.planes)) 0) (n % (2 * Y.planes)), Y.most (n % (2 * Y.planes))⟩), [],
    (List.range cs.length).map fun j => (List.range (2 * Y.planes)).map fun i => (2 * Y.planes * j + i, 2 ^ Y.at' i), [], []⟩
def good (cs : List ℕ) : Bool := signedOk (side Y cs).words && (side Y cs).elems.all (allRanged (side Y cs).words)

variable {Y}
local notation "n" => Layout.planes Y

omit rt in
theorem place {m k j i : ℕ} (hj : j < k) (hi : i < m) : m * j + i < m * k ∧ (m * j + i) / m = j ∧ (m * j + i) % m = i :=
  ⟨by nlinarith, by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]⟩

omit rt in
theorem sAt_parts {k j i : ℕ} (hj : j < k) (hi : i < 2 * n) (x : List W) : sAt (Lanes.pick (parts Y k) x) (2 * n * j + i) = limb Y (words x (List.range' (n * j) n)) i := by
  obtain ⟨a, b, c⟩ := place hj hi
  have e : (words x (List.range' (n * j) n)).getD (i % n) 0 = x.getD (n * j + i % n) 0 := by simp [words, Nat.mod_lt i Y.fine.1]
  rw [limb, e]
  simp only [sAt, Lanes.pick, parts, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a, Option.map_some, Option.getD_some, Function.comp, b, c]

omit rt in
theorem side_iff {cs : List ℕ} (ok : good Y cs) (x : List W) :
    ((side Y cs).InRange (Lanes.pick (parts Y cs.length) x) ↔ ∀ j < cs.length, Fits Y (cs.getD j 0) (words x (List.range' (n * j) n))) ∧
      ((side Y cs).InRange (Lanes.pick (parts Y cs.length) x) →
        (side Y cs).vals (Lanes.pick (parts Y cs.length) x) = (List.range cs.length).map fun j => value Y (words x (List.range' (n * j) n))) := by
  simp only [good, Bool.and_eq_true] at ok
  generalize hy : Lanes.pick (parts Y cs.length) x = y
  have w : (side Y cs).InRange y ↔ Cert.Inv.Within (side Y cs).words y := by
    rw [← within_iff ok.1]; simp [Side.InRange, side]
  refine ⟨w.trans ⟨fun h j hj => ⟨by simp [words], fun i hi => ?_⟩, fun h e he => ?_⟩, fun h => ?_⟩
  · have := h _ (List.mem_map.2 ⟨2 * n * j + i, List.mem_range.2 (place hj hi).1, rfl⟩)
    simp only [(place hj hi).2] at this
    rwa [← hy, sAt_parts hj hi] at this
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
    have a : m / (2 * n) < cs.length := Nat.div_lt_of_lt_mul (List.mem_range.1 hm)
    have b : m % (2 * n) < 2 * n := Nat.mod_lt _ (by have := Y.fine.1; omega)
    have := (h _ a).2 _ b
    rwa [← sAt_parts a b, hy, Nat.div_add_mod] at this
  · simp only [Side.vals, val_eq, int_eq ok.1 (w.1 h)]
    rw [List.map_congr_left fun e he => valWith_signed y (List.all_eq_true.1 ok.2 e he)]
    simp only [side, List.map_map, Function.comp_def, valWith_map, value]
    exact List.map_congr_left fun j hj => congrArg _ (List.map_congr_left fun i hi => by rw [← hy, sAt_parts (List.mem_range.1 hj) (List.mem_range.1 hi)])

variable {D : Ideal} {f dg : List W → List W} {x : List W}
local notation "y" => List.map (fun i => List.getD (f x) i 0) (List.range n)

omit rt in
theorem plain_out {c v z} (ok : good Y [c]) (h : (side Y [c]).InRange (Lanes.pick (parts Y 1) (f x)) ∧ (side Y [c]).res p (Lanes.pick (parts Y 1) (f x)) = v) (e : v = [z]) :
    Plain Y c (words y (List.range n)) z := by
  obtain ⟨a, b⟩ := side_iff ok (f x)
  have w : words y (List.range n) = words (f x) (List.range' (n * 0) n) := by
    rw [Nat.mul_zero, ← List.range_eq_range']; exact words_range fun i hi => List.mem_range.1 hi
  rw [w]
  refine ⟨a.1 h.1 0 (by simp), ?_⟩
  have := h.2
  rw [Side.res, show parts Y 1 = parts Y [c].length from rfl, b h.1, e] at this
  exact List.head_eq_of_cons_eq this

omit rt in
theorem plain_in {cs : List ℕ} (ok : good Y cs) {vs : List (ZMod p)} (l : vs.length = cs.length)
    (h : ∀ j < cs.length, Plain Y (cs.getD j 0) (words x (List.range' (n * j) n)) (vs.getD j 0)) :
    (side Y cs).InRange (Lanes.pick (parts Y cs.length) x) ∧ (side Y cs).res p (Lanes.pick (parts Y cs.length) x) = vs := by
  obtain ⟨a, b⟩ := side_iff ok x
  have r := a.2 fun j hj => (h j hj).1
  refine ⟨r, ?_⟩
  rw [Side.res, b r]
  exact List.ext_getElem (by simp [l]) fun j s t => by
    have := (h j (l ▸ t)).2
    simpa [t] using this

variable (Y) in
def lane (cs : List ℕ) (c : ℕ) (e : Expr) : Lane := { name := "", ins := cs.zipIdx.map fun a => .elem a.1 (List.range' (n * a.2) n), outs := [.elem c (List.range n) e] }

omit rt in
/-- Elements to an element. -/
theorem elems {cs c g} (ok : good Y cs) (ok' : good Y [c]) (ne : (c :: cs).all (· != 200)) (h : Lanes.Refines p (parts Y cs.length) (parts Y 1) (side Y cs) (side Y [c]) f g) {e : Expr}
    (hg : ∀ vs : List (ZMod p × List ℕ), vs.length = cs.length → ∀ r, g (vs.map (·.1)) = [e.value vs r]) :
    Lane.Holds (formatOf Y p dg) D x y (lane Y cs c e) := by
  simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at ne
  refine Lane.plain ?_
  rintro vs hv _ (_ | ⟨_, ⟨⟩⟩)
  have l : vs.length = cs.length := by simpa using hv.length_eq.symm
  obtain ⟨r, v⟩ := plain_in (x := x) ok (vs := vs.map (·.1)) (by simp [l]) fun j hj => by
    have := (List.Forall₂.get hv (i := j) (by simpa using hj) (l ▸ hj))
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, Arg.Holds, formatOf, ne.2 _ (List.getElem_mem _), if_false, zero_add] at this
    simpa [hj, l] using this.1
  simp only [Out.Holds, formatOf, ne.1, if_false]
  exact plain_out ok' (h x r) (by rw [v, hg vs l])

omit rt in
theorem zero {c} (ne : c ≠ 200) : (formatOf Y p dg).rep c (.replicate n 0) 0 := by
  have z (i) : limb Y (.replicate n 0) i = 0 := by
    rw [limb, show (List.replicate n (0 : W)).getD (i % n) 0 = 0 by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl, part]; split <;> decide
  simp only [formatOf, ne, if_false]
  refine ⟨⟨by simp, fun i _ => ?_⟩, by simp only [value, z, mul_zero]; simp⟩
  have := Y.fine.2.1; have := Y.fine.2.2.2 i
  rw [z, least]; split <;> omega

variable {C : Curve} {R : C.S} {I O : Side}

theorem set (ok : good Y [0]) (h : Lanes.Refines C.p (plain 9) (parts Y 1) I (side Y [0]) f id) (i : linkIn I [.number (List.range 9) C.p]) :
    Lane.Holds (formatOf Y C.p dg) (ideal C R) x y { name := "set", ins := [.data 0 (List.range' 0 9)], outs := [.elem 0 (List.range n) (.cast 0)] } := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have hv : _ = [number (words x (List.range 9))] := hv
  simp only [List.map, hv, ideal, asks] at pre
  have w : words (Lanes.pick (plain 9) x) (List.range 9) = words x (List.range 9) := by rw [pick_plain]; exact words_range fun i hi => List.mem_range.1 hi
  obtain ⟨r, v⟩ := in_range (x := Lanes.pick (plain 9) x) i (.cons (number_holds (w.symm ▸ pre)) .nil)
  have := plain_out (c := 0) (z := (number (words x (List.range 9)) : ℕ)) ok (h x r) (by rw [Side.res, v, w]; exact congrArg ([·]) (Int.cast_natCast _))
  show Plain Y 0 _ _
  simp only [Expr.value, List.map, hv, ideal, gives, List.getD_cons_zero, List.headD_cons]
  exact this

omit rt in
/-- Limbs are joined to a number below (k + 1)·p. -/
theorem sum {k} (ok : good Y [1]) (h : Lanes.Refines p (parts Y 1) (plain 9) (side Y [1]) O f id) (o : linkOut O 9 1 [.result (List.range 9) (some ((k + 1) * p))]) (l : (f x).length = 9) (u)
    (hv : (formatOf Y p dg).rep 1 (words x (List.range' 0 n)) u) : number (f x) < (k + 1) * p ∧ (number (f x) : ZMod p) = u := by
  obtain ⟨r, b⟩ := plain_in (x := x) (cs := [1]) ok (vs := [u]) rfl fun j hj => by match j, hj with | 0, _ => exact hv
  obtain ⟨r', e⟩ := h x r
  rw [pick_plain, Cert.Inv.range_map_getD l] at r' e
  obtain ⟨_, _ | ⟨t, _ | _⟩, v⟩ := out_range o r'
  rw [Cert.Inv.range_map_getD l] at t
  obtain ⟨t1, t2⟩ := result_holds t
  rw [show words (f x) (List.range 9) = f x from Cert.Inv.range_map_getD l] at t1
  subst t1
  rw [show parts Y 1 = parts Y [1].length from rfl, b] at e
  simp only [Side.res, v, id, List.map, one_mul, Int.cast_natCast, List.cons.injEq, and_true] at e
  exact ⟨t2 _ rfl, e⟩

/-! ## Table lookups -/

/-- Both halves negated. -/
def negated (w : W) : W := .ofNat 64 ((2 ^ 32 - w.toNat % 2 ^ 32) % 2 ^ 32 + 2 ^ 32 * ((2 ^ 32 - w.toNat / 2 ^ 32) % 2 ^ 32))

omit rt in
theorem part_negated (k i : ℕ) (w : W) (h : -2 ^ 31 < ((part k i).get w).toInt) : ((part k i).get (negated w)).toInt = -((part k i).get w).toInt := by
  have := w.isLt
  unfold part at *
  split at h <;> simp only [*, if_true, if_false, Lanes.Part.get, W.sval, negated, BitVec.toInt_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Int.bmod] at h ⊢ <;>
    omega

omit rt in
theorem plain_negated {l} {v : ZMod p} (h : Plain Y 0 l v) : Plain Y 1 (l.map negated) (-v) := by
  have e (i) (hi : i < 2 * n) : limb Y (l.map negated) i = -limb Y l i := by
    have := (h.1.2 i hi).1
    have lt : i % n < l.length := by rw [h.1.1]; exact Nat.mod_lt _ Y.fine.1
    simp only [limb, least, if_true] at this ⊢
    rw [show (l.map negated).getD (i % n) 0 = negated (l.getD (i % n) 0) by simp [lt], part_negated _ _ _ (by have := Y.fine.2.2.1; omega)]
  refine ⟨⟨by simp [h.1.1], fun i hi => ?_⟩, ?_⟩
  · have := h.1.2 i hi
    simp only [e i hi, least, if_true, one_ne_zero, if_false] at this ⊢
    have := Y.fine.2.2.2 i
    omega
  · rw [← h.2, value, value, List.map_congr_left fun i hi => by rw [e i (List.mem_range.1 hi), mul_neg]]
    generalize List.range (2 * n) = r
    induction r with
    | nil => simp
    | cons a r ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.cast_add, Int.cast_add, ih, Int.cast_neg, neg_add]

omit rt in
theorem sat_blocks {F : Calls} {σ w i} {b : ℕ → List Stmt} (hw : ∀ j, ((b j).map Stmt.width).sum = w) : ∀ {k}, Sat F σ i ((List.range k).flatMap b) → ∀ j < k, Sat F σ (i + w * j) (b j)
  | k + 1, h, j, hj => by
    have cut : ∀ {l r i}, Sat F σ i (l ++ r) → Sat F σ i l ∧ Sat F σ (i + (l.map Stmt.width).sum) r := fun {l r} => by
      induction l with
      | nil => exact fun h => ⟨trivial, h⟩
      | cons a l ih => exact fun h => ⟨⟨h.1, (ih h.2).1⟩, by simpa [Nat.add_assoc] using (ih h.2).2⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with lt | rfl
    · exact sat_blocks hw (cut h).1 j lt
    · have := (cut h).2
      rwa [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, List.map_congr_left (f := List.sum ∘ _) (g := fun _ => w) fun a _ => hw a, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.mul_comm] at this

omit rt in
theorem splitFn_eval {F : Calls} {s : Seek} {k d j : ℕ} (h : ∀ i ∈ s.table, i < k) (wf : wfBody k (s.splitFn n k d).body) (hw : splitAt (d / 2) j n + 2 < s.table.length) (hj : j < n) (x : List W) :
    ((s.splitFn n k d).eval F x).getD j 0 = let w := (entry Y (words x s.table) (d / 2)).getD j 0; if s.bias.isSome ∧ d % 2 = 1 then negated w else w := by
  have m (k') (hk : k' < s.table.length) : s.table.getD k' 0 < k := h _ (by simp [hk])
  have g (k) (hk : k < s.table.length) : (words x s.table).getD k 0 = x.getD (s.table.getD k 0) 0 := by simp [words, hk]
  have t := sat_blocks (w := (if s.bias.isSome ∧ d % 2 = 1 then 6 else 0) + 1) (fun j => by unfold Seek.splitBody; dsimp only; split <;> rfl) ((s.splitFn n k d).nodes_sat F x wf) j hj
  have i := (s.splitFn n k d).nodes_in F x
  rw [entry, getD_range hj, g _ hw, g (splitAt (d / 2) j n) (by omega), ← i (s.table.getD (splitAt (d / 2) j n + 2) 0) (m _ hw), ← i (s.table.getD (splitAt (d / 2) j n) 0) (m _ (by omega)), Fn.eval]
  generalize Fn.nodes _ _ _ = σ at t
  simp only [Seek.splitFn, List.map_map, Function.comp_def, getD_range hj, Isa.Atom.eval] at t ⊢
  generalize k + _ * j = m' at t ⊢
  unfold Seek.splitBody at t
  split <;> rename_i c <;> simp only [c, if_true, if_false, and_self, Sat, Stmt.Sat, Stmt.width, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, Isa.Atom.eval] at t ⊢
  · obtain ⟨t0, t1, t2, t3, t4, t5, t6, -⟩ := t
    rw [show BitVec.ofNat 64 _ = σ m' by rw [t0]; simp [catEval, catNat, Isa.Atom.eval, Nat.shiftRight_eq_div_pow], t6]
    simp only [catEval, catNat, Isa.Atom.eval, t5, t4, t3, t2, t1, Op.eval, negated, show (-1 : W) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.toNat_sub, BitVec.toNat_not,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have := (σ m').isLt
    refine congrArg (BitVec.ofNat 64) ?_
    rw [show (4294967295 : W).toNat = 4294967295 from rfl]
    omega
  · rw [t.1]; simp [catEval, catNat, Isa.Atom.eval, Nat.shiftRight_eq_div_pow]

/-- For a format whose tables are in halves -/
theorem look_in {X : Format C.p} {F : Calls} {f : Fn} {s : Seek} (is : ∀ k l t, X.is k l t → t.length ≤ k ∧ ∀ i < t.length, X.rep 0 (entry Y l i) (t.getD i 0 : ℕ))
    (neg : s.bias.isSome → ∀ l v, X.rep 0 l v → X.rep 1 (l.map negated) (-v) ∧ X.rep 1 l v) (h : s.splitOk n f = true) (x : List W) :
    Lane.Holds X (ideal C R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0)) (s.lane (splitScans n)) := by
  simp only [Seek.splitOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, ht⟩, ne⟩, four⟩, len⟩, wd⟩, hg⟩, h1⟩ := h
  split at h1
  case h_2 => cases h1
  rename_i g eg
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  rename' h1 => all
  refine Lane.named (by split <;> decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  rename_i t u
  have h2 : u.2 = [_] := h2
  rw [wd] at h2
  generalize hd : (x.getD s.digit 0).toNat / 2 ^ s.lo % 2 ^ 16 = d at h2
  have lt : d / 2 < t.2.length := by simp only [List.map, h2] at pre; split at pre <;> exact pre
  simp only [Arg.Holds, Format.has, ne.ne', if_false] at h1
  replace h1 := is _ _ _ h1
  have en := h1.2 _ lt
  have lt' := lt.trans_le h1.1
  have e : words ((List.range f.outs.length).map ((f.eval F x).getD · 0)) (List.range' s.out n) =
      if s.bias.isSome ∧ d % 2 = 1 then (entry Y (words x s.table) (d / 2)).map negated else entry Y (words x s.table) (d / 2) := by
    rw [words_range fun i hi => by simp at hi; omega]
    refine List.ext_getElem (by split <;> simp [words, entry]) fun j a b => ?_
    have hj : j < n := by simpa [words] using a
    have k := Bool.and_eq_true_iff.1 (allBelow_spec all.2 d (by omega))
    have s1 := congrArg (·.getD j 0) (sameBut_sound (F := F) k.2 all.1.1 rfl all.1.2 hg (by decide) hd)
    rw [flattenBytes_sound eg, pick_eval, splitFn_eval ht k.1 (by rw [len, splitAt]; have := (place (show d / 2 / 4 < s.size / 4 by omega) hj).1; have : n * s.size = 4 * (n * (s.size / 4)) := (by rw [← Nat.mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero four)]); rw [Nat.mul_comm _ n]; omega) hj] at s1
    have le : j < (entry Y (words x s.table) (d / 2)).length := by simpa [entry] using hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range', one_mul] at s1
    generalize entry Y _ _ = E at s1 le b ⊢
    simp only [words, List.getElem_map, List.getElem_range', one_mul]
    refine s1.trans ?_
    split <;> simp [le]
  haveI : NeZero C.p := ⟨C.p_prime.ne_zero⟩
  simp only [Out.Holds, splitScans, e, Expr.value, List.map, h2]
  cases hb : s.bias.isSome
  · exact en
  simp only [if_true, true_and, ideal, gives, List.getD_cons_zero, List.headD_cons]
  erw [ZMod.natCast_zmod_val]
  split
  · rw [neg_one_mul]; exact (neg hb _ _ en).1
  · rw [one_mul]; exact (neg hb _ _ en).2

theorem look {F : Calls} {f : Fn} {s : Seek} (h : s.splitOk n f = true) (x : List W) :
    Lane.Holds (formatOf Y C.p dg) (ideal C R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0)) (s.lane (splitScans n)) :=
  look_in (fun _ _ _ h => h) (fun _ _ _ r => ⟨plain_negated r, (formatOf Y C.p dg).rep_mono (c := 0) (c' := 1) rfl r⟩) h x

end NistP.Small.Avx2
