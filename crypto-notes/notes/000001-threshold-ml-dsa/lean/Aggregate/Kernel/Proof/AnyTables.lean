import Aggregate.Kernel.Proof.TablesPass
import Aggregate.Unregistered.Statement.Fidelity.Pinned
/-! # The test on tables, for unregistered keys

Tables 8 and 9 of the stack (section 6 of specs/aggregate-proof-system.md) hold two circuits. The data give the expressions of the signature circuit as numbers. The generic rows
of the block circuit are read from its constraints, bit by bit. Tables 10 to 12 have the shape of the form for registered keys,
and table 13 has twice the rows and columns. -/
open Aggregate.Circuit.Unregistered

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fidelity.Stack Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ

def sets (n : ℕ) (f : ℕ → ℕ → Con) : List (ℕ → Con) := (List.range n).map f

/-- The constraints of the AND words of the block circuit, word by word. -/
def blockCons : List (ℕ → Con) :=
  sets 35 (fun n p => c1 (8 * n + p / 8) (p % 8)) ++
  sets 35 (fun n p => c2 (8 * n + p / 8) (p % 8)) ++
  sets 18 (fun n p => let a := 16 * n + 8 * (p % 2) + p / 8; only (a < 280) (c3 a (p % 8 / 2))) ++
  sets 9 (fun n p => let a := 32 * n + 8 * (p % 4) + p / 8; only (a < 280) (c4 a (p % 8 / 4))) ++
  (List.range 6).flatMap (fun j => sets 5 fun n p => only (64 * n + p < 280) (cCnt j (64 * n + p))) ++
  sets 1 (fun _ p => only (p = 0) cHigh) ++
  sets 1 (fun _ p => only (p < 3) (cLow p)) ++
  (List.range 5).flatMap (fun b => sets ((takers b + 63) / 64) fun n p => only (64 * n + p < takers b) (cTk b (64 * n + p))) ++
  (List.range 5).flatMap fun b => sets ([105, 105, 108, 102, 92].getD b 0) fun n p =>
    only ((cell b n p).1 < places (b + 1) ∧ (cell b n p).2 < 23) (cVal b (cell b n p).1 (cell b n p).2)

theorem blockAnds_eq : blockAnds = blockCons.map andWord := by
  simp only [blockAnds, blockCons, Circuit.Unregistered.group, sets, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]

theorem blockCons_length : blockCons.length = 665 := by decide +kernel

def third {α : Type} (k : ℕ) (a b c : α) : α := cond (Nat.beq k 0) a (cond (Nat.beq k 1) b c)

theorem pairUp_at : ∀ (l : List AndW) (i k : ℕ), k < 6 →
    rowExpr (Circuit.Rounds.Circ.pairUp l)[i]? k = (l[2 * i + k / 3]?).elim (kc 0) fun x => third (k % 3) x.1 x.2.1 x.2.2.1
  | [], _, _, _ => rfl
  | [_], 0, k, hk => by interval_cases k <;> rfl
  | [_], i + 1, k, _ => by
    rw [show 2 * (i + 1) + k / 3 = (2 * i + k / 3 + 1) + 1 by omega]; rfl
  | _ :: _ :: _, 0, k, hk => by interval_cases k <;> rfl
  | _ :: _ :: l, i + 1, k, hk => by
    rw [show 2 * (i + 1) + k / 3 = (2 * i + k / 3 + 1) + 1 by omega]
    exact pairUp_at l i k hk

noncomputable section

/-- The sums of bits that make expression `R` of the generic rows of the block circuit, or `none` where no AND word stands. -/
def blockLin (R : ℕ) : Option (ℕ → Lin) :=
  lit (Nat.mod R 8) fun k => cond (Nat.ble 6 k) none <|
    lit (Nat.add (Nat.mul 2 (Nat.div R 8)) (Nat.div k 3)) fun n => cond (Nat.ble 665 n) none <|
      lit (Nat.mod k 3) fun s => blockCons[n]?.map fun f p => third s (f p).a (f p).b (f p).c

def spot (x : Var) : Option ℕ := if (loc x).2 < 64 then some (64 * (loc x).1 + (loc x).2) else none

def blockOnes (h R b : ℕ) : List ℕ :=
  cond (Nat.beq h 0) ((blockLin R).elim [] fun f => (f b).vs.filterMap spot)
    ((exprAt blockCirc 1 R).terms.filterMap (source b))

def blockBit (h R b : ℕ) : Bool :=
  cond (Nat.beq h 0) ((blockLin R).elim false fun f => (f b).k) ((exprAt blockCirc 1 R).konst.getLsbD b)

/-- The plans for tables 8 and 9. `e` gives the expressions of the signature circuit, and `o` the ones or constants of the block circuit. -/
def both8 (e : ℕ → ℕ → WordExpr) (o : ℕ → ℕ → ℕ → List ℕ) : Plan where
  cols R j h r := lit (Nat.add r (Nat.mul 16 j)) fun b =>
    ((e h R).terms.filterMap (source b)).filter (· < 2 ^ 19) ++ ((o h R b).filter (· < 2 ^ 19)).map (· + 2 ^ 19)
  dead R _ h := (e h R).terms.isEmpty &&
    cond (Nat.beq h 0) (blockLin R).isNone (exprAt blockCirc 1 R).terms.isEmpty

@[inherit_doc both8] def both9 (e : ℕ → ℕ → WordExpr) (o : ℕ → ℕ → ℕ → Bool) : Plan where
  cols R j h r := lit (Nat.add r (Nat.mul 16 j)) fun b =>
    cond (Nat.testBit (e h R).konst.toNat b) [0] [] ++ cond (o h R b) [2 ^ 19] []
  dead R _ h := Nat.beq (e h R).konst.toNat 0 &&
    cond (Nat.beq h 0) (blockLin R).isNone (Nat.beq (exprAt blockCirc 1 R).konst.toNat 0)

def wide13 : Plan where
  cols R j _ r := lit (Nat.add (Nat.add r (Nat.mul 16 j)) (Nat.mul 64 R)) fun x => under 1024 id (Any.omegaAt x)
  dead R _ h := cond (Nat.beq h 0) (Nat.ble 64 R) true

end

theorem blockLin_eq (R : ℕ) : exprAt blockCirc 0 R = (blockLin R).elim (kc 0) linWord := by
  have e : exprAt blockCirc 0 R = rowExpr (Circuit.Rounds.Circ.pairUp blockAnds)[R / 8]? (R % 8) := by
    rw [exprAt, if_neg (by decide)]
    show (match (Circuit.Rounds.Circ.pairUp blockAnds)[R / 8]? with | some r => _ | none => _) = _
    cases (Circuit.Rounds.Circ.pairUp blockAnds)[R / 8]? <;> rfl
  have dv : ∀ a b : ℕ, a.div b = a / b := fun _ _ => rfl
  have md : ∀ a b : ℕ, a.mod b = a % b := fun _ _ => rfl
  simp only [e, blockLin, lit_at, Nat.add_eq, Nat.mul_eq, dv, md]
  generalize R / 8 = i
  have hk : R % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize R % 8 = k at hk
  by_cases h6 : 6 ≤ k
  · rw [Nat.ble_eq_true_of_le h6]
    cases (Circuit.Rounds.Circ.pairUp blockAnds)[i]? <;> interval_cases k <;> rfl
  have n6 : Nat.ble 6 k = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h6
  rw [n6, cond_false, pairUp_at _ _ _ (by omega), blockAnds_eq, List.getElem?_map]
  cases z : Nat.ble 665 (2 * i + k / 3) with
  | true => rw [List.getElem?_eq_none (blockCons_length ▸ Nat.le_of_ble_eq_true z)]; rfl
  | false =>
    cases blockCons[2 * i + k / 3]? with
    | none => rfl
    | some f =>
      have : k % 3 < 3 := Nat.mod_lt _ (by decide)
      generalize k % 3 = s at this
      interval_cases s <;> rfl

theorem linWord_ones (f : ℕ → Lin) {b : ℕ} (hb : b < 64) :
    (linWord f).terms.filterMap (source b) = (f b).vs.filterMap spot := by
  have one : ∀ q, (1#64 <<< q).getLsbD b = decide (b = q) := fun q => by
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
    rcases Nat.lt_trichotomy b q with h | h | h
    · simp [h, h.ne]
    · subst h; simp [hb]
    · simp [h.ne', show b - q ≠ 0 by omega]
  have : ∀ n, ((List.range n).flatMap fun p => (f p).vs.map fun x =>
      Term.spread (loc x).1 (loc x).2 (1#64 <<< p)).filterMap (source b) =
      if b < n then (f b).vs.filterMap spot else [] := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.filterMap_append, ih, List.flatMap_singleton, List.filterMap_map]
      simp only [Function.comp_def, source, one]
      rcases Nat.lt_trichotomy b n with h | h | h
      · simp [h, h.ne, Nat.lt_succ_of_lt h]
      · subst h; simp; rfl
      · simp [h.ne', show ¬ b < n by omega, show ¬ b < n + 1 by omega]
  exact (this 64).trans (if_pos hb)

theorem block_ones {h b : ℕ} (R : ℕ) (hh : h < 2) (hb : b < 64) :
    (exprAt blockCirc h R).terms.filterMap (source b) = blockOnes h R b := by
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · rw [blockLin_eq]
    show _ = (blockLin R).elim [] _
    cases blockLin R with
    | none => rfl
    | some f => exact linWord_ones f hb
  · rfl

theorem block_bit {h b : ℕ} (R : ℕ) (hh : h < 2) (hb : b < 64) :
    (exprAt blockCirc h R).konst.getLsbD b = blockBit h R b := by
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · rw [blockLin_eq, blockBit, show Nat.beq 0 0 = true from rfl, cond_true]
    cases blockLin R with
    | none => exact BitVec.getLsbD_zero
    | some f => rw [Option.elim_some, Option.elim_some, linWord, BitVec.getLsbD_ofFnLE, dif_pos hb]
  · rfl

variable (T : Any.Pin.Tabs)

theorem gives_both8 {x} (hx : Same sigCirc x 8192) : (both8 x blockOnes).Gives (Any.want T 8) := by
  intro R hR j hj h hh r hr
  obtain ⟨a, b, ⟨c, d, e⟩, -⟩ := cuts (R := R) hj hh hr
  simp only [Any.want, Any.onesOf, a, b, c, d, e, if_true, both8, lit_at, Nat.add_eq, Nat.mul_eq]
  rw [hx R hR h hh, block_ones R hh (by omega)]
  cases z : ((x h R).terms.isEmpty && cond (Nat.beq h 0) (blockLin R).isNone (exprAt blockCirc 1 R).terms.isEmpty)
  · rfl
  simp only [Bool.and_eq_true, List.isEmpty_iff] at z
  rw [z.1, blockOnes]
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · rw [Option.isNone_iff_eq_none.1 z.2]; rfl
  · rw [List.isEmpty_iff.1 z.2]; rfl

theorem gives_both9 {x} (hx : Same sigCirc x 8192) : (both9 x blockBit).Gives (Any.want T 9) := by
  intro R hR j hj h hh r hr
  obtain ⟨a, b, ⟨c, d, e⟩, -⟩ := cuts (R := R) hj hh hr
  simp only [Any.want, Any.constOf, a, b, c, d, e, if_true, both9, lit_at, Nat.add_eq, Nat.mul_eq,
    show ¬ 9 = 8 by decide, if_false]
  rw [hx R hR h hh, block_bit R hh (by omega), BitVec.getLsbD, ← Bool.cond_eq_ite, ← Bool.cond_eq_ite]
  cases z : (Nat.beq (x h R).konst.toNat 0 &&
    cond (Nat.beq h 0) (blockLin R).isNone (Nat.beq (exprAt blockCirc 1 R).konst.toNat 0))
  · rfl
  simp only [Bool.and_eq_true, Nat.beq_eq] at z
  rw [z.1, Nat.zero_testBit, blockBit]
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · rw [Option.isNone_iff_eq_none.1 z.2]; rfl
  · rw [BitVec.getLsbD, Nat.eq_of_beq_eq_true z.2, Nat.zero_testBit]; rfl

theorem gives_wide13 : wide13.Gives (Any.want T 13) := by
  intro R hR j hj h hh r hr
  obtain ⟨a, b, -, c, d⟩ := cuts (R := R) hj hh hr
  have u := under_eq 10 id (Any.omegaAt (r + 16 * j + 64 * R))
  simp only [Any.want, a, b, c, d, if_true, wide13, lit_at, Nat.add_eq, Nat.mul_eq, show ¬ 13 = 8 by decide,
    show ¬ 13 = 9 by decide, show ¬ 13 = 10 by decide, if_false, Bool.cond_eq_ite, Nat.beq_eq,
    decide_eq_true_eq]
  rw [List.map_id] at u
  by_cases h1 : h = 1
  · simp [h1]
  · rw [if_neg h1, if_pos (show h = 0 by omega)]
    simp only [Nat.ble_eq]
    split_ifs <;> first | rfl | omega | exact u.symm

/-- The data without the block WA, as tables of the form for registered keys. -/
def plainTabs : Tables.Tabs :=
  ⟨T.n, T.nq, T.hc, T.KB, T.grind, T.lr, T.le, T.lc, T.we, T.wk, T.ck, T.mc, T.lmc, T.mult, T.lm, T.one, T.wec, T.wkc,
    T.nclear, T.kw0, T.rankWE, T.cells, T.cell, T.label, T.place, T.kw⟩

theorem want_plain {ty : ℕ} (h : ty = 10 ∨ ty = 11 ∨ ty = 12) : Any.want T ty = want (plainTabs T) ty := by
  have b : T.beta = (plainTabs T).beta := by funext c j; cases c <;> rfl
  have a : Any.Pin.Tabs.alpha = Tables.Tabs.alpha := by funext c j; cases c <;> rfl
  funext p
  unfold Any.want want
  rw [a, b]
  rcases h with rfl | rfl | rfl <;> rfl

variable {S : StackData} {D : Dat} {P : Plan} {L : Terms} {ly : Lay} {n : ℕ}

theorem rows_code {ty : ℕ} {f : ℕ → List ℕ} (t : ty ≠ 10) (hd : codeOkD D = true) (hP : P.Gives f)
    (hu : Upto D P 8192) (ha : codeAgrees D L ty = true) : rowsAre (L.entries valQ ty) (cache f) = true := by
  rw [codeAgrees, if_neg t] at ha
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ha
  refine rows_of hd hP hu ha.2 (fun j x y => ?_) fun e he => ?_
  · rw [sum_flat, ent, Terms.entries, sum_flat]
    exact congrArg _ (List.map_congr_left fun t ht => halves_at L t (ha.1 t ht) j x y)
  · obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    have f := ha.1 t ht
    simp only [fitsIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at f
    refine ⟨(f.2 b hb).1, ?_⟩
    have a : t.sr * i ≤ t.sr * (t.len - 1) :=
      Nat.mul_le_mul_left _ (by have := List.mem_range.1 hi; omega)
    have c := Nat.mul_le_mul_left (2 ^ (L.template t).1) (Nat.add_le_add_left a t.r0)
    have d := (f.2 b hb).2
    have := f.1.2
    rw [Nat.mul_add_one] at this
    show 2 ^ (L.template t).1 * (t.r0 + t.sr * i) + b.row < 2 ^ 18
    omega

/-- The kernel's tests on the data for tables 8 to 13, at the tables for unregistered keys. -/
def StackData.TestedAny (S : StackData) : Prop :=
  Same sigCirc S.ex 8192 ∧ S.Meets S.s8 (both8 S.ex blockOnes) ∧ S.Meets S.s9 (both9 S.ex blockBit) ∧
    S.Meets S.s13 wide13 ∧ S.Class (plainTabs Any.Pin.tabs6) 6 ∧ S.Class (plainTabs Any.Pin.tabs8) 8 ∧
    S.Class (plainTabs Any.Pin.tabs10) 10

theorem StackData.codes_any (same : Same sigCirc S.ex 8192) (h8 : S.Meets S.s8 (both8 S.ex blockOnes))
    (h9 : S.Meets S.s9 (both9 S.ex blockBit)) (h13 : S.Meets S.s13 wide13) (hc : S.Class (plainTabs T) n) {cz : ℕ}
    (ha : stackAgrees (S.codes n) ly n L = true) (hz : cz ≤ ly.MU ∧ 18 ≤ ly.M) :
    listOk (Any.wants T) ly n cz L = true := by
  obtain ⟨hf, hl, h10, h11, h12⟩ := hc
  simp only [StackNums.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩ := hf
  simp only [StackNums.q10, StackNums.q11, StackNums.q12, f1, f2, f3, f4, f6, f7] at hl h10 h11 h12
  simp only [stackAgrees, StackData.codes, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.all_cons,
    List.all_nil, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true] at ha
  obtain ⟨⟨⟨a, -⟩, c8, c9, c10, c11, c12, c13⟩, d⟩ := ha
  have k10 := code_of (by decide) (by decide) h10.1 (gives10 _ f5 hl) h10.2 c10
  have k11 := code_of (by decide) (by decide) h11.1 (givesCell _ (fun _ => rfl) (.inl ⟨rfl, rfl, rfl, rfl⟩)) h11.2 c11
  have k12 := code_of (by decide) (by decide) h12.1 (givesCell _ (fun _ => rfl) (.inr ⟨rfl, rfl, rfl, rfl⟩)) h12.2 c12
  have w : ∀ (g : ℕ → Want) ty, 8 ≤ ty → ty ≤ 13 → ([8, 9, 10, 11, 12, 13].map g).getD (ty - 8) #[] = g ty :=
    fun g ty _ _ => by interval_cases ty <;> rfl
  have old : ∀ {ty}, ty = 10 ∨ ty = 11 ∨ ty = 12 → codeOk L (wants (plainTabs T)) ty = true →
      codeOk L (Any.wants T) ty = true := fun {ty} h k => by
    rwa [codeOk, Any.wants, w _ ty (by omega) (by omega), want_plain T h, ← w (fun t => cache (want (plainTabs T) t)) ty
      (by omega) (by omega)]
  have new : ∀ {ty}, ty = 8 ∨ ty = 9 ∨ ty = 13 → rowsAre (L.entries valQ ty) (cache (Any.want T ty)) = true →
      codeOk L (Any.wants T) ty = true := fun {ty} h k => by
    rwa [codeOk, Any.wants, w _ ty (by omega) (by omega), if_neg (by omega)]
  simp only [listOk, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
  exact ⟨⟨⟨⟨a, hz.1⟩, hz.2⟩, new (.inl rfl) (rows_code (by decide) h8.1 (gives_both8 T same) h8.2 c8),
    new (.inr (.inl rfl)) (rows_code (by decide) h9.1 (gives_both9 T same) h9.2 c9),
    old (.inl rfl) k10, old (.inr (.inl rfl)) k11, old (.inr (.inr rfl)) k12,
    new (.inr (.inr rfl)) (rows_code (by decide) h13.1 (gives_wide13 T) h13.2 c13)⟩, d⟩

/-- The byte names a circuit and the layout of the data, and the file is read as a list that agrees with the data. -/
def AgreesAny (S : StackData) (D : Dat) (b : ℕ) (file : List UInt8) : Prop :=
  ∃ x L, All.Any.circuitOf b = some x ∧ Tie.Any.lays.lookup b = some D.ly ∧ Tie.read file = some L ∧
    D.agrees L = true ∧ stackAgrees (S.codes x.c.n) D.ly x.c.n L = true

def fitsAny (b : ℕ) : Bool :=
  match Tie.Any.lays.lookup b, All.Any.circuitOf b with
  | some ly, some x => (x.c.n = 6 || x.c.n = 8 || x.c.n = 10) &&
      decide (x.S.mu = ly.MU ∧ x.S.m = ly.M ∧ x.cz ≤ ly.MU ∧ 18 ≤ ly.M)
  | _, _ => false

theorem any_fits : ∀ b ∈ Pinned.Any.bytes, fitsAny b = true := by decide +kernel

/-- If the data pass the kernel's tests and the file agrees with them, the file passes the test on tables. -/
theorem any_tables {b : ℕ} {file : List UInt8} (h : S.TestedAny) (hb : b ∈ Pinned.Any.bytes)
    (ha : AgreesAny S D b file) :
    ∃ c ∈ Inner.Any.pinnedClasses, Stack.Any.test (Stack.Any.wants c.2) c.1.n b file = true := by
  obtain ⟨same, h8, h9, h13, k6, k8, k10⟩ := h
  obtain ⟨x, L, h2, h1, h3, -, h4⟩ := ha
  have s := any_fits b hb
  simp only [fitsAny, h1, h2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at s
  have fin : ∀ {T m}, x.c.n = m → S.Class (plainTabs T) m → Stack.Any.test (Any.wants T) m b file = true :=
    fun e k => by
      subst e
      simp only [Stack.Any.test, h1, h2, h3, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨trivial, s.2.1⟩, s.2.2.1⟩, StackData.codes_any _ same h8 h9 h13 k h4 s.2.2.2⟩
  rcases s.1 with (e | e) | e
  · exact ⟨(_, Any.Pin.tabs6), List.mem_cons_self, fin e k6⟩
  · exact ⟨(_, Any.Pin.tabs8), List.mem_cons_of_mem _ List.mem_cons_self, fin e k8⟩
  · exact ⟨(_, Any.Pin.tabs10), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fin e k10⟩

end Aggregate.Iop.Fidelity.Kernel
