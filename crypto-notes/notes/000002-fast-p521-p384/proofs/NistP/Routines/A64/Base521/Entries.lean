import NistP.Cores.P521AdxBase.Pick
import NistP.Models.P521A64.BaseDefs
import NistP.Kernel.For.ArmLanes
/-!
# P-521, AArch64: from the scalar to the entries of a comb

The table lookups read the teeth from the odd scalar with its top bit, and turn all signs if the scalar was replaced by `n - k`.
-/
set_option exponentiation.threshold 600
namespace NistP.Routines.A64.Base521
open Isa Isa.Sym NistP.Word Isa.Word NistP.Arith NistP.Arith.Net NistP.Sched NistP.Link NistP.Cores.P521Comb NistP.Cores

def isLow : Sel → Bool
  | .bit p => p < 575
  | _ => false

/-- The words are the canonical limbs of the entry of `L` that the teeth `v` select, negated once more if `τ`. -/
def isSigned (τ : Bool) (L : List (Int × Int)) (n v : Nat) (ws : List W) : Bool :=
  let s := v.testBit n
  let e := L.getD (if s then v % 2 ^ n else 2 ^ n - 1 - v % 2 ^ n) (0, 0)
  canon (ws.take 9) && canon (ws.drop 9) && val58 (ws.take 9) == e.1 &&
    val58 (ws.drop 9) == if s != τ then e.2 else 2 ^ 521 - 1 - e.2

def maskOf (τ : Bool) : W := if τ then -1 else 0

/-- The function of eleven words and a mask, for one value of the mask. -/
def atMask (τ : Bool) (f : Fn) : Option Fn :=
  (normAt true .nil 0 f 11 (idArgs 11 ++ [whole (.c (maskOf τ))])).bind (flatten .nil 0)

theorem atMask_sound (F : Calls) {τ f g} (h : atMask τ f = some g) {z : List W} (hz : z.length = 11) :
    g.eval F z = f.eval F (z ++ [maskOf τ]) := by
  obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 h
  rw [flatten_sound (Inlines.nil F) e2, normAt_sound (Inlines.nil F) e1]
  congr 1
  match z, hz with
  | [_, _, _, _, _, _, _, _, _, _, _], _ => simp [idArgs, List.range_succ, Arg.val, catEval_whole, Atom.eval]

/-- The first nine words hold the string of signs `x` from bit 1 on. -/
def LowSigns (x : Nat) (y : List W) : Prop := ∀ p < 575, x.testBit p = (y.getD ((p + 1) / 64) 0).toNat.testBit ((p + 1) % 64)

theorem cat_low {x y} (h : LowSigns x y) : ∀ {l : List Sel}, l.all isLow = true →
    catNat (y.getD · 0) ((l.map selBits).map (·.slice)) = teeth x l
  | [], _ => rfl
  | b :: r, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    cases b <;> simp only [isLow, Bool.false_eq_true, false_and, decide_eq_true_eq] at hl
    rename_i p
    rw [List.map_cons, List.map_cons, catNat, cat_low h hl.2]
    simp only [teeth, selBits, Bits.slice, Atom.eval, Sel.eval, h p hl.1, pow_one]
    congr 1
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    split <;> simp_all

/-- Canonical limbs of the point that the look-up names, negated if `τ`. -/
def Found (τ : Bool) (x : Nat) (l : Look) (ws : List W) : Prop := canon (ws.take 9) = true ∧ canon (ws.drop 9) = true ∧
  Rep.aff (if τ then -l.val x [P521.G] else l.val x [P521.G]) ((val58 (ws.take 9) : ℤ) : P521.F) ((val58 (ws.drop 9) : ℤ) : P521.F)

theorem signed_sound {τ tables L} (hL : areCombs P521.toParams {} (P521.gx, P521.gy) tables L = true) {x : Nat} {l : Look} {ws} (ht : tables.idxOf l.tbl < tables.length)
    (hb : l.base = [(1, 0)]) (hn : l.low.length = l.tbl.low.length) (c : isSigned τ (L.getD (tables.idxOf l.tbl) []) l.low.length (teeth x (l.low ++ [l.top])) ws = true) : Found τ x l ws := by
  have hlow := teeth_lt x l.low
  have hs : (teeth x (l.low ++ [l.top])).testBit l.low.length = l.top.eval x := by
    rw [teeth_append, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlow]
    cases l.top.eval x <;> simp
  have hm2 : teeth x (l.low ++ [l.top]) % 2 ^ l.low.length = teeth x l.low := by
    rw [teeth_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  simp only [isSigned, hs, hm2, ← index_teeth, Bool.and_eq_true, beq_iff_eq] at c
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
  have z0 : ((2 ^ 521 - 1 : ℤ) : P521.F) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by decide +kernel)
  simp only [Look.val, hb, Sched.Lin.eval, List.getD_cons_zero, one_smul, add_zero, c3, c4]
  generalize (L.getD (tables.idxOf l.tbl) [])[Sched.index x (l.top.eval x) l.low] = E at a
  generalize l.tbl.entry (Sched.index x (l.top.eval x) l.low) • P521.G = Q at a
  cases τ <;> cases l.top.eval x <;>
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, neg_neg, Bool.bne_false, Bool.bne_true, Bool.not_false]
  · exact ⟨_, _, a.neg, rfl, by rw [Int.cast_sub, z0, zero_sub]⟩
  · exact ⟨_, _, a, rfl, rfl⟩
  · exact ⟨_, _, a, rfl, rfl⟩
  · exact ⟨_, _, a.neg, rfl, by rw [Int.cast_sub, z0, zero_sub]⟩

/-- Function `o` for the odd scalar and its mask, then function `t` for the `n` entries. -/
def pickFn (o t n : Nat) : Fn :=
  ⟨9, [.app o (nodes 0 9) 12, .app t (nodes 9 9 ++ [.n 19, .n 20, .n 18]) (18 * n)], nodes 21 (18 * n)⟩

theorem pickFn_eval (F : Calls) (o t n) (x : List W) :
    let u := F.fn o (pad 9 x)
    (pickFn o t n).eval F x = pad (18 * n) (F.fn t ((pad 9 u ++ [u.getD 10 0, u.getD 11 0]) ++ [u.getD 9 0])) := by
  intro u
  have hs := (pickFn o t n).nodes_sat F x (by simp [pickFn, nodes, wfBody, Stmt.atoms, Atom.lt, Stmt.width, List.range'])
  have h0 := nodes_eval (σ := (pickFn o t n).nodes F.fn x) (s := 0) (n := 9) (y := x) fun j hj => by
    rw [Nat.zero_add]; exact (pickFn o t n).nodes_in F x j hj
  rw [Fn.eval]
  generalize (pickFn o t n).nodes F.fn x = σ at hs h0
  obtain ⟨h1, h2, -⟩ := hs
  simp only [Stmt.Sat, h0, pickFn] at h1
  simp only [Stmt.Sat, Stmt.width, pickFn, List.map_append] at h2
  rw [nodes_eval (s := 9) (n := 9) fun j hj => h1 j (by omega)] at h2
  simp only [List.map_cons, List.map_nil, Atom.eval, h1 10 (by omega), h1 11 (by omega), h1 9 (by omega)] at h2
  rw [List.append_assoc]
  exact nodes_eval h2

def rowRng (j : Nat) : Rng := if j % 9 = 8 then ⟨0, 2 ^ 57 - 1⟩ else ⟨0, 2 ^ 58 - 1⟩

/-- `n` pairs of canonical coordinates. -/
def rowsOut (n : Nat) : Side where
  words := (List.range (18 * n)).map fun j => (j, rowRng j)
  sums := []
  elems := (List.range (2 * n)).map fun i => limbs 58 (9 * i) 9

theorem rows_get {n j : Nat} (h : j < 18 * n) : (rowsOut n).words.get j = rowRng j := by
  simp [Ranges.get, rowsOut, lookup_range rowRng (List.mem_range.2 h)]

theorem rows_val {n i : Nat} (hn : n < 1000) (h : i < 2 * n) (y : List W) :
    Fe.val (rowsOut n).words y (limbs 58 (9 * i) 9) = val58 ((List.range' (9 * i) 9).map (y.getD · 0)) := by
  have e : ∀ j, j < 9 → (rowsOut n).words.int y (9 * i + j) = (y.getD (9 * i + j) 0).toNat := fun j hj => by
    rw [Ranges.int_lt _ _ (by unfold vbase; omega), rows_get (by omega), ← dec0]
    congr 1
    unfold rowRng; split <;> rfl
  have : Fe.val (rowsOut n).words y (limbs 58 (9 * i) 9) =
      Fe.val (rowsOut n).words y ((List.range 9).map fun j => (9 * i + j, 2 ^ (58 * j))) := rfl
  rw [this, List.range'_eq_map_range]
  generalize 9 * i = s at e
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    Fe.val, val58, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega),
    e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega), e 8 (by omega)]
  ring

theorem pick_meets {F : Calls} {o t digits : Nat} {ft : Fn} {looks}
    (hn : List.length looks < 1000) (ho : OddOk digits (F.fn o)) (ht : F.fn t = ft.eval F)
    (h2 : ∀ τ x z, z.length = 11 → LowSigns x z → ∀ e l, looks[e]? = some l → Found τ x l ((List.range' (18 * e) 18).map ((ft.eval F (z ++ [maskOf τ])).getD · 0))) :
    Meets P521.p (baseIn P521.n fmt521) (rowsOut looks.length) ((pickFn o t looks.length).eval F)
      fun a b => (0 < (a.getD 0 0).val ∧ (a.getD 0 0).val < P521.n) ∧ Models.P521A64.PickSigned digits looks a b := by
  intro x hx
  have hk := hx.2.1 _ (List.mem_singleton.2 rfl)
  change (1 : ℤ) ≤ Fe.val [] x (limbs 64 0 9) ∧ Fe.val [] x (limbs 64 0 9) ≤ (P521.n : ℤ) - 1 at hk
  rw [scalar_val] at hk
  have ha : (((baseIn P521.n fmt521).res P521.p x).getD 0 0).val = wordsVal (pad 9 x) := by
    change (((Fe.val [] x (limbs 64 0 9) : ℤ) : ZMod P521.p)).val = _
    rw [scalar_val, Int.cast_natCast, ZMod.val_natCast_of_lt (by have := P521.n_lt_p; omega)]
  obtain ⟨e1, e2⟩ := ho x (by omega)
  rw [pickFn_eval]
  generalize hK : makeOdd P521.n (wordsVal (pad 9 x)) = K at e1 e2
  have hsg : Signs (signBits digits K.1) (pad 9 (F.fn o (pad 9 x))) := signs_of_val (by rw [e1]; rfl)
  have hl : (Net.pad 9 (F.fn o (Net.pad 9 x))).length = 9 := by simp [Net.pad]
  rw [e2, ht]
  generalize (F.fn o (pad 9 x)).getD 10 0 = u1
  generalize (F.fn o (pad 9 x)).getD 11 0 = u2
  generalize pad 9 (F.fn o (pad 9 x)) = y at hsg hl
  have low : LowSigns (signBits digits K.1) (y ++ [u1, u2]) := fun p hp => by
    rw [hsg p]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  have key := h2 K.2 _ _ (by simp [hl]) low
  simp only [maskOf, Found] at key
  generalize ft.eval F _ = z at key
  have half : ∀ e c, e < looks.length → c < 2 →
      (List.range' (9 * (2 * e + c)) 9).map ((pad (18 * looks.length) z).getD · 0) =
        (((List.range' (18 * e) 18).map (z.getD · 0)).drop (9 * c)).take 9 := fun e c he hc => by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.length_map, List.length_range'] at h1
    simp only [List.getElem_map, List.getElem_range', List.getElem_take, List.getElem_drop, Nat.one_mul]
    rw [show 9 * (2 * e + c) + j = 18 * e + (9 * c + j) by omega, ← pad_getD (by omega)]
  have d9 : ∀ e, (((List.range' (18 * e) 18).map (z.getD · 0)).drop 9).take 9 = ((List.range' (18 * e) 18).map (z.getD · 0)).drop 9 :=
    fun e => List.take_of_length_le (by simp)
  refine ⟨⟨fun e he => ?_, by simp [rowsOut], by simp [rowsOut], by simp [rowsOut]⟩, ⟨by omega, by omega⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have hi := List.mem_range.1 hi
    rw [Ranges.int_lt _ _ (by unfold vbase; omega), rows_get hi]
    have hlt : i / 18 < looks.length := by omega
    obtain ⟨c1, c2, -⟩ := key _ _ (List.getElem?_eq_getElem hlt)
    have hb : (z.getD i 0).toNat < if i % 9 = 8 then 2 ^ 57 else 2 ^ 58 := by
      by_cases hc : i % 18 < 9
      · have := canon_le c1 hc
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hc, ite_true, List.getElem?_map,
          List.getElem?_range' (show i % 18 < 18 by omega), Option.map_some, Option.getD_some] at this ⊢
        rwa [show 18 * (i / 18) + 1 * (i % 18) = i by omega, show i % 18 = i % 9 by omega] at this
      · have := canon_le c2 (show i % 9 < 9 by omega)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map,
          List.getElem?_range' (show 9 + i % 9 < 18 by omega), Option.map_some, Option.getD_some] at this ⊢
        rwa [show 18 * (i / 18) + 1 * (9 + i % 9) = i by omega] at this
    rw [← pad_getD hi]
    simp only [rowRng]
    split <;> split at hb <;> simp only [dec0] <;> omega
  · simp only [Models.P521A64.PickSigned, ha, hK]
    have el : ∀ i, i < 2 * looks.length → ((rowsOut looks.length).res P521.p (pad (18 * looks.length) z)).getD i 0 =
        ((val58 ((List.range' (9 * i) 9).map ((pad (18 * looks.length) z).getD · 0)) : ℤ) : P521.F) := fun i hi => by
      rw [← rows_val hn hi]
      simp [Side.res, Side.vals, rowsOut, List.getD_eq_getElem?_getD, hi]
    intro e l he
    have hlt := (List.getElem?_eq_some_iff.1 he).1
    have := (key e l he).2.2
    rw [el _ (by omega), el _ (by omega), half e 1 hlt (by omega), d9]
    have h0 := half e 0 hlt (by omega)
    simp only [Nat.add_zero, Nat.mul_zero, List.drop_zero] at h0
    rw [h0]; exact this

end NistP.Routines.A64.Base521
