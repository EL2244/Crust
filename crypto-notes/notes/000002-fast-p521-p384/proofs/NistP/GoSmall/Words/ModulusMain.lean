import NistP.GoSmall.Words.ModulusChecked
import NistP.GoSmall.Words.ModulusParts
import NistP.GoSmall.Words.ModulusInverse
import NistP.GoSmall.Words.ModulusCheck
import NistP.GoSmall.Words.ModulusCerts
import NistP.GoSmall.Words.Modulus
import NistP.GoSmall.Words.BitsSound
import NistP.Arith.Sound
import NistP.Spec.P384
import NistP.Spec.P521
/-! # modulus.go -/
namespace NistP.GoSmall.Words.Modulus
open Isa NistP.Word Isa.Word NistP.Arith NistP.Cert.Inv NistP.Inversion
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 700

variable {F : Calls} {arm : Bool}

theorem val_nine {x : List W} (l : x.length = 9) : (val 64 x : Int) = num 64 (uAt x) 0 9 := l ▸ val_num 64 x
theorem val_lt {x : List W} (l : x.length = 9) : val 64 x < 2 ^ 576 := by
  have := (num_bounds (b := 64) (s := 0) (n := 9) (v := uAt x) fun i _ => uAt_lt x _).2
  rw [← val_nine l] at this; exact_mod_cast this

theorem cert {spec f c fin} (h : Arith.check spec [] f c fin = true) : spec.Holds (f.eval F) (f.Pre F) := check_sound F spec [] f c fin (by simp) h

theorem holds_of (G : Gives F table) {i g} {spec : Spec} {P} (e : table[i]?.join = some g) (h : spec.Holds (g.eval F) P) : spec.Holds (F.fn i) P := by
  rwa [show F.fn i = g.eval F from funext (G _ _ e)]

def Subtracts (a b y : List W) : Prop :=
  ∃ z c, y = z ++ [c] ∧ z.length = 9 ∧ c = (if val 64 a < val 64 b then 1 else 0) ∧ val 64 z + val 64 b = val 64 a + 2 ^ 576 * c.toNat

theorem sub_gives (G : Gives F table) {a b : List W} (la : a.length = 9) (lb : b.length = 9) : Subtracts a b (F.fn code.sub.id (a ++ b)) := by
  obtain ⟨h1, h2⟩ := diff_fact (holds_of G (i := code.sub.id) rfl (cert diff_ok)) (a ++ b)
  have len : (F.fn code.sub.id (a ++ b)).length = 10 := by rw [G _ code.sub rfl, eval_length]; rfl
  generalize F.fn code.sub.id (a ++ b) = y at *
  have e : y = y.take 9 ++ [y.getD 9 0] := by
    conv_lhs => rw [← List.take_append_drop 9 y, List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
    rw [List.getD_eq_getElem]
  have lz : (y.take 9).length = 9 := by simp [len]
  rw [num_left (.inl rfl) la.ge, num_shift (.inl rfl) la, ← val_nine la, ← val_nine lb,
    show num 64 (uAt y) 0 9 = val 64 (y.take 9) by rw [val_nine lz, ← num_left (y := [y.getD 9 0]) (.inl rfl) lz.ge, ← e]] at h2
  have := val_lt la; have := val_lt lb; have := val_lt lz
  unfold uAt at h1 h2
  refine ⟨_, _, e, lz, ?_⟩
  generalize y.getD 9 0 = c at *
  obtain rfl | rfl : c = 0 ∨ c = 1 := by bv_omega
  · rw [show (0 : W).toNat = 0 from rfl] at h2 ⊢; rw [if_neg (by omega)]; exact ⟨rfl, by omega⟩
  · rw [show (1 : W).toNat = 1 from rfl] at h2 ⊢; rw [if_pos (by omega)]; exact ⟨rfl, by omega⟩

theorem val_eq_zero {x : List W} (l : x.length = 9) : val 64 x = 0 ↔ ∀ i, i < 9 → x.getD i 0 = 0 := by
  rw [← l]; clear l
  induction x with
  | nil => simp [val]
  | cons w r ih =>
    simp only [val, Nat.add_eq_zero_iff, Nat.mul_eq_zero, ih, List.length_cons, Nat.forall_lt_succ_left', List.getD_cons_zero, List.getD_cons_succ]
    simp [BitVec.toNat_eq]

theorem zero_gives (G : Gives F table) {x : List W} (l : x.length = 9) : F.fn code.isZero.id x = [if val 64 x = 0 then 1 else 0] := by
  rw [isFn_sound G zero_ok, zero_eval l]; simp only [val_eq_zero l]; congr

/-- What is checked by computation of the numbers of a modulus. -/
def Parts.fine (q : Parts) : Bool :=
  Shape.fine q.p && (val 64 (constWords 64 9 q.p.m) == q.p.m) && longOk q.p.n (constWords 60 q.p.n q.p.m) q.p.m &&
  longOk q.p.n (constWords 60 q.p.n (-q.p.m)) (-q.p.m) && longOk q.p.n (constWords 60 q.p.n 0) 0 &&
  longOk q.p.n (constWords 60 q.p.n (64 * q.scale % q.p.m)) (64 * q.scale % q.p.m) &&
  decide (q.passes ≤ 30 ∧ 129 * q.bits ≤ 56 * (60 * q.passes) + 110 ∧ q.p.m ≤ 2 ^ q.bits)

def InRange (m : Nat) (x y : List W) : Prop := x.length = 9 → y = [if 0 < val 64 x ∧ val 64 x < m then 1 else 0]
def Reduced (m : Nat) (x y : List W) : Prop := x.length = 9 → val 64 x < 2 * m → y.length = 9 ∧ val 64 y = val 64 x % m
def Inverse (m scale : Nat) (x y : List W) : Prop :=
  x.length = 9 → val 64 x < m → y.length = 9 ∧ val 64 y < m ∧ (val 64 y : ZMod m) = scale * (val 64 x : ZMod m)⁻¹
def Product (m w : Nat) (a b y : List W) : Prop :=
  val 64 a < m → val 64 b < m → y.length = 9 ∧ val 64 y < m ∧ (val 64 y : ZMod m) * 2 ^ (64 * w) = val 64 a * val 64 b

theorem give {q : Parts} {g g' u : Fn} (G : Gives F table) (fine : q.fine = true)
    (ok : (q.ok table && clears q.p.n g && clears q.p.n g' && (g.outs.drop 18).take 2 == [.c 0, .c 0]) = true)
    (ids : q.zero = code.isZero.id ∧ q.sub = code.sub.id ∧ q.group = code.divsteps.id ∧ q.enter = code.enter.id ∧ q.leave = code.leave.id)
    (hg : table[q.exact]?.join = some g) (hg' : table[q.mod]?.join = some g') (hu : table[q.update]?.join = some u) (lu : u.outs.length = 18)
    {c1 f1 c2 f2 c3 f3} (h : Arith.check (upd q.p) [] g c1 f1 = true) (h' : Arith.check (upd q.p) [] g' c2 f2 = true)
    (hz : Arith.check (updZero q.p) [] g' c3 f3 = true) (hp : q.p.m.Prime) :
    (∀ x, InRange q.p.m x (F.fn q.range x)) ∧ (∀ x, Reduced q.p.m x (F.fn q.reduce x)) ∧
    (∀ x, Inverse q.p.m q.scale x (F.fn q.inverse x)) ∧ ∀ x, Inverse q.p.m q.scale x (F.fn q.early x) := by
  simp only [Parts.fine, Parts.ok, Bool.and_eq_true, beq_iff_eq (α := Nat), beq_iff_eq (α := List Atom), decide_eq_true_eq] at fine ok
  obtain ⟨⟨⟨⟨⟨⟨sf, vm⟩, km⟩, k0⟩, k1⟩, k2⟩, hN⟩ := fine
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, cr⟩, cd⟩, ct⟩, cp⟩, ci⟩, ce⟩, c1⟩, c2⟩, p1⟩, p2⟩, z⟩ := ok
  obtain ⟨i1, i2, i3, i4, i5⟩ := ids
  rw [i1, i2] at cr; rw [i2] at cd; rw [i5] at ct; rw [i3] at cp; rw [i4] at ci ce
  have red : ∀ x, Reduced q.p.m x (F.fn q.reduce x) := fun x l hx => by
    obtain ⟨z, c, e, lz, hc, v⟩ := sub_gives G l (constWords_length 64 9 q.p.m)
    obtain ⟨a, b⟩ := mask_eval (F := F) l lz e
    rw [vm] at hc v
    rw [isFn_sound G cd]
    split at hc
    · rw [b hc]; exact ⟨l, (Nat.mod_eq_of_lt ‹_›).symm⟩
    · rw [a hc]; rw [hc] at v
      exact ⟨lz, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; simp at v; omega⟩
  have R : Reduces q.p.m (F.fn q.reduce) := fun x => ⟨by rw [isFn_sound G cd, eval_length]; rfl, fun l hx => by
    obtain ⟨a, b⟩ := red x l (by rw [← val_nine l] at hx; exact_mod_cast hx)
    rw [← val_nine l, ← val_nine a, b]; rfl⟩
  have U := updates G sf (fun y => by rw [G _ _ hu, eval_length, lu]) hg hg' p1 p2 z t1 t2 (cert h) (cert h') (cert hz)
  have step : ∀ X c : Int, 0 ≤ X → X ≤ q.p.m → ∀ i x, i < q.passes → At q.p X c i x → At q.p X c (i + 1) (F.fn q.pass x) := fun X c h0 hX i x hi a => by
    rw [isFn_sound G cp]; exact pass_keeps sf (groups G steps_ok group_ok) U h0 hX (by omega) a
  haveI := Fact.mk hp
  have inv : ∀ rest, (∀ (X : Int) x, 0 ≤ X → X ≤ q.p.m → At q.p X (64 * q.scale % q.p.m) 0 x → Ended q.p X (64 * q.scale % q.p.m) q.passes (F.fn rest x)) →
      ∀ x, Inverse q.p.m q.scale x ((inverseFn q.p q.scale code.enter.id rest q.tail).eval F x) := fun rest loop x l hx =>
    ⟨eval_length .., inverse_gives sf U (holds_of G rfl (cert leave_ok)) (fun y => by rw [G _ code.leave rfl, eval_length]; rfl) R
      (holds_of G rfl (cert enter_ok)) (fun y => by rw [G _ code.enter rfl, eval_length]; rfl) (isFn_sound G ct) km k0 k1 k2 hN loop l hx⟩
  refine ⟨fun x l => ?_, red, fun x => ?_, fun x => ?_⟩
  · obtain ⟨z, c, e, lz, hc, -⟩ := sub_gives G l (constWords_length 64 9 q.p.m)
    rw [isFn_sound G cr, range_eval l lz e (zero_gives G l), hc, vm]
    by_cases a : val 64 x < q.p.m <;> by_cases b : val 64 x = 0 <;> simp [a, b, Nat.pos_iff_ne_zero, hp.ne_zero]
  · rw [isFn_sound G ci]
    exact inv _ (fun X x h0 hX a => ⟨_, by omega,
      repeats_keep G c1 (At q.p X _) (fun _ _ => At.length) _ (step X _ h0 hX) _ le_rfl 0 x (by omega) a, .inl (Nat.zero_add _)⟩) x
  · rw [isFn_sound G ce]
    exact inv _ (fun X x h0 hX a => stops_end G c2 (Shape.sizes sf).2.1 (step X _ h0 hX) _ le_rfl 0 x (by omega) a) x

theorem product {m w front reduce : Nat} {i o : Side} {P} {g : List (ZMod m) → List (ZMod m)} (h : Refines m i o (F.fn front) P g)
    (hg : ∀ a b, g [a, b] = [a * b]) (hi : i = (mont ⟨m, 0, w, 0⟩).inp) (ui : unsigned i = true) (uo : unsigned o = true)
    (ho : o.sums = [(limbs 64 0 9 1, ⟨0, 2 * m - 1⟩)] ∧ o.elems = [limbs 64 0 9 (2 ^ (64 * w))]) (hw : w ≤ 9 ∧ m ≤ 2 ^ (64 * w) ∧ m ≤ 2 ^ 521)
    (lf : ∀ x, (F.fn front x).length = 9) (R : ∀ x, Reduced m x (F.fn reduce x)) (lr : ∀ x, (F.fn reduce x).length = 9) (x : List W) :
    two 9 (Product m w) x ((mulFn front reduce).eval F x) := by
  rintro a b rfl la lb ha hb
  have hm : (m : Int) ≤ 2 ^ (64 * w) := by exact_mod_cast hw.2.1
  have hm' : (m : Int) ≤ 2 ^ 521 := by exact_mod_cast hw.2.2
  have va := val_nine la; have vb := val_nine lb
  have sa : num 64 (uAt (a ++ b)) 0 w = val 64 a := by rw [num_left (.inl rfl) (by omega), num_short a hw.1 (by omega), va]
  have sb : num 64 (uAt (a ++ b)) 9 w = val 64 b := by rw [num_shift (.inl rfl) la, num_short b hw.1 (by omega), vb]
  have top : ∀ {c : List W}, (val 64 c : Int) = num 64 (uAt c) 0 9 → val 64 c < m → uAt c 8 ≤ 511 := fun {c} v h => by
    have := word_le c (show 8 < 9 by omega); by_contra k; norm_num at *; nlinarith
  obtain ⟨-, r, e⟩ := h (a ++ b) ((inRange_u ui _).2 (by
    subst hi
    simp only [mont, side, List.forall_mem_cons, valWith_limbs, one_mul, sa, sb]
    refine ⟨?_, by omega, by omega, nofun⟩
    split
    · nofun
    · simp only [List.forall_mem_cons]
      exact ⟨by simpa [uAt, List.getElem?_append_left, la] using top va ha, by simpa [uAt, List.getElem?_append_right, la] using top vb hb, nofun⟩))
  have r := ((inRange_u uo _).1 r).2 _ (ho.1 ▸ List.mem_singleton_self _)
  simp only [Side.res, vals_u ui, vals_u uo, ho.2] at e
  simp only [hi, mont, side, List.map, valWith_limbs, one_mul, sa, sb, hg, List.cons.injEq, and_true, ← val_nine (lf _)] at e r
  obtain ⟨l, v⟩ := R _ (lf (a ++ b)) (by omega)
  rw [mul_eval (by simp [la, lb]) (lf _) lr]
  refine ⟨l, v ▸ Nat.mod_lt _ (by omega), ?_⟩
  push_cast at e
  rw [v, ZMod.natCast_mod, mul_comm, e]

theorem acts {j : Edge.Sym.Job} (hj : j ∈ jobs) {R} (h : ∀ F, Gives F table → ∀ x, R x (F.fn j.sum.id x))
    (n : j.sum.fault = none := by rfl) : Acts (textOn arm) j.sum R := Acts.of (by cases arm; exacts [textOn_false ▸ checked, textOn_true ▸ checkedArm]) hj h n

macro "listed" : term => `(by simp only [jobs, List.mem_cons, true_or, or_true])

/-- STATUS: `words.isZero` gives 1 for zero and 0 for any other number. -/
theorem isZero : Acts (textOn arm) job.isZero.sum fun x y => x.length = 9 → y = [if val 64 x = 0 then 1 else 0] :=
  acts listed fun _ G _ l => zero_gives G l

/-- STATUS: `words.sub` gives the difference modulo 2^576 and the borrow. -/
theorem sub : Acts (textOn arm) job.sub.sum (two 9 Subtracts) := acts listed fun _ G _ _ _ e la lb => e ▸ sub_gives G la lb
/-- STATUS: `words.sub` gives the same in the place of its second operand. -/
theorem sub_inPlace : Acts (textOn arm) job.sub__0.sum (two 9 Subtracts) := acts listed fun _ G _ _ _ e la lb => e ▸ sub_gives G la lb

theorem add_gives (G : Gives F table) (x : List W) :
    two 9 (fun a b y => y.length = 9 ∧ val 64 y = (val 64 a + val 64 b) % 2 ^ 576) x (F.fn code.add.id x) := by
  rintro a b rfl la lb
  have h := sum_fact (holds_of G (i := code.add.id) rfl (cert sum_ok)) (a ++ b)
  have len : (F.fn code.add.id (a ++ b)).length = 9 := by rw [G _ code.add rfl, eval_length]; rfl
  rw [num_left (.inl rfl) la.ge, num_shift (.inl rfl) la, ← val_nine la, ← val_nine lb, ← val_nine len] at h
  refine ⟨len, ?_⟩
  rw [← Nat.mod_eq_of_lt (val_lt len)]
  exact (Nat.modEq_iff_dvd.2 (by exact_mod_cast h)).symm

/-- STATUS: `words.add` gives the sum modulo 2^576. -/
theorem add : Acts (textOn arm) job.add.sum (two 9 fun a b y => y.length = 9 ∧ val 64 y = (val 64 a + val 64 b) % 2 ^ 576) := acts listed fun _ => add_gives
/-- STATUS: `words.add` gives the same in the place of its first operand. -/
theorem add_inPlace : Acts (textOn arm) job.add_0_.sum (two 9 fun a b y => y.length = 9 ∧ val 64 y = (val 64 a + val 64 b) % 2 ^ 576) :=
  acts listed fun _ => add_gives

theorem val_digits (a : Nat) : ∀ n, val 60 ((List.range n).map fun i => BitVec.ofNat 64 (a / 2 ^ (60 * i) % 2 ^ 60)) = a % 2 ^ (60 * n) := fun n => by
  induction n generalizing a with
  | zero => simp [val, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, val]
    have := ih (a / 2 ^ 60)
    simp only [Nat.div_div_eq_div_mul, ← Nat.pow_add] at this
    simp only [Function.comp_def, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.add_comm (60 * _) 60]
    rw [this, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (a := a % 2 ^ 60) (by omega), Nat.pow_add, Nat.mod_mul]

theorem setWords_eval (F : Calls) (x : List W) : code.setWords.eval F x = veilWords (val 64 x) := by
  obtain ⟨l, h⟩ := Bits.gives_sound spread_ok F x
  refine List.ext_getElem (by simp [veilWords, l]) fun j h1 h2 => BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := h j (by omega) i hi
  rw [List.getD_eq_getElem _ _ h1] at this
  simp only [this, veilWords, List.getElem_map, List.getElem_range, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, spread, decide_eq_true hi, Bool.true_and]
  split
  · rw [Bits.eval_xor, Bits.eval_var, Bits.eval_const, decide_eq_true ‹_›, Bool.true_and, Nat.add_comm]; rfl
  · rw [Bits.eval_const, decide_eq_false ‹_›, Bool.false_and, Bool.false_xor]; rfl

/-- STATUS: `limbs.setWords` gives the limbs of the lowest 540 bits under the alternating-bit mask. -/
theorem setWords : Acts (textOn arm) job.setWords.sum fun x y => y = veilWords (val 64 x) := acts listed fun F G x => (G _ code.setWords rfl x).trans (setWords_eval F x)

/-- STATUS: `words.setLimbs` gives back a number below 2^540 from its masked limbs. -/
theorem setLimbs : Acts (textOn arm) job.setLimbs.sum fun x y => ∀ a < 2 ^ 540, x = veilWords a → y.length = 9 ∧ val 64 y = a := acts listed fun F G x a ha e => by
  have ll : ∀ y, (F.fn code.leave.id y).length = 9 := fun y => by rw [G _ code.leave rfl, eval_length]; rfl
  have c : cover x = (List.range 9).map fun i => BitVec.ofNat 64 (a / 2 ^ (60 * i) % 2 ^ 60) := by
    rw [e, cover, veilWords, List.map_map]; exact List.map_congr_left fun i _ => flip_flip _
  rw [show F.fn job.setLimbs.sum.id x = _ from isFn_sound G unveil_ok x, unveil_eval (by simp [e, veilWords]) ll]
  have h := leave_fact (holds_of G (i := code.leave.id) rfl (cert leave_ok)) (x := cover x) fun i hi => by
    simp only [uAt, c, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, BitVec.toNat_ofNat]; omega
  have v := val_num 60 (cover x)
  rw [show (cover x).length = 9 by simp [c], ← h, ← val_nine (ll _), c, val_digits, Nat.mod_eq_of_lt ha] at v
  exact ⟨ll _, by rw [c]; exact_mod_cast v.symm⟩

/-- STATUS: `words.halve` adds the second number if the first is odd, modulo 2^576, and halves. -/
theorem halve : Acts (textOn arm) job.halveBy.sum (two 9 fun a m y => y.length = 9 ∧ val 64 y = (val 64 a + if val 64 a % 2 = 1 then val 64 m else 0) % 2 ^ 576 / 2) :=
  acts listed fun F G x a m e la lm => by
    have l1 : ∀ y, (F.fn code.add.id y).length = 9 := fun y => by rw [G _ code.add rfl, eval_length]; rfl
    have sh : ∀ y, F.fn code.shift.id y = code.shift.eval F y := G _ _ rfl
    have l2 : ∀ y, (F.fn code.shift.id y).length = 9 := fun y => by rw [sh, eval_length]; rfl
    rw [show F.fn job.halveBy.sum.id x = _ from isFn_sound G halve_ok x, e, halve_eval la lm l1 l2]
    have half (z : List W) (lz : z.length = 9) : val 64 (F.fn code.shift.id z) = val 64 z / 2 := Nat.eq_of_testBit_eq fun p => by
      have far : ∀ (z : List W) q, z.length = 9 → 576 ≤ q → (val 64 z).testBit q = false := fun z q hz hq => by
        rw [Bits.testBit_val, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
      rw [Nat.testBit_div_two]
      by_cases hp : p < 576
      · rw [Bits.testBit_val, sh, (Bits.gives_sound shift_ok F z).2 _ (by omega) _ (by omega), shifted, Nat.div_add_mod]
        split
        · exact Bits.eval_var ..
        · rw [Bits.eval_const, far z _ lz (by omega)]
      · rw [far _ _ (l2 _) (by omega), far z _ lz (by omega)]
    refine ⟨l2 _, ?_⟩
    rw [half _ (l1 _), (add_gives G _ a _ rfl la (by simp [lm])).2]
    obtain ⟨w, r, rfl⟩ := List.exists_cons_of_length_pos (l := a) (by omega)
    have odd : val 64 (w :: r) % 2 = (w &&& 1).toNat := by simp only [val, BitVec.toNat_and]; rw [show (1 : W).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    have : w &&& 1 = 0 ∨ w &&& 1 = 1 := by bv_omega
    rw [odd, List.getD_cons_zero]
    rcases this with h | h <;> rw [h]
    · rw [if_neg (by decide), (val_eq_zero (x := m.map _) (by simp [lm])).2 fun i hi => by
        rw [List.getD_eq_getElem _ _ (by simp [lm, hi]), List.getElem_map]; exact BitVec.and_zero]
    · rw [if_pos (by decide), show (0 : W) - 1 = BitVec.allOnes 64 from rfl]; simp only [BitVec.and_allOnes, List.map_id']

theorem give_p384 (G : Gives F table) : (∀ x, InRange params384.p x (F.fn qp384.range x)) ∧ (∀ x, Reduced params384.p x (F.fn qp384.reduce x)) ∧
    (∀ x, Inverse params384.p 1 x (F.fn qp384.inverse x)) ∧ ∀ x, Inverse params384.p 1 x (F.fn qp384.early x) :=
  give (q := qp384) (u := code.update_p384m) G (by decide +kernel) p384_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl exact_p384 mod_p384 zero_p384 P384.p_prime
/-- STATUS: `inRange` tells whether a number lies in [1, m − 1], for m the prime of P-384. -/
theorem inRange_p384 : Acts (textOn arm) job.inRange_p384m.sum (InRange params384.p) := acts listed fun _ G => (give_p384 G).1
/-- STATUS: `reduce` takes a number below 2m to its residue, for m the prime of P-384. -/
theorem reduce_p384 : Acts (textOn arm) job.reduce_p384m.sum (Reduced params384.p) := acts listed fun _ G => (give_p384 G).2.1
/-- STATUS: `inverse(x, false)` gives 1/x modulo the prime of P-384. -/
theorem inverse_p384 : Acts (textOn arm) job.inverse_p384m.sum (Inverse params384.p 1) := acts listed fun _ G => (give_p384 G).2.2.1
/-- STATUS: `inverse(x, true)` gives 1/x modulo the prime of P-384. -/
theorem inversePublic_p384 : Acts (textOn arm) job.inversePublic_p384m.sum (Inverse params384.p 1) := acts listed fun _ G => (give_p384 G).2.2.2

theorem give_n384 (G : Gives F table) : (∀ x, InRange params384.n x (F.fn qn384.range x)) ∧ (∀ x, Reduced params384.n x (F.fn qn384.reduce x)) ∧
    (∀ x, Inverse params384.n (2 ^ 383) x (F.fn qn384.inverse x)) ∧ ∀ x, Inverse params384.n (2 ^ 383) x (F.fn qn384.early x) :=
  give (q := qn384) (u := code.update_n384m) G (by decide +kernel) n384_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl exact_n384 mod_n384 zero_n384 P384.n_prime
/-- STATUS: `inRange` tells whether a number lies in [1, m − 1], for m the order of P-384. -/
theorem inRange_n384 : Acts (textOn arm) job.inRange_n384m.sum (InRange params384.n) := acts listed fun _ G => (give_n384 G).1
/-- STATUS: `reduce` takes a number below 2m to its residue, for m the order of P-384. -/
theorem reduce_n384 : Acts (textOn arm) job.reduce_n384m.sum (Reduced params384.n) := acts listed fun _ G => (give_n384 G).2.1
/-- STATUS: `inverse(x, false)` gives 2^383/x modulo the order of P-384. -/
theorem inverse_n384 : Acts (textOn arm) job.inverse_n384m.sum (Inverse params384.n (2 ^ 383)) := acts listed fun _ G => (give_n384 G).2.2.1
/-- STATUS: `inverse(x, true)` gives 2^383/x modulo the order of P-384. -/
theorem inversePublic_n384 : Acts (textOn arm) job.inversePublic_n384m.sum (Inverse params384.n (2 ^ 383)) := acts listed fun _ G => (give_n384 G).2.2.2

theorem give_p521 (G : Gives F table) : (∀ x, InRange params521.p x (F.fn qp521.range x)) ∧ (∀ x, Reduced params521.p x (F.fn qp521.reduce x)) ∧
    (∀ x, Inverse params521.p 1 x (F.fn qp521.inverse x)) ∧ ∀ x, Inverse params521.p 1 x (F.fn qp521.early x) :=
  give (q := qp521) (u := code.update_p521m) G (by decide +kernel) p521_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl exact_p521 mod_p521 zero_p521 P521.p_prime
/-- STATUS: `inRange` tells whether a number lies in [1, m − 1], for m the prime of P-521. -/
theorem inRange_p521 : Acts (textOn arm) job.inRange_p521m.sum (InRange params521.p) := acts listed fun _ G => (give_p521 G).1
/-- STATUS: `reduce` takes a number below 2m to its residue, for m the prime of P-521. -/
theorem reduce_p521 : Acts (textOn arm) job.reduce_p521m.sum (Reduced params521.p) := acts listed fun _ G => (give_p521 G).2.1
/-- STATUS: `inverse(x, false)` gives 1/x modulo the prime of P-521. -/
theorem inverse_p521 : Acts (textOn arm) job.inverse_p521m.sum (Inverse params521.p 1) := acts listed fun _ G => (give_p521 G).2.2.1
/-- STATUS: `inverse(x, true)` gives 1/x modulo the prime of P-521. -/
theorem inversePublic_p521 : Acts (textOn arm) job.inversePublic_p521m.sum (Inverse params521.p 1) := acts listed fun _ G => (give_p521 G).2.2.2

theorem give_n521 (G : Gives F table) : (∀ x, InRange params521.n x (F.fn qn521.range x)) ∧ (∀ x, Reduced params521.n x (F.fn qn521.reduce x)) ∧
    (∀ x, Inverse params521.n (2 ^ 575) x (F.fn qn521.inverse x)) ∧ ∀ x, Inverse params521.n (2 ^ 575) x (F.fn qn521.early x) :=
  give (q := qn521) (u := code.update_n521m) G (by decide +kernel) n521_ok ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl exact_n521 mod_n521 zero_n521 P521.n_prime
/-- STATUS: `inRange` tells whether a number lies in [1, m − 1], for m the order of P-521. -/
theorem inRange_n521 : Acts (textOn arm) job.inRange_n521m.sum (InRange params521.n) := acts listed fun _ G => (give_n521 G).1
/-- STATUS: `reduce` takes a number below 2m to its residue, for m the order of P-521. -/
theorem reduce_n521 : Acts (textOn arm) job.reduce_n521m.sum (Reduced params521.n) := acts listed fun _ G => (give_n521 G).2.1
/-- STATUS: `inverse(x, false)` gives 2^575/x modulo the order of P-521. -/
theorem inverse_n521 : Acts (textOn arm) job.inverse_n521m.sum (Inverse params521.n (2 ^ 575)) := acts listed fun _ G => (give_n521 G).2.2.1
/-- STATUS: `inverse(x, true)` gives 2^575/x modulo the order of P-521. -/
theorem inversePublic_n521 : Acts (textOn arm) job.inversePublic_n521m.sum (Inverse params521.n (2 ^ 575)) := acts listed fun _ G => (give_n521 G).2.2.2

/-- STATUS: `mul` gives a·b/2^384 modulo the order of P-384. -/
theorem mul_n384 : Acts (textOn arm) job.mul_n384m.sum (two 9 (Product params384.n 6)) := acts listed fun F G x => by
  have e : F.fn code.mulX_n384m.id = code.mulX_n384m.eval F := funext (G _ _ rfl)
  rw [show F.fn job.mul_n384m.sum.id x = _ from isFn_sound G mul_n384_ok x]
  exact product (e ▸ Mont.n384.refines F) (fun a b => let ⟨_, e, h⟩ := Mont.n384.steps a b; e ▸ h) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun x => by rw [e, eval_length]; rfl) (give_n384 G).2.1
    (fun x => by rw [G _ code.reduce_n384m rfl, eval_length]; rfl) x

/-- STATUS: `mul` gives a·b/2^576 modulo the order of P-521. -/
theorem mul_n521 : Acts (textOn arm) job.mul_n521m.sum (two 9 (Product params521.n 9)) := acts listed fun F G x => by
  have e : F.fn code.mulX_n521m.id = code.mulX_n521m.eval F := funext (G _ _ rfl)
  rw [show F.fn job.mul_n521m.sum.id x = _ from isFn_sound G mul_n521_ok x]
  exact product (e ▸ Mont.n521.refines F) (fun a b => let ⟨_, e, h⟩ := Mont.n521.steps a b; e ▸ h) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun x => by rw [e, eval_length]; rfl) (give_n521 G).2.1
    (fun x => by rw [G _ code.reduce_n521m rfl, eval_length]; rfl) x

end NistP.GoSmall.Words.Modulus
